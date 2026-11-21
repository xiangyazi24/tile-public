/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.TracedReader

/-!
# Reading a tag off an anchor tile

The anchored decoder of root 1740 needs a partial map from simulator tiles to
tags.  A construction that already distinguishes its competitors by their tiles
should not have to write one by hand, and the fact it needs is the one such
constructions always prove first: that the family of claim tiles is injective.

`tagOfInjective` turns any injective family into that partial map, reads back
the tag on a claim tile, and returns nothing on everything else.  Nothing here
knows what a competitor is.

The two lemmas are the ones a decoder's soundness proof consumes:
`tagOfInjective_apply` says the anchor's own tile names its own owner, and
`eq_of_tagOfInjective` says a tag can only be read off that owner's tile, so a
successful decode really did see the claim it reports.
-/
namespace Tile
namespace Blocks

variable {Tag SimulatorTile : Type*}

open Classical in
/-- The tag carried by a tile, when the tile belongs to the claim family. -/
noncomputable def tagOfInjective (claim : Tag → SimulatorTile)
    (tile : SimulatorTile) : Option Tag :=
  if h : ∃ w, claim w = tile then some h.choose else none

/-- A tile outside the claim family carries no tag. -/
theorem tagOfInjective_eq_none {claim : Tag → SimulatorTile} {tile : SimulatorTile}
    (h : ∀ w, claim w ≠ tile) : tagOfInjective claim tile = none := by
  unfold tagOfInjective
  rw [dif_neg]
  rintro ⟨w, hw⟩
  exact h w hw

/-- Whatever tag is read, it is the tag of the tile that was there. -/
theorem eq_of_tagOfInjective {claim : Tag → SimulatorTile} {tile : SimulatorTile}
    {w : Tag} (h : tagOfInjective claim tile = some w) : claim w = tile := by
  unfold tagOfInjective at h
  by_cases hex : ∃ v, claim v = tile
  · rw [dif_pos hex] at h
    rw [← Option.some.inj h]
    exact hex.choose_spec
  · rw [dif_neg hex] at h
    exact absurd h (by simp)

/-- **The claim tile of an owner names that owner**, as soon as the family is
injective.  This is the only place injectivity is used. -/
theorem tagOfInjective_apply {claim : Tag → SimulatorTile}
    (hclaim : Function.Injective claim) (w : Tag) :
    tagOfInjective claim (claim w) = some w := by
  have hex : ∃ v, claim v = claim w := ⟨w, rfl⟩
  unfold tagOfInjective
  rw [dif_pos hex]
  exact congrArg some (hclaim hex.choose_spec)

/-- Reading a tag is itself injective on the claim family. -/
theorem tagOfInjective_inj {claim : Tag → SimulatorTile}
    (hclaim : Function.Injective claim) {v w : Tag}
    (h : tagOfInjective claim (claim v) = tagOfInjective claim (claim w)) : v = w := by
  rw [tagOfInjective_apply hclaim, tagOfInjective_apply hclaim] at h
  exact Option.some.inj h

/-- **The in-situ decoder, assembled.**  An anchor offset, an injective family
of claim tiles naming the competitors, and one occupied-cell walk per
competitor make a valid block representation, with no side condition. -/
noncomputable def claimAnchoredRepresentation {simulatorDim targetDim : ℕ}
    {scale : ℕ+} {targetTile State : Type*}
    (anchor : Offset simulatorDim scale)
    (claim : Tag → SimulatorTile)
    (reader : Tag → TracedReader simulatorDim scale SimulatorTile targetTile State) :
    Representation simulatorDim targetDim scale SimulatorTile targetTile :=
  tracedRepresentation anchor (tagOfInjective claim) reader

end Blocks
end Tile

namespace Tile.Blocks
#print axioms tagOfInjective_eq_none
#print axioms eq_of_tagOfInjective
#print axioms tagOfInjective_apply
#print axioms tagOfInjective_inj
#print axioms claimAnchoredRepresentation
end Tile.Blocks
