/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.RepresentationAgreement

/-!
# Decoders anchored at one cell

Root 1739 shows a valid decoder must agree on compatible contents, which looks
at first like a ban on reading a winner-dependent set of cells.  It is not.
The ban applies only when the competing witnesses can be *disjoint*; if they
all name their winner at one fixed offset, they collide there instead, and a
cell holds at most one tile.

This module makes that precise and reusable.  An anchored decoder reads one
fixed offset, reads a tag off whatever tile it finds, and then hands the whole
block to a reader chosen by that tag.  Validity reduces to monotonicity of each
reader separately — the anchor contributes its own monotonicity for free,
because an occupied cell stays occupied with the same tile.

The point is what this buys: the reader for a given winner may look wherever it
likes, including at cells whose positions depend on the content, so long as it
is itself monotone.  That is exactly the shape of the traced decoder in the
paper, which finds the winning claim at the centre and then follows that
winner's own structure.

`readers_disagree_of_ne` records the other half: two different tags can never
both be witnessed, so the tag really does select one reader.
-/
namespace Tile
namespace Blocks

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile Tag : Type*}

/-- A decoder that reads one fixed offset for a tag, then defers to a reader
chosen by that tag. -/
structure AnchoredDecoder (simulatorDim targetDim : ℕ) (scale : ℕ+)
    (simulatorTile targetTile Tag : Type*) where
  /-- The one offset every witness must occupy. -/
  anchor : Offset simulatorDim scale
  /-- Which tag, if any, a tile at the anchor names. -/
  tagOf : simulatorTile → Option Tag
  /-- The reader used once the tag is known.  Its cells may depend on the
  content; only its monotonicity is required. -/
  read : Tag → Content simulatorDim scale simulatorTile → Option targetTile
  /-- Each reader is monotone on its own. -/
  read_mono : ∀ (w : Tag) {small large : Content simulatorDim scale simulatorTile},
    Configuration.IsSubconfiguration small large →
      ∀ {t : targetTile}, read w small = some t → read w large = some t

namespace AnchoredDecoder

variable (D : AnchoredDecoder simulatorDim targetDim scale simulatorTile targetTile Tag)

/-- Look at the anchor, take the tag, run that reader. -/
def decode (content : Content simulatorDim scale simulatorTile) :
    Option targetTile :=
  (content D.anchor).bind fun tile => (D.tagOf tile).bind fun w => D.read w content

theorem decode_eq_some_iff {content : Content simulatorDim scale simulatorTile}
    {t : targetTile} :
    D.decode content = some t ↔
      ∃ tile w, content D.anchor = some tile ∧ D.tagOf tile = some w ∧
        D.read w content = some t := by
  unfold decode
  cases hcell : content D.anchor with
  | none => simp [hcell]
  | some tile =>
      cases htag : D.tagOf tile with
      | none => simp [hcell, htag]
      | some w => simp [hcell, htag]

/-- **An anchored decoder is monotone.**  The anchor's tile cannot change, so
the tag cannot change, and the chosen reader carries the rest. -/
theorem decode_mono {small large : Content simulatorDim scale simulatorTile}
    (hsub : Configuration.IsSubconfiguration small large) {t : targetTile}
    (h : D.decode small = some t) : D.decode large = some t := by
  obtain ⟨tile, w, hcell, htag, hread⟩ := (decode_eq_some_iff D).mp h
  exact (decode_eq_some_iff D).mpr
    ⟨tile, w, hsub _ _ hcell, htag, D.read_mono w hsub hread⟩

/-- **So it is a valid representation.**  This is the whole content of the
module: a winner-dependent read set is admissible once it is anchored. -/
def toRepresentation :
    Representation simulatorDim targetDim scale simulatorTile targetTile where
  decode := D.decode
  valid := fun hsub h => D.decode_mono hsub h

@[simp] theorem toRepresentation_decode
    (content : Content simulatorDim scale simulatorTile) :
    D.toRepresentation.decode content = D.decode content := rfl

/-- The tag genuinely selects: no content witnesses two different tags, because
they would have to disagree at the anchor. -/
theorem tag_unique {content : Content simulatorDim scale simulatorTile}
    {tile tile' : simulatorTile} {w w' : Tag}
    (h : content D.anchor = some tile) (h' : content D.anchor = some tile')
    (hw : D.tagOf tile = some w) (hw' : D.tagOf tile' = some w') : w = w' := by
  have : tile = tile' := Option.some.inj (h.symm.trans h')
  subst this
  exact Option.some.inj (hw.symm.trans hw')

/-- Two witnesses naming different tags are never compatible: the obstruction
of root 1739 applies to them, and this is why it does not obstruct an anchored
decoder. -/
theorem readers_disagree_of_ne
    {a b : Content simulatorDim scale simulatorTile}
    {ta tb : simulatorTile} {w w' : Tag}
    (ha : a D.anchor = some ta) (hb : b D.anchor = some tb)
    (hwa : D.tagOf ta = some w) (hwb : D.tagOf tb = some w') (hne : w ≠ w') :
    ¬ Configuration.Compatible a b := by
  intro hcompat
  have hsame : ta = tb := hcompat D.anchor ta tb ha hb
  subst hsame
  exact hne (Option.some.inj (hwa.symm.trans hwb))

end AnchoredDecoder
end Blocks
end Tile

namespace Tile.Blocks.AnchoredDecoder
#print axioms decode_eq_some_iff
#print axioms decode_mono
#print axioms toRepresentation
#print axioms tag_unique
#print axioms readers_disagree_of_ne
end Tile.Blocks.AnchoredDecoder
