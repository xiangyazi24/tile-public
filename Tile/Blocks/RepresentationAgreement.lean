/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Representation

/-!
# A valid representation cannot read two windows

Validity is quantified over arbitrary partial contents, not over producible
ones.  That is a much stronger condition than it looks, and this module states
the strength in the form the construction actually needs.

Two contents that merely *agree wherever both are defined* have a common
extension, namely their join.  Validity applied twice to that join forces both
to decode to the same tile.  So a valid decoder is determined by compatibility:
it can never resolve a disagreement between two separately decodable patterns
by preferring one of them, or by declaring the pair malformed.

The consequence for the construction is the reason this file exists.  A decoder
that located the winning superside and then read that winner's own payload
would inspect a set of cells that depends on the content.  Two different
supersides' payloads occupy disjoint cells, hence are compatible, hence would
have to name the same target tile -- which is exactly what they must not do.
So the payload has to be carried to one fixed family of cells; the transport is
not a matter of taste.

Nothing here is about a particular decoder: it is a property of every valid
representation whatsoever.
-/
namespace Tile
namespace Blocks
namespace Representation

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

/-- Disjoint contents agree vacuously. -/
theorem compatible_of_disjoint
    {a b : Content simulatorDim scale simulatorTile}
    (h : ∀ p, a p = none ∨ b p = none) : Configuration.Compatible a b := by
  intro p x y hx hy
  rcases h p with hp | hp
  · rw [hp] at hx; exact absurd hx (by simp)
  · rw [hp] at hy; exact absurd hy (by simp)

theorem isSubconfiguration_left
    {a b : Content simulatorDim scale simulatorTile}
    (h : Configuration.Compatible a b) :
    Configuration.IsSubconfiguration a (Configuration.join a b h) := by
  intro p x hx
  simp only [Configuration.join, hx]

theorem isSubconfiguration_right
    {a b : Content simulatorDim scale simulatorTile}
    (h : Configuration.Compatible a b) :
    Configuration.IsSubconfiguration b (Configuration.join a b h) := by
  intro p y hy
  simp only [Configuration.join]
  cases hx : a p with
  | none => exact hy
  | some x => rw [h p x y hx hy]

/-- **A valid decoder is determined by compatibility.**  Contents that agree
wherever both are defined cannot decode to different target tiles, because
their join extends both. -/
theorem decode_eq_of_compatible
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    {a b : Content simulatorDim scale simulatorTile}
    (h : Configuration.Compatible a b) {ta tb : targetTile}
    (hA : R.decode a = some ta) (hB : R.decode b = some tb) : ta = tb := by
  have h1 := R.valid (isSubconfiguration_left h) hA
  have h2 := R.valid (isSubconfiguration_right h) hB
  exact Option.some.inj (h1.symm.trans h2)

/-- **No valid decoder reads two disjoint windows.**  This is the obstruction
in the form the readback meets it: two supersides' payloads occupy disjoint
cells, so a decoder that read whichever superside won would be forced to give
them the same answer. -/
theorem decode_eq_of_disjoint
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    {a b : Content simulatorDim scale simulatorTile}
    (h : ∀ p, a p = none ∨ b p = none) {ta tb : targetTile}
    (hA : R.decode a = some ta) (hB : R.decode b = some tb) : ta = tb :=
  decode_eq_of_compatible R (compatible_of_disjoint h) hA hB

/-- The contrapositive, which is how a design is refuted: if two disjoint
patterns must name different tiles, no valid representation returns both. -/
theorem not_decode_both_of_ne
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    {a b : Content simulatorDim scale simulatorTile}
    (h : ∀ p, a p = none ∨ b p = none) {ta tb : targetTile} (hne : ta ≠ tb) :
    ¬ (R.decode a = some ta ∧ R.decode b = some tb) := by
  rintro ⟨hA, hB⟩
  exact hne (decode_eq_of_disjoint R h hA hB)

end Representation
end Blocks
end Tile

namespace Tile.Blocks.Representation
#print axioms compatible_of_disjoint
#print axioms isSubconfiguration_right
#print axioms decode_eq_of_compatible
#print axioms decode_eq_of_disjoint
#print axioms not_decode_both_of_ne
end Tile.Blocks.Representation
