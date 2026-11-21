/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Checker.PhysicalBonds
import Tile.ATAM.Advance

/-!
# Occupied-or-dead cut-face seals

A historical outward face is harmless at a finished endpoint for either of
two reasons: its target is already occupied, or its actual physical face has
no receiver in the complete system inventory.  Keeping these cases separate
allows a chronological builder seam to remain positive after its target has
been filled.
-/

set_option autoImplicit false

namespace Tile
namespace Checker

open ATAM
open Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- One actual cut face together with its geometric target and final-state
seal. -/
structure CutFaceSealed
    (S : System d Label) (finish : S.State)
    (ownerPosition : Position d)
    (ownerTile : TileType d (GluePort Label))
    (outward : Direction d) (target : Position d) : Prop where
  owner_value : finish.1 ownerPosition = some ownerTile
  target_eq : target = nbr ownerPosition outward
  reason :
    (∃ targetTile : TileType d (GluePort Label),
      finish.1 target = some targetTile) ∨
      NoReceiver S ownerTile outward

namespace CutFaceSealed

/-- A physically occupied target seals the cut independently of receiver
fibres. -/
theorem ofTargetOccupied
    {S : System d Label} {finish : S.State}
    {ownerPosition target : Position d}
    {ownerTile targetTile : TileType d (GluePort Label)}
    {outward : Direction d}
    (howner : finish.1 ownerPosition = some ownerTile)
    (htargetEq : target = nbr ownerPosition outward)
    (htarget : finish.1 target = some targetTile) :
    CutFaceSealed S finish ownerPosition ownerTile outward target where
  owner_value := howner
  target_eq := htargetEq
  reason := Or.inl ⟨targetTile, htarget⟩

/-- An empty physical receiver fibre seals the cut independently of target
occupancy. -/
theorem ofNoReceiver
    {S : System d Label} {finish : S.State}
    {ownerPosition target : Position d}
    {ownerTile : TileType d (GluePort Label)}
    {outward : Direction d}
    (howner : finish.1 ownerPosition = some ownerTile)
    (htargetEq : target = nbr ownerPosition outward)
    (hclosed : NoReceiver S ownerTile outward) :
    CutFaceSealed S finish ownerPosition ownerTile outward target where
  owner_value := howner
  target_eq := htargetEq
  reason := Or.inr hclosed

/-- If the target of a sealed face is vacant, the occupied alternative is
impossible and the owner face has no receiver. -/
theorem noReceiver_of_vacant
    {S : System d Label} {finish : S.State}
    {ownerPosition target : Position d}
    {ownerTile : TileType d (GluePort Label)}
    {outward : Direction d}
    (h : CutFaceSealed S finish ownerPosition ownerTile outward target)
    (hvacant : Configuration.Vacant finish.1 target) :
    NoReceiver S ownerTile outward := by
  rcases h.reason with hoccupied | hclosed
  · rcases hoccupied with ⟨targetTile, htarget⟩
    rw [Configuration.Vacant, htarget] at hvacant
    contradiction
  · exact hclosed

/-- On a vacant sealed target, every physical candidate receives zero bond
strength from this face. -/
theorem bond_eq_zero_of_vacant
    {S : System d Label} {finish : S.State}
    {ownerPosition target : Position d}
    {ownerTile candidate : TileType d (GluePort Label)}
    {outward : Direction d}
    (h : CutFaceSealed S finish ownerPosition ownerTile outward target)
    (hvacant : Configuration.Vacant finish.1 target)
    (hcandidate : candidate ∈ S.tileSet) :
    bondStrength S.glue.interactionLaw ownerTile candidate outward = 0 :=
  (h.noReceiver_of_vacant hvacant) candidate hcandidate

/-- An occupied target admits no attachment, regardless of inventory or
glue strengths. -/
theorem not_canAttach_of_target_value
    {S : System d Label} {finish : S.State}
    {target : Position d}
    {targetTile candidate : TileType d (GluePort Label)}
    (htarget : finish.1 target = some targetTile) :
    ¬ S.CanAttach finish target candidate := by
  intro hattach
  have hvacant : Configuration.Vacant finish.1 target := hattach.2.1
  rw [Configuration.Vacant, htarget] at hvacant
  contradiction

/-- A zero-strength nonblank owner label has no physical receiver in any
inventory using the same glue physics. -/
theorem noReceiver_of_zeroStrength_face
    (S : System d Label)
    {ownerTile : TileType d (GluePort Label)}
    {outward : Direction d} {cap : Label}
    (hface : ownerTile outward = some cap)
    (hzero : S.glue.strength cap = 0) :
    NoReceiver S ownerTile outward := by
  intro candidate _
  unfold bondStrength
  change S.glue.bond (ownerTile outward)
      (candidate outward.opposite) = 0
  rw [hface]
  cases hcandidate : candidate outward.opposite with
  | none => rw [GluePhysics.bond_none_right]
  | some other =>
      by_cases heq : cap = other
      · subst other
        rw [GluePhysics.bond_same, hzero]
      · exact GluePhysics.bond_mismatch S.glue heq

/-- Convenience constructor for an open cut carrying a zero-strength private
cap label. -/
theorem ofZeroStrengthCap
    {S : System d Label} {finish : S.State}
    {ownerPosition target : Position d}
    {ownerTile : TileType d (GluePort Label)}
    {outward : Direction d} {cap : Label}
    (howner : finish.1 ownerPosition = some ownerTile)
    (htargetEq : target = nbr ownerPosition outward)
    (hface : ownerTile outward = some cap)
    (hzero : S.glue.strength cap = 0) :
    CutFaceSealed S finish ownerPosition ownerTile outward target :=
  ofNoReceiver howner htargetEq
    (noReceiver_of_zeroStrength_face S hface hzero)

/-- Every seal exposes the exact endpoint-level dichotomy used by frontier
consumers. -/
theorem frontier_dichotomy
    {S : System d Label} {finish : S.State}
    {ownerPosition target : Position d}
    {ownerTile : TileType d (GluePort Label)}
    {outward : Direction d}
    (h : CutFaceSealed S finish ownerPosition ownerTile outward target) :
    (∀ candidate : TileType d (GluePort Label),
      ¬ S.CanAttach finish target candidate) ∨
      NoReceiver S ownerTile outward := by
  rcases h.reason with hoccupied | hclosed
  · rcases hoccupied with ⟨targetTile, htarget⟩
    exact Or.inl fun _ => not_canAttach_of_target_value htarget
  · exact Or.inr hclosed

#print axioms noReceiver_of_vacant
#print axioms bond_eq_zero_of_vacant
#print axioms not_canAttach_of_target_value
#print axioms noReceiver_of_zeroStrength_face
#print axioms frontier_dichotomy

end CutFaceSealed
end Checker
end Tile
