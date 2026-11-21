/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.StationTemplateAgreement

@[expose] public section


/-! The numeric generator and typed source control agree on both components
of one transition. This supplies the control-state seam between a station's
fork and the next station's LU; no word or chronological station is enumerated. -/
set_option autoImplicit false
namespace Tile.Construction.Prefix.StationHandoffTransition
open Q6serGen Tile.Construction.Prefix.Transition

/-- The typed source adapter commutes with the next-state component of the
numeric generator. The kernel checks each finite control branch once, over the constructor
indices of the generated states (`QState.ofNat`, `QState.ofNat_ctorIdx`); the elaborator never
reduces a branch. -/
theorem sourceState_next (q : QState) (b : Bool) :
    (step (sourceState q) b).2 = sourceState (qdelta q b).2 := by
  have key : ∀ n, n < 447 → ∀ b : Bool,
      (step (sourceState (QState.ofNat n)) b).2 = sourceState (qdelta (QState.ofNat n) b).2 := by
    decide +kernel
  have hlt : q.ctorIdx < 447 := by cases q <;> decide
  have h := key q.ctorIdx hlt b
  rw [QState.ofNat_ctorIdx] at h
  exact h

/-- Full one-step agreement, pairing the existing written-bit theorem with
the next-state bridge required by the inter-station parent bond. -/
theorem sourceState_step (q : QState) (b : Bool) :
    step (sourceState q) b = ((qdelta q b).1, sourceState (qdelta q b).2) := by
  exact Prod.ext (Tile.Construction.Prefix.StationTemplateAgreement.sourceState_writtenBit q b)
    (sourceState_next q b)

#print axioms sourceState_next
#print axioms sourceState_step
end Tile.Construction.Prefix.StationHandoffTransition
