/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.G1P5ProbeState

@[expose] public section


set_option autoImplicit false
namespace Tile.Section4.Round3.G1P5ProbeControl
open ProbeState (sourceState)

/-! Actual original transition correspondence for the non-prefix control
constructors. These are source protocol cases, not a stock certificate.
START, DIGIT, and END prefix phases remain separate producers. -/

/-- The original header step agrees on both emitted bit and next state. -/
theorem initial_step (b : Bool) :
    ((Q6serGen.pdelta Q6serGen.pInitial b).1,
      sourceState (Q6serGen.pdelta Q6serGen.pInitial b).2) =
    Q6StructuralProbeState.step (sourceState Q6serGen.pInitial) b := by
  cases b <;> rfl

/-- The original rejecting control state copies its bit and stays BAD. -/
theorem bad_step (b : Bool) :
    ((Q6serGen.pdelta .p_BAD b).1, sourceState (Q6serGen.pdelta .p_BAD b).2) =
    Q6StructuralProbeState.step (sourceState .p_BAD) b := by
  cases b <;> rfl

/-- Both completed PROBE controls reject another bit in the same way as the
unchanged typed source driver. -/
theorem done_step (borrow b : Bool) :
    ((Q6serGen.pdelta (Q6serGen.pDone borrow) b).1,
      sourceState (Q6serGen.pdelta (Q6serGen.pDone borrow) b).2) =
    Q6StructuralProbeState.step (sourceState (Q6serGen.pDone borrow)) b := by
  cases borrow <;> cases b <;> rfl

/-- The actual initial true header reaches the typed START state and emits
true. This is a transition producer at the real numeric initial state. -/
theorem initial_true_reaches_start :
    ((Q6serGen.pdelta Q6serGen.pInitial true).1,
      sourceState (Q6serGen.pdelta Q6serGen.pInitial true).2) =
      (true, .start Q6StructuralProbeState.emptyStart) := by
  rfl

#print axioms initial_step
#print axioms bad_step
#print axioms done_step
#print axioms initial_true_reaches_start
end Tile.Section4.Round3.G1P5ProbeControl
