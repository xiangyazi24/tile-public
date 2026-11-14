/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Definitions.Def_MW17_shape
import Tile.MW17.Lemmas.Sec7F
import Tile.MW17.Lemmas.Thm12Derive
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# MW17 Theorem 1.2 and the bounded-TM scanner (statements; frozen, the frozen statement list, reading C sections 5.2-5.3)
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

namespace BoundedTM

open Turing

/-- The wrapper really uses the displayed transition table. -/
theorem scanRightMachine_transition :
    scanRightMachine.transition = scanTransition := rfl

/-- The scanner accepts every binary input, first halts after exactly `n+1`
transitions, and uses an interval of exactly `n+1` tape cells. -/
theorem scanRightMachine_spec (x : Input) :
    scanRightMachine.FirstHaltsAt x (x.length + 1) ∧
    scanRightMachine.Accepts x ∧
    scanRightMachine.UsesSpaceThrough x (x.length + 1) (x.length + 1) :=
  scan_spec x

/-- The scanner satisfies the standard upper-bound resource statement. -/
theorem scanRightMachine_bounds :
    scanRightMachine.HaltsWithinTimeSpace
      (fun n => n + 1) (fun n => n + 1) :=
  scan_bounds

/-- Its accepted prescribed times are unbounded. -/
theorem scanRightMachine_acceptingTimeUnbounded :
    scanRightMachine.AcceptingTimeUnbounded (fun n => n + 1) :=
  scan_unbounded

end BoundedTM

/-- Corrected Section 7 reduction.

Source: MW17 §7, with the agreed `2B` scale and parity translation repair.
Reading merge: B's uniform augmented family, A's accepted-input scope.

For every accepted selected input with prescribed time at least two, the one
uniform augmented inventory has an exact constant-occupancy representation of
`T_N`, where `N+1=floor(t/2)`. -/
theorem section7_shape_reduction
    {Q : Type w} [Inhabited Q] [DecidableEq Q]
    (M : BoundedTM.Machine Q) (t s B : ℕ → ℕ)
    {Label : Type v} [DecidableEq Label]
    (F : SimulatorFamily Label) (H : TTy Label)
    (hsim : BoundedSimulation M t s B F H)
    (haccepts : ∃ x : BoundedTM.Input, M.Accepts x) :
    ∃ F' : SimulatorFamily (Section7Label Label),
      IsSection7Augmentation F H t B F' ∧
      F'.tileSet.card ≤ F.tileSet.card + 2 ∧
      ∀ x : BoundedTM.Input, M.Accepts x → 2 ≤ t x.length →
        ∃ N : ℕ, ∃ m : ℕ+,
        ∃ R : Representation 2 2 m
          (TTy (Section7Label Label))
          (TTy (FlippedL.Label.{u} N)),
          (m : ℕ) = 2 * B x.length ∧
          N + 1 = t x.length / 2 ∧
          ConstantOccupancyDecoder R (FlippedL.seedTile.{u} N) ∧
          SeedShapeMatches (F'.system x) N m R ∧
          EquivalentTerminalShapes (F'.system x) N m R :=
  Sec7.section7_reduction_core M t s B F H hsim haccepts

/-- **Theorem 1.2**, general repaired scope.

Source: the actual Section 7 contradiction after replacing the invalid
“large input implies large time” step by accepted-time unboundedness.
Reading followed: the common general form, using the merged reduction above.

The halting/time/space premise records the intended machine-bound semantics;
the contradiction itself selects only an accepted input with a sufficiently
large prescribed time parameter. -/
theorem thm_1_2
    {Q : Type w} [Inhabited Q] [DecidableEq Q]
    (M : BoundedTM.Machine Q) (t s B : ℕ → ℕ)
    (hhalts : M.HaltsWithinTimeSpace t s)
    (hlarge : M.AcceptingTimeUnbounded t)
    {Label : Type v} [DecidableEq Label]
    (F : SimulatorFamily Label) (H : TTy Label) :
    ¬ BoundedSimulation M t s B F H :=
  thm_1_2_of_reduction.{0} M t s B hlarge F H
    (fun hs hacc => section7_shape_reduction M t s B F H hs hacc)

/-- Non-vacuity witness for `thm_1_2`: the right-scanning machine has exact
first-halting time and tape interval `n+1`, accepts for unboundedly many
prescribed times, and is not simulated bounded (the conclusion of `thm_1_2`).
It is a witness that the hypotheses of `thm_1_2` are satisfiable, not a headline.

Source: §7's actual choice of one accept-all machine.
Reading followed: B's existential form, instantiated with the standard TM0
scanner chosen in this adjudication. -/
theorem scanRight_satisfies_thm_1_2_hypotheses :
    ∃ M : BoundedTM.Machine BoundedTM.ScanState,
      M.HaltsWithinTimeSpace (fun n => n + 1) (fun n => n + 1) ∧
      M.AcceptingTimeUnbounded (fun n => n + 1) ∧
      ∀ (Label : Type v) [DecidableEq Label],
        ¬ ∃ (F : SimulatorFamily Label) (B : ℕ → ℕ) (H : TTy Label),
          BoundedSimulation M (fun n => n + 1) (fun n => n + 1) B F H :=
  scanRight_satisfies_thm_1_2_hypotheses_of_reduction.{0}
    (fun Label _ F B H hs hacc => section7_shape_reduction _ _ _ B F H hs hacc)

end MW17
