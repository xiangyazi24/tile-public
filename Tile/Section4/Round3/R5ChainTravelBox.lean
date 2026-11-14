/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverTravel
public import Tile.Section4.Round3.R5ChainFootprint

@[expose] public section


/-!
# One TRAVEL pass lies in the R1 pass box of its leg frame

`R5ChainFootprint.stdBox n` is the R1 pass box `x ∈ [-3, 32L]`, `y ∈ [-1, 25]`,
`z ∈ [-8, 18]` of a chain leg, in the *leg frame*: the frame in which the first-read
station's LU sits at `(-1, 1, 1)` and the stations follow at pitch `32` towards `+x`.
This module proves, from the Lean TRAVEL v2 generator tables, that every placement of
one TRAVEL pass (`PassDriverTravel.travelDriver p`, any parity, any start state, any row)
lies in that box.

**The driver frame.**  `Driver.origin k = k • shift` with `shift = (-32, 0, 0)`, where
`k` is the number of symbols still to read after the station.  For a row of `L` symbols
the first-read station has `k = L - 1` and is the *westmost*; the last station sits at
the lattice origin.  `legLocal L q = q + (32 (L - 1), 0, 0)` moves the driver frame to
the leg frame; `firstLU_legLocal` checks that the first station's LU lands at
`(-1, 1, 1)`, and `passSchedule_head` that the LU is the first placement of the pass.

**The station templates.** Bounded coordinate constructors provide the box
`[-1, 31] × [-1, 20] × [0, 7]` independently of stock rows and route checks.

**Results.**
* `template_cell`: every template cell lies in `[-1, 31] × [-1, 20] × [0, 7]`;
* `travel_pass_tight`: every placement of the pass lies, in the leg frame, in
  `[-1, 32L - 1] × [-1, 20] × [0, 7]`;
* **`travel_pass_stdBox`**: hence in `stdBox n` whenever the row has `Lz n` symbols;
* `finalExit_legLocal`, `finalExit_stdBox`: the handoff (head of the keyed route,
  station-local `(31, 2, 0)` of the last station) is at `(32L - 1, 2, 0)`, in the box.

**Not covered.**  The keyed routes after the last station (`TRVcD`, …, `TRVtdn`) have no
Lean cell table: the TRAVEL driver ends at the route head `finalExit`, and the routes
themselves exist only as stock tiles.  Their cells are not bounded here.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainTravelBox

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.PackedTable Tile.Checker.PackedStock Tile.Checker.PackedRoute
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.TravelV2Gen
open Tile.Section4.Round3.PassDriverTravel

/-! ## 1. Structural bounds of the station templates -/

set_option maxHeartbeats 200000 in
set_option maxRecDepth 512 in
/-- **The station template box**: every cell of every TRAVEL template (either parity,
every state and bit) lies in `[-1, 31] × [-1, 20] × [0, 7]` station-locally. -/
theorem template_cell (p : Parity) (s : Fin NS) (b : Bool) (q : PhysicalMove 3 Label)
    (hq : q ∈ (travelDriver p).template s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧ -1 ≤ q.1 1 ∧ q.1 1 ≤ 20 ∧ 0 ≤ q.1 2 ∧ q.1 2 ≤ 7 := by
  change q ∈ (tplEnts (tIdx p s b)).map (decode stock) at hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  exact tplEnts_bounds (tIdx p s b) (tIdx_lt p s b) e he

/-! ## 2. The leg frame -/

/-- **The leg frame of a TRAVEL pass of `L` symbols**: the driver frame (last station at
the lattice origin, stations `32` apart towards `-x`) shifted by `32 (L - 1)` along `x`,
so that the first-read station's LU is at `(-1, 1, 1)`. -/
def legLocal (L : ℕ) (q : Position 3) : ScaleR5.Pt := (q 0 + 32 * ((L : ℤ) - 1), q 1, q 2)

theorem driver_shift (p : Parity) : (travelDriver p).shift = shift := rfl

theorem shift_0 : shift 0 = -32 := by decide
theorem shift_1 : shift 1 = 0 := by decide

/-- The template of a station starts with its LU. -/
theorem template_head (p : Parity) (s : Fin NS) (b : Bool) :
    ((travelDriver p).template s b).head? = some ((travelDriver p).first s b) := by
  have hh := (tplFacts p s b).head
  change ((tplEnts (tIdx p s b)).map (decode stock)).head? =
    some (decode stock (kLU, luRow p.idx s.val))
  cases hents : tplEnts (tIdx p s b) with
  | nil => rw [hents] at hh; simp [headOK] at hh
  | cons e rest =>
      rw [hents] at hh
      simp only [headOK, Bool.and_eq_true, beq_iff] at hh
      simp only [List.map_cons, List.head?_cons, Option.some.injEq]
      rw [show e = (kLU, luRow p.idx s.val) from Prod.ext hh.1 hh.2]

set_option backward.isDefEq.respectTransparency false in
/-- **The first placement of the pass is the LU of the first-read station**, at the
origin of the station with `|w|` symbols still to read. -/
theorem passSchedule_head (S : System 3 Label) (p : Parity) (s : Fin NS) (b : Bool)
    (w : List Bool) :
    ((travelDriver p).passSchedule S s (b :: w)).head? =
      some (Move.toPlacement S
        (translateMove ((travelDriver p).origin w.length) ((travelDriver p).first s b))) := by
  rw [Driver.passSchedule_cons]
  simp [Driver.stationSchedule, Driver.placed, List.head?_append, List.head?_map,
    template_head p s b]

/-- **The first LU is at `(-1, 1, 1)` in the leg frame.** -/
theorem firstLU_legLocal (p : Parity) (s : Fin NS) (b : Bool) (w : List Bool) :
    legLocal (b :: w).length
      (Position.translate ((travelDriver p).origin w.length) ((travelDriver p).first s b).1) =
      (-1, 1, 1) := by
  have h0 : ((travelDriver p).first s b).1 = keyPos kLU := rfl
  simp only [legLocal, h0, Position.translate_apply, Driver.origin_apply, driver_shift,
    shift_0, shift_1, shift_two, keyPos_apply0, keyPos_apply1, keyPos_apply2,
    List.length_cons, kLU]
  norm_num
  ring

/-! ## 3. The pass box -/

/-- The tight box of a pass of `L` symbols in the leg frame. -/
def TightBox (L : ℤ) (u : ScaleR5.Pt) : Prop :=
  -1 ≤ u.1 ∧ u.1 ≤ 32 * L - 1 ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 20 ∧ 0 ≤ u.2.2 ∧ u.2.2 ≤ 7

/-- **Every placement of a TRAVEL pass lies in the tight box of its leg frame**:
`[-1, 32L - 1] × [-1, 20] × [0, 7]`, `L = |w|`.  A placement is template cell `q` of
the station with `k < L` symbols still to read, at `x = q_x - 32 k + 32 (L - 1)`. -/
theorem travel_pass_tight (S : System 3 Label) (p : Parity) (s : Fin NS) (w : List Bool)
    (pl : S.Placement) (hpl : pl ∈ (travelDriver p).passSchedule S s w) :
    TightBox w.length (legLocal w.length pl.position) := by
  obtain ⟨t, ht, q, hq, rfl⟩ := ((travelDriver p).mem_passSchedule S s w pl).1 hpl
  have hk := (travelDriver p).stations_length_lt s w t ht
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := template_cell p t.1 t.2.1 q hq
  simp only [TightBox, legLocal, Move.toPlacement_position, translateMove,
    Position.translate_apply, Driver.origin_apply, driver_shift, shift_0, shift_1, shift_two]
  omega

/-- **Every placement of a TRAVEL pass of `Lz n` symbols lies in the R1 pass box
`stdBox n`** of its leg frame. -/
theorem travel_pass_stdBox (n : ℕ) (S : System 3 Label) (p : Parity) (s : Fin NS)
    (w : List Bool) (hL : (w.length : ℤ) = RetentionR5Home.Lz n)
    (pl : S.Placement) (hpl : pl ∈ (travelDriver p).passSchedule S s w) :
    R5ChainFootprint.stdBox n (legLocal w.length pl.position) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := travel_pass_tight S p s w pl hpl
  unfold R5ChainFootprint.stdBox
  omega

/-- **The handoff is at `(32L - 1, 2, 0)` in the leg frame**: the route head of the last
station, station-local `(31, 2, 0)`, at the lattice origin. -/
theorem finalExit_legLocal (p : Parity) (s : Fin NS) (b : Bool) (w : List Bool) :
    legLocal (b :: w).length ((travelDriver p).finalExit s b w).1 =
      (32 * ((b :: w).length : ℤ) - 1, 2, 0) := by
  have h0 : ((travelDriver p).finalExit s b w).1 = keyPos kFinal := rfl
  simp only [legLocal, h0, keyPos_apply0, keyPos_apply1, keyPos_apply2, kFinal]
  norm_num
  ring

/-- The handoff lies in `stdBox n`. -/
theorem finalExit_stdBox (n : ℕ) (p : Parity) (s : Fin NS) (b : Bool) (w : List Bool)
    (hL : ((b :: w).length : ℤ) = RetentionR5Home.Lz n) :
    R5ChainFootprint.stdBox n (legLocal (b :: w).length ((travelDriver p).finalExit s b w).1) := by
  rw [finalExit_legLocal]
  unfold R5ChainFootprint.stdBox
  rw [← hL]
  dsimp only
  omega

end Tile.Section4.Round3.R5ChainTravelBox

#print axioms Tile.Section4.Round3.R5ChainTravelBox.template_cell
#print axioms Tile.Section4.Round3.R5ChainTravelBox.passSchedule_head
#print axioms Tile.Section4.Round3.R5ChainTravelBox.firstLU_legLocal
#print axioms Tile.Section4.Round3.R5ChainTravelBox.travel_pass_tight
#print axioms Tile.Section4.Round3.R5ChainTravelBox.travel_pass_stdBox
#print axioms Tile.Section4.Round3.R5ChainTravelBox.finalExit_legLocal
#print axioms Tile.Section4.Round3.R5ChainTravelBox.finalExit_stdBox
