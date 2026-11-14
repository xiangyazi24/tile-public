/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverShift
public import Tile.Section4.Round3.PassDriverDeclared

@[expose] public section


/-!
# Cell/control simulation between two pass drivers (P5T, step 3, generic part)

Route D of the source analysis keeps the numeric `refP5` development as the **cell and control
specification** of the P5 pass and executes a structural pass whose tiles come from the
structural constructors.  The transfer boundary between the two is positional only:

* `DriverCellSim N S`: a state map commuting with the transitions, equal pitch, equal
  template positions, equal launch and exit cells, equal carried and parent blockers, and
  equal liveness.  No tile, label or stock appears;
* consequences, by induction on the word: equal station origins, equal `placed` cells,
  equal pass-schedule positions (`passSchedule_positions`), mapped stations and last
  stations, equal final-exit cells, equal declared occupied and vacant needs
  (`cutOccupied_eq`, `cutVacant_eq`) and written cells (`passCells_eq`);
* `DriverCellSim.offset`: the simulation survives a common translation.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.P5TCellSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.PassDriverDeclared

variable {d : ℕ} {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- **Cell/control simulation** of the driver `N` by the driver `S`: everything a pass
schedule, a cut or a window reads about positions and control agrees along the state map. -/
structure DriverCellSim (N : Driver d A) (S : Driver d B) where
  /-- The state map. -/
  state : N.State → S.State
  /-- The transitions commute with the state map. -/
  step : ∀ q b, state (N.step q b) = S.step (state q) b
  /-- Equal pitch. -/
  shift : S.shift = N.shift
  /-- Equal ordered template cells. -/
  template_pos : ∀ q b, (S.template (state q) b).map Prod.fst = (N.template q b).map Prod.fst
  /-- Equal launch cells. -/
  first_pos : ∀ q b, (S.first (state q) b).1 = (N.first q b).1
  /-- Equal exit cells. -/
  exit_pos : ∀ q b final, (S.exit (state q) b final).1 = (N.exit q b final).1
  /-- Equal carried blockers. -/
  carried : ∀ q b final, S.carried (state q) b final = N.carried q b final
  /-- Equal parent blockers. -/
  parent : ∀ q b final, S.parent (state q) b final = N.parent q b final
  /-- Equal liveness. -/
  live : ∀ q b, S.live (state q) b = N.live q b

/-- `listUnion` over a mapped list. -/
theorem listUnion_map {α α' β : Type*} [DecidableEq β] (l : List α) (g : α → α')
    (f : α' → Finset β) : listUnion (l.map g) f = listUnion l (f ∘ g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [listUnion, List.map_cons, List.foldr_cons] at ih ⊢
      rw [ih]
      rfl

namespace DriverCellSim

variable {N : Driver d A} {S : Driver d B} (C : DriverCellSim N S)
include C

/-- Station origins agree (equal pitch). -/
theorem origin_eq (k : ℕ) : S.origin k = N.origin k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Driver.origin_succ, Driver.origin_succ, ih, C.shift]

/-- The cells of a placed station agree. -/
theorem placed_pos (q : N.State) (b : Bool) (k : ℕ) :
    (S.placed (C.state q) b k).map Prod.fst = (N.placed q b k).map Prod.fst := by
  have h := C.template_pos q b
  simp only [Driver.placed, List.map_map, Function.comp_def, translateMove] at h ⊢
  rw [C.origin_eq k]
  have h' := congrArg (List.map (Position.translate (N.origin k))) h
  simpa only [List.map_map, Function.comp_def] using h'

/-- **The pass schedules have the same positions**, station by station. -/
theorem passSchedule_positions (SS : System d B) (SN : System d A) (q : N.State)
    (w : List Bool) :
    (S.passSchedule SS (C.state q) w).map (·.position) =
      (N.passSchedule SN q w).map (·.position) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
      rw [Driver.passSchedule_cons, Driver.passSchedule_cons, List.map_append,
        List.map_append, ← C.step q b, ih (N.step q b)]
      congr 1
      have h := C.placed_pos q b w.length
      simpa only [Driver.stationSchedule, List.map_map, Function.comp_def,
        Move.toPlacement_position] using h

/-- The stations of the simulating pass are the mapped stations. -/
theorem stations_eq (q : N.State) (w : List Bool) :
    S.stations (C.state q) w =
      (N.stations q w).map (fun t => (C.state t.1, t.2.1, t.2.2)) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
      rw [Driver.stations_cons, Driver.stations_cons, List.map_cons, ← C.step q b,
        ih (N.step q b)]

/-- The last station of the simulating pass is the mapped last station. -/
theorem lastStation_eq (q : N.State) (b : Bool) (w : List Bool) :
    S.lastStation (C.state q) b w =
      (C.state (N.lastStation q b w).1, (N.lastStation q b w).2) := by
  induction w generalizing q b with
  | nil => rfl
  | cons b' w ih =>
      rw [Driver.lastStation_cons, Driver.lastStation_cons, ← C.step q b]
      exact ih (N.step q b) b'

/-- The final-exit cells agree. -/
theorem finalExit_pos (q : N.State) (b : Bool) (w : List Bool) :
    (S.finalExit (C.state q) b w).1 = (N.finalExit q b w).1 := by
  unfold Driver.finalExit
  rw [C.lastStation_eq]
  exact C.exit_pos _ _ true

/-- The written cells of a row agree. -/
theorem passCells_eq (SS : System d B) (SN : System d A) (q : N.State) (b : Bool)
    (w : List Bool) :
    S.passCells SS (C.state q) b w = N.passCells SN q b w := by
  unfold Driver.passCells
  rw [C.passSchedule_positions SS SN q (b :: w)]

/-- The declared occupied needs of a row agree. -/
theorem cutOccupied_eq (q : N.State) (b : Bool) (w : List Bool) :
    S.cutOccupied (C.state q) b w = N.cutOccupied q b w := by
  unfold Driver.cutOccupied
  rw [C.stations_eq, listUnion_map, C.parent, C.origin_eq]
  congr 1
  unfold listUnion
  apply congrArg (fun f => List.foldr f ∅ (N.stations q (b :: w)))
  funext t s
  simp only [Function.comp_def, C.carried, C.origin_eq]

/-- The declared vacant needs of a row agree. -/
theorem cutVacant_eq (q : N.State) (b : Bool) (w : List Bool) :
    S.cutVacant (C.state q) b w = N.cutVacant q b w := by
  unfold Driver.cutVacant
  rw [C.stations_eq, listUnion_map, C.finalExit_pos]
  congr 1
  unfold listUnion
  apply congrArg (fun f => List.foldr f ∅ (N.stations q (b :: w)))
  funext t s
  simp only [Function.comp_def, C.placed_pos]

/-- **A common translation preserves the simulation.** -/
def offset (v : Position d) : DriverCellSim (N.offset v) (S.offset v) where
  state := C.state
  step := C.step
  shift := C.shift
  template_pos q b := by
    have h := congrArg (List.map (Position.translate v)) (C.template_pos q b)
    simpa only [Driver.offset, List.map_map, Function.comp_def, translateMove] using h
  first_pos q b := congrArg (Position.translate v) (C.first_pos q b)
  exit_pos q b final := congrArg (Position.translate v) (C.exit_pos q b final)
  carried q b final := congrArg (Finset.image (Position.translate v)) (C.carried q b final)
  parent q b final := congrArg (Finset.image (Position.translate v)) (C.parent q b final)
  live := C.live

end DriverCellSim

end Tile.Section4.Round3.P5TCellSim

#print axioms Tile.Section4.Round3.P5TCellSim.DriverCellSim.passSchedule_positions
#print axioms Tile.Section4.Round3.P5TCellSim.DriverCellSim.cutOccupied_eq
#print axioms Tile.Section4.Round3.P5TCellSim.DriverCellSim.cutVacant_eq
#print axioms Tile.Section4.Round3.P5TCellSim.DriverCellSim.finalExit_pos
#print axioms Tile.Section4.Round3.P5TCellSim.DriverCellSim.offset
