/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.ProbeTailDrivers
import Tile.Construction.Passes.Lift.ProbeStationGeometry
import Tile.Construction.Probe.Reset
import Tile.Construction.Probe.RowFrame

/-!
# Cell/control simulation of the numeric P5 drivers by the structural ones (P5T, step 3)

Route D of the source analysis transfers positional facts from the numeric `refP5` development to
the structural P5 tail through `Tile.Construction.Prefix.ProbeTailCellSim.DriverCellSim`.  This
module instantiates it for each driver pair and proves the position equalities of the non-driver
pieces:

* `probeSim s p : DriverCellSim (probeDriver p) (probeDriverS s p)`: state map
  `ProbeState.sourceState`; transitions by
  `Tile.Construction.Passes.Lift.ProbeTransition.pdelta_next`; template cells by
  `Tile.Construction.Passes.Lift.ProbeStationGeometry.station_positions_eq`; liveness by
  `pHead_isSome` (the numeric handoff exists exactly at the `done` states);
* `rowSim`: the same after the row offset;
* `returnSim s p : DriverCellSim (returnDriver p) (returnDriverS s p)`: the column pieces have
  the cells of the structural reset paths (`numeric_source_list` of the the source analysis
  modules);
* `resetSim`, and the cell equalities of the continue tail (`tailMovesS_pos`), the head path
  (`headMovesS_pos`), the whole reset (`resetScheduleS_positions`), and the chain
  (`walkMovesS_pos`).

Only positions and control are compared; no tile of the structural tail is identified with a
numeric tile.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver
open Tile.Construction.Prefix.ProbeTailCellSim
open Tile.Construction.Prefix.ProbeTailDrivers
open Tile.Construction.Chain.Chain (Entry Cell cellPos addCell col dec mv atE atL)
open Tile.Construction.Prefix.Q6serGen (Parity PState pdelta pHead)

/-! ## 1. The PROBE row driver -/

theorem bitOf_eq_sourceParity (p : Parity) : bitOf p =
    Tile.Construction.Probe.Lu.sourceParity p := by
  cases p <;> rfl

/-- The numeric handoff exists exactly at the `done` states of the translated state. -/
theorem pHead_isSome (p : Parity) (t : PState) :
    isDone (Tile.Construction.Passes.Lift.ProbeState.sourceState t) = (pHead p t).isSome := by
  cases p <;> cases t <;> rfl

/-- The station cells agree (`station_positions_eq`). -/
theorem probe_template_pos (s : Fin 4) (p : Parity) (q : PState) (b : Bool) :
    ((Tile.Construction.Prefix.ProbeStation.stationPiece (bitOf p)
        (Tile.Construction.Passes.Lift.ProbeState.sourceState q)
      b).map fun m => (m.1, stationTileS s m.2)).map Prod.fst =
        (Tile.Construction.Probe.Probe.localMoves p q b).map Prod.fst := by
  rw [Tile.Construction.Passes.Lift.ProbeStationGeometry.station_positions_eq, List.map_map,
    bitOf_eq_sourceParity]
  rfl

/-- Liveness agrees: the structural row ends exactly when the numeric handoff exists. -/
theorem probe_live (p : Parity) (q : PState) (b : Bool) :
    isDone
        (Tile.Construction.Prefix.ProbeState.step
        (Tile.Construction.Passes.Lift.ProbeState.sourceState q) b).2 =
      (pHead p (pdelta q b).2).isSome := by
  rw [← Tile.Construction.Passes.Lift.ProbeTransition.pdelta_next, pHead_isSome]

/-- **The structural PROBE driver simulates the numeric one cell for cell.** -/
def probeSim (s : Fin 4) (p : Parity) :
    DriverCellSim (Tile.Construction.Probe.Probe.probeDriver p) (probeDriverS s p) where
  state := Tile.Construction.Passes.Lift.ProbeState.sourceState
  step q b := Tile.Construction.Passes.Lift.ProbeTransition.pdelta_next q b
  shift := rfl
  template_pos q b := probe_template_pos s p q b
  first_pos _ _ := rfl
  exit_pos _ _ final := by cases final <;> rfl
  carried _ b final := by cases b <;> cases final <;> rfl
  parent _ _ _ := rfl
  live q b := probe_live p q b

/-- The row drivers of every generation. -/
def rowSim (s : Fin 4) (n m : ℕ) (ds : List Bool) (k : ℕ) :
    DriverCellSim (Tile.Construction.Probe.RowFrame.rowDriver n m ds k) (rowDriverS s n m ds k) :=
  (probeSim s (Tile.Construction.Probe.RowFrame.rowParity k)).offset
      (Tile.Construction.Probe.RowFrame.rowOffset n m ds k)

/-! ## 2. The reset -/

private theorem renderMove_fst (s : Fin 4) (L : List (PhysicalMove 3 String)) :
    (L.map (renderMove s)).map Prod.fst = L.map Prod.fst := by
  simp only [List.map_map, Function.comp_def, renderMove]

/-- The column pieces have the cells of the structural reset paths. -/
theorem colS_pos (s : Fin 4) (p : Parity) (first : Bool) :
    (colS s p first).map Prod.fst = (mv (Tile.Construction.Probe.Reset.colT p first)).map
        Prod.fst := by
  unfold colS Tile.Construction.Probe.Reset.colT
  rw [renderMove_fst]
  simp only [mv, List.map_append]
  have hw := congrArg (List.map Prod.fst) (Tile.Construction.Reset.West.numeric_source_list p)
  have hf := congrArg (List.map Prod.fst)
    (Tile.Construction.Reset.TailHead.numeric_middleFork_source_list p)
  simp only [List.map_map, Function.comp_def] at hw hf
  cases first
  · have hl := congrArg (List.map Prod.fst) (Tile.Construction.Reset.LowerMiddle.numeric_source_list
      p)
    simp only [List.map_map, Function.comp_def] at hl
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def]
    rw [← hl, ← hw, ← hf]
    rfl
  · have hl := congrArg (List.map Prod.fst) (Tile.Construction.Reset.LowerFirst.numeric_source_list
      p)
    simp only [List.map_map, Function.comp_def] at hl
    simp only [↓reduceIte, List.map_map, Function.comp_def]
    rw [← hl, ← hw, ← hf]
    rfl

theorem colHead_pos (s : Fin 4) (p : Parity) (first : Bool) :
    (colFirstS s p first).1 = (dec (Tile.Construction.Probe.Reset.colHead p first)).1 := by
  cases first
  · have h := Tile.Construction.Reset.LowerMiddle.lowerMiddle_position p 0
    have he : Tile.Construction.Probe.Reset.colHead p false =
        Tile.Construction.Reset.LowerMiddle.lowerMiddleEntry p 0 := by
      cases p <;> rfl
    rw [he]
    exact h.symm
  · have h := Tile.Construction.Reset.LowerFirst.lowerFirst_position p 0
    have he : Tile.Construction.Probe.Reset.colHead p true =
        Tile.Construction.Reset.LowerFirst.lowerFirstEntry p 0 := by
      cases p <;> rfl
    rw [he]
    exact h.symm

theorem colExit_pos (s : Fin 4) (p : Parity) (final : Bool) :
    (colExitS s p final).1 = (dec (Tile.Construction.Probe.Reset.colExit p final)).1 := by
  cases final
  · change Position.translate (cellPos (col (-1))) (colFirstS s p false).1 =
      (dec (atE (col (-1)) (Tile.Construction.Probe.Reset.colHead p false))).1
    rw [Tile.Construction.Chain.Chain.dec_atE, colHead_pos]
    rfl
  · have h := Tile.Construction.Reset.TailHead.head_position p 0
    have he : Tile.Construction.Probe.Reset.colExit p true =
        Tile.Construction.Reset.TailHead.headEntry p 0 := by
      cases p <;> rfl
    change (Tile.Construction.Reset.TailHead.headSourceMove p 0).1 = _
    rw [he]
    exact h.symm

/-- **The structural column driver simulates the numeric one cell for cell.** -/
def returnSim (s : Fin 4) (p : Parity) :
    DriverCellSim (Tile.Construction.Probe.Reset.returnDriver p) (returnDriverS s p) where
  state := id
  step _ _ := rfl
  shift := rfl
  template_pos q _ := colS_pos s p q
  first_pos q _ := colHead_pos s p q
  exit_pos _ _ final := colExit_pos s p final
  carried _ _ _ := rfl
  parent _ _ _ := rfl
  live _ _ := rfl

def resetSim (s : Fin 4) (p : Parity) (n : ℕ) :
    DriverCellSim (Tile.Construction.Probe.Reset.resetDriver p n) (resetDriverS s p n) :=
  (returnSim s p).offset _

theorem tailMovesS_pos (s : Fin 4) (p : Parity) :
    (tailMovesS s p).map Prod.fst = (Tile.Construction.Probe.Reset.tailMoves p).map Prod.fst := by
  unfold tailMovesS Tile.Construction.Probe.Reset.tailMoves
  rw [renderMove_fst, ← Tile.Construction.Reset.TailHead.numeric_tail_source_list]
  simp only [mv, List.map_map, Function.comp_def]
  rfl

theorem headMovesS_pos (s : Fin 4) (p : Parity) (n : ℕ) :
    (headMovesS s p n).map Prod.fst = (Tile.Construction.Probe.Reset.headMoves p n).map
        Prod.fst := by
  have h := congrArg (List.map Prod.fst)
    (Tile.Construction.Reset.TailHead.numeric_head_source_list_atE (col (-(n : ℤ))) p)
  simp only [List.map_map, Function.comp_def] at h
  unfold headMovesS Tile.Construction.Probe.Reset.headMoves
  simp only [mv, atL, List.map_map, Function.comp_def]
  have e1 : ∀ x : Fin 51,
      (translateMove (cellPos (col (-(n : ℤ))))
        (renderMove s (Tile.Construction.Reset.TailHead.headSourceMove p x))).1 =
      (translateMove (cellPos (col (-(n : ℤ))))
        (Tile.Construction.Reset.TailHead.headSourceMove p x)).1 := fun _ => rfl
  simp only [e1]
  rw [← h]
  rfl

private theorem placements_pos {S : System 3 String}
    {SN : System 3 Tile.Construction.Prefix.Q6serGen.Label}
    (L : List (PhysicalMove 3 String)) (LN : List (PhysicalMove 3
        Tile.Construction.Prefix.Q6serGen.Label))
    (h : L.map Prod.fst = LN.map Prod.fst) :
    (L.map (Move.toPlacement S)).map (·.position) =
      (LN.map (Move.toPlacement SN)).map (·.position) := by
  simpa only [List.map_map, Function.comp_def, Move.toPlacement_position] using h

/-- **The structural reset has the cells of the numeric reset.** -/
theorem resetScheduleS_positions (S : System 3 String)
    (SN : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (s : Fin 4) (p : Parity) (n : ℕ) :
    (resetScheduleS S s p n).map (·.position) =
      (Tile.Construction.Probe.Reset.resetSchedule SN p n).map (·.position) := by
  unfold resetScheduleS Tile.Construction.Probe.Reset.resetSchedule
  simp only [List.map_append]
  rw [placements_pos _ _ (tailMovesS_pos s p), placements_pos _ _ (headMovesS_pos s p n)]
  congr 2
  exact (resetSim s p n).passSchedule_positions S SN true _

theorem resetScheduleAtS_positions (S : System 3 String)
    (SN : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (v : Position 3) (s : Fin 4) (p : Parity) (r : ℕ) :
    (resetScheduleAtS S v s p r).map (·.position) =
      (Tile.Construction.Probe.RowLedger.resetScheduleAt SN v p r).map (·.position) := by
  unfold resetScheduleAtS Tile.Construction.Probe.RowLedger.resetScheduleAt
  have h := congrArg (List.map (Position.translate v)) (resetScheduleS_positions S SN s p r)
  simpa only [List.map_map, Function.comp_def] using h

/-! ## 3. The chain -/

private theorem zipWith_fst {α β γ δ : Type} (h : α → γ) (g : α → β → δ) :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      (List.zipWith (fun a b => (h a, g a b)) l1 l2).map Prod.fst = l1.map h
  | [], [], _ => rfl
  | a :: l1, b :: l2, hl => by
      simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq, true_and]
      exact zipWith_fst h g l1 l2 (by simpa using hl)
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

theorem roles_length (k : Tile.Construction.Prefix.Q6serGen.CKind) (hk : k ≠ .X) :
    (Tile.Construction.Prefix.Q6serGen.chainTmpl k).length =
        (Tile.Construction.Passes.Lift.ChainStock.roles k).length := by
  have h := congrArg List.length (Tile.Construction.Passes.Lift.ChainStock.chain_source k hk)
  simpa only [List.length_map] using h

/-- A chain piece has the cells of the numeric piece. -/
theorem pmS_pos (s : Fin 4) (x : Tile.Construction.Prefix.Q6serGen.CKind × ℤ) (hx : x.1 ≠ .X) :
    (pmS s x).map Prod.fst = (Tile.Construction.Chain.Chain.pm x).map Prod.fst := by
  unfold pmS
  rw [zipWith_fst (fun c => cellPos (addCell (col x.2) c))
    (fun _ r => renderS s (Tile.Construction.Passes.Lift.ChainStock.faces r))]
  · simp only [Tile.Construction.Chain.Chain.pm, mv, atL, List.map_map, Function.comp_def]
    rfl
  · rw [List.length_map]
    exact roles_length x.1 hx

theorem routeS_pos (s : Fin 4) :
    ∀ pieces : List (Tile.Construction.Prefix.Q6serGen.CKind × ℤ), (∀ x ∈ pieces, x.1 ≠ .X) →
      (routeS s pieces).map Prod.fst = (Tile.Construction.Chain.Chain.route pieces).map Prod.fst
  | [], _ => rfl
  | x :: r, h => by
      simp only [routeS, Tile.Construction.Chain.Chain.route, List.map_append]
      rw [pmS_pos s x (h x List.mem_cons_self),
        routeS_pos s r (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem mtail_ne_X (n : ℕ) : ∀ x ∈ Tile.Construction.Chain.Chain.mtail n, x.1 ≠ .X := by
  induction n with
  | zero => simp [Tile.Construction.Chain.Chain.mtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih x hx

private theorem qtail_ne_X (n : ℕ) (c : ℤ) : ∀ x ∈ Tile.Construction.Chain.Chain.qtail c n,
    x.1 ≠ .X := by
  induction n generalizing c with
  | zero => simp [Tile.Construction.Chain.Chain.qtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih (c + 1) x hx

private theorem wtail_ne_X (n : ℕ) (c : ℤ) : ∀ x ∈ Tile.Construction.Chain.Chain.wtail c n,
    x.1 ≠ .X := by
  induction n generalizing c with
  | zero => simp [Tile.Construction.Chain.Chain.wtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih (c - 1) x hx

/-- **The structural chain has the cells of the numeric chain.** -/
theorem walkMovesS_pos (s : Fin 4) (n m : ℕ) :
    (walkMovesS s n m).map Prod.fst = (Tile.Construction.Chain.Chain.walkMoves n m).map
        Prod.fst := by
  apply routeS_pos
  intro x hx
  simp only [List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | rfl | hx | hx | hx
  · simp
  · simp
  · exact mtail_ne_X n x hx
  · exact qtail_ne_X n 2 x hx
  · exact wtail_ne_X m n x hx

end Tile.Construction.Probe.TailSim

#print axioms Tile.Construction.Probe.TailSim.probeSim
#print axioms Tile.Construction.Probe.TailSim.returnSim
#print axioms Tile.Construction.Probe.TailSim.resetScheduleAtS_positions
#print axioms Tile.Construction.Probe.TailSim.walkMovesS_pos
