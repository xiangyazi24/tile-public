/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.P5TDrivers
import Tile.Section4.Round3.G1P5ProbeStationGeometry
import Tile.Section4.Round3.PassDriverProbeReset
import Tile.Section4.Round3.ProbeRowFrame

/-!
# Cell/control simulation of the numeric P5 drivers by the structural ones (P5T, step 3)

Route D of the source analysis transfers positional facts from the numeric `refP5` development to the
structural P5 tail through `P5TCellSim.DriverCellSim`.  This module instantiates it for
each driver pair and proves the position equalities of the non-driver pieces:

* `probeSim s p : DriverCellSim (probeDriver p) (probeDriverS s p)`: state map
  `ProbeState.sourceState`; transitions by `G1P5ProbeTransition.pdelta_next`;
  template cells by `G1P5ProbeStationGeometry.station_positions_eq`; liveness by
  `pHead_isSome` (the numeric handoff exists exactly at the `done` states);
* `rowSim`: the same after the row offset;
* `returnSim s p : DriverCellSim (returnDriver p) (returnDriverS s p)`: the column pieces have
  the cells of the structural reset paths (`numeric_source_list` of the the source analysis modules);
* `resetSim`, and the cell equalities of the continue tail (`tailMovesS_pos`), the head path
  (`headMovesS_pos`), the whole reset (`resetScheduleS_positions`), and the chain
  (`walkMovesS_pos`).

Only positions and control are compared; no tile of the structural tail is identified with a
numeric tile.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.P5TSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.P5TCellSim
open Tile.Section4.Round3.P5TDrivers
open Tile.Section4.Round3.PassDriverChain (Entry Cell cellPos addCell col dec mv atE atL)
open Tile.Section4.Round3.Q6serGen (Parity PState pdelta pHead)

/-! ## 1. The PROBE row driver -/

theorem bitOf_eq_sourceParity (p : Parity) : bitOf p = ProbeLu.sourceParity p := by
  cases p <;> rfl

/-- The numeric handoff exists exactly at the `done` states of the translated state. -/
theorem pHead_isSome (p : Parity) (t : PState) :
    isDone (ProbeState.sourceState t) = (pHead p t).isSome := by
  cases p <;> cases t <;> rfl

/-- The station cells agree (`station_positions_eq`). -/
theorem probe_template_pos (s : Fin 4) (p : Parity) (q : PState) (b : Bool) :
    ((Q6StructuralProbeStation.stationPiece (bitOf p) (ProbeState.sourceState q)
      b).map fun m => (m.1, stationTileS s m.2)).map Prod.fst =
        (PassDriverProbe.localMoves p q b).map Prod.fst := by
  rw [G1P5ProbeStationGeometry.station_positions_eq, List.map_map,
    bitOf_eq_sourceParity]
  rfl

/-- Liveness agrees: the structural row ends exactly when the numeric handoff exists. -/
theorem probe_live (p : Parity) (q : PState) (b : Bool) :
    isDone (Q6StructuralProbeState.step (ProbeState.sourceState q) b).2 =
      (pHead p (pdelta q b).2).isSome := by
  rw [← G1P5ProbeTransition.pdelta_next, pHead_isSome]

/-- **The structural PROBE driver simulates the numeric one cell for cell.** -/
def probeSim (s : Fin 4) (p : Parity) :
    DriverCellSim (PassDriverProbe.probeDriver p) (probeDriverS s p) where
  state := ProbeState.sourceState
  step q b := G1P5ProbeTransition.pdelta_next q b
  shift := rfl
  template_pos q b := probe_template_pos s p q b
  first_pos _ _ := rfl
  exit_pos _ _ final := by cases final <;> rfl
  carried _ b final := by cases b <;> cases final <;> rfl
  parent _ _ _ := rfl
  live q b := probe_live p q b

/-- The row drivers of every generation. -/
def rowSim (s : Fin 4) (n m : ℕ) (ds : List Bool) (k : ℕ) :
    DriverCellSim (ProbeRowFrame.rowDriver n m ds k) (rowDriverS s n m ds k) :=
  (probeSim s (ProbeRowFrame.rowParity k)).offset (ProbeRowFrame.rowOffset n m ds k)

/-! ## 2. The reset -/

private theorem mv_fst_map {β : Type} (f : Entry → PhysicalMove 3 β)
    (hf : ∀ e, (f e).1 = (dec e).1) (L : List Entry) :
    (mv L).map Prod.fst = (L.map f).map Prod.fst := by
  simp only [mv, List.map_map, Function.comp_def, hf]

private theorem renderMove_fst (s : Fin 4) (L : List (PhysicalMove 3 String)) :
    (L.map (renderMove s)).map Prod.fst = L.map Prod.fst := by
  simp only [List.map_map, Function.comp_def, renderMove]

/-- The column pieces have the cells of the structural reset paths. -/
theorem colS_pos (s : Fin 4) (p : Parity) (first : Bool) :
    (colS s p first).map Prod.fst = (mv (PassDriverProbeReset.colT p first)).map Prod.fst := by
  unfold colS PassDriverProbeReset.colT
  rw [renderMove_fst]
  simp only [mv, List.map_append]
  have hw := congrArg (List.map Prod.fst) (ResetWest.numeric_source_list p)
  have hf := congrArg (List.map Prod.fst)
    (ResetTailHead.numeric_middleFork_source_list p)
  simp only [List.map_map, Function.comp_def] at hw hf
  cases first
  · have hl := congrArg (List.map Prod.fst) (ResetLowerMiddle.numeric_source_list p)
    simp only [List.map_map, Function.comp_def] at hl
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def]
    rw [← hl, ← hw, ← hf]
    rfl
  · have hl := congrArg (List.map Prod.fst) (ResetLowerFirst.numeric_source_list p)
    simp only [List.map_map, Function.comp_def] at hl
    simp only [↓reduceIte, List.map_map, Function.comp_def]
    rw [← hl, ← hw, ← hf]
    rfl

theorem colHead_pos (s : Fin 4) (p : Parity) (first : Bool) :
    (colFirstS s p first).1 = (dec (PassDriverProbeReset.colHead p first)).1 := by
  cases first
  · have h := ResetLowerMiddle.lowerMiddle_position p 0
    have he : PassDriverProbeReset.colHead p false =
        ResetLowerMiddle.lowerMiddleEntry p 0 := by
      cases p <;> rfl
    rw [he]
    exact h.symm
  · have h := ResetLowerFirst.lowerFirst_position p 0
    have he : PassDriverProbeReset.colHead p true =
        ResetLowerFirst.lowerFirstEntry p 0 := by
      cases p <;> rfl
    rw [he]
    exact h.symm

theorem colExit_pos (s : Fin 4) (p : Parity) (final : Bool) :
    (colExitS s p final).1 = (dec (PassDriverProbeReset.colExit p final)).1 := by
  cases final
  · change Position.translate (cellPos (col (-1))) (colFirstS s p false).1 =
      (dec (atE (col (-1)) (PassDriverProbeReset.colHead p false))).1
    rw [PassDriverChain.dec_atE, colHead_pos]
    rfl
  · have h := ResetTailHead.head_position p 0
    have he : PassDriverProbeReset.colExit p true = ResetTailHead.headEntry p 0 := by
      cases p <;> rfl
    change (ResetTailHead.headSourceMove p 0).1 = _
    rw [he]
    exact h.symm

/-- **The structural column driver simulates the numeric one cell for cell.** -/
def returnSim (s : Fin 4) (p : Parity) :
    DriverCellSim (PassDriverProbeReset.returnDriver p) (returnDriverS s p) where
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
    DriverCellSim (PassDriverProbeReset.resetDriver p n) (resetDriverS s p n) :=
  (returnSim s p).offset _

theorem tailMovesS_pos (s : Fin 4) (p : Parity) :
    (tailMovesS s p).map Prod.fst = (PassDriverProbeReset.tailMoves p).map Prod.fst := by
  unfold tailMovesS PassDriverProbeReset.tailMoves
  rw [renderMove_fst, ← ResetTailHead.numeric_tail_source_list]
  simp only [mv, List.map_map, Function.comp_def]
  rfl

theorem headMovesS_pos (s : Fin 4) (p : Parity) (n : ℕ) :
    (headMovesS s p n).map Prod.fst = (PassDriverProbeReset.headMoves p n).map Prod.fst := by
  have h := congrArg (List.map Prod.fst)
    (ResetTailHead.numeric_head_source_list_atE (col (-(n : ℤ))) p)
  simp only [List.map_map, Function.comp_def] at h
  unfold headMovesS PassDriverProbeReset.headMoves
  simp only [mv, atL, List.map_map, Function.comp_def]
  have e1 : ∀ x : Fin 51,
      (translateMove (cellPos (col (-(n : ℤ))))
        (renderMove s (ResetTailHead.headSourceMove p x))).1 =
      (translateMove (cellPos (col (-(n : ℤ))))
        (ResetTailHead.headSourceMove p x)).1 := fun _ => rfl
  simp only [e1]
  rw [← h]
  rfl

private theorem placements_pos {S : System 3 String} {SN : System 3 Q6serGen.Label}
    (L : List (PhysicalMove 3 String)) (LN : List (PhysicalMove 3 Q6serGen.Label))
    (h : L.map Prod.fst = LN.map Prod.fst) :
    (L.map (Move.toPlacement S)).map (·.position) =
      (LN.map (Move.toPlacement SN)).map (·.position) := by
  simpa only [List.map_map, Function.comp_def, Move.toPlacement_position] using h

/-- **The structural reset has the cells of the numeric reset.** -/
theorem resetScheduleS_positions (S : System 3 String) (SN : System 3 Q6serGen.Label)
    (s : Fin 4) (p : Parity) (n : ℕ) :
    (resetScheduleS S s p n).map (·.position) =
      (PassDriverProbeReset.resetSchedule SN p n).map (·.position) := by
  unfold resetScheduleS PassDriverProbeReset.resetSchedule
  simp only [List.map_append]
  rw [placements_pos _ _ (tailMovesS_pos s p), placements_pos _ _ (headMovesS_pos s p n)]
  congr 2
  exact (resetSim s p n).passSchedule_positions S SN true _

theorem resetScheduleAtS_positions (S : System 3 String) (SN : System 3 Q6serGen.Label)
    (v : Position 3) (s : Fin 4) (p : Parity) (r : ℕ) :
    (resetScheduleAtS S v s p r).map (·.position) =
      (ProbeRowLedger.resetScheduleAt SN v p r).map (·.position) := by
  unfold resetScheduleAtS ProbeRowLedger.resetScheduleAt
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

theorem roles_length (k : Q6serGen.CKind) (hk : k ≠ .X) :
    (Q6serGen.chainTmpl k).length = (G1P5ChainStock.roles k).length := by
  have h := congrArg List.length (G1P5ChainStock.chain_source k hk)
  simpa only [List.length_map] using h

/-- A chain piece has the cells of the numeric piece. -/
theorem pmS_pos (s : Fin 4) (x : Q6serGen.CKind × ℤ) (hx : x.1 ≠ .X) :
    (pmS s x).map Prod.fst = (PassDriverChain.pm x).map Prod.fst := by
  unfold pmS
  rw [zipWith_fst (fun c => cellPos (addCell (col x.2) c))
    (fun _ r => renderS s (G1P5ChainStock.faces r))]
  · simp only [PassDriverChain.pm, mv, atL, List.map_map, Function.comp_def]
    rfl
  · rw [List.length_map]
    exact roles_length x.1 hx

theorem routeS_pos (s : Fin 4) :
    ∀ pieces : List (Q6serGen.CKind × ℤ), (∀ x ∈ pieces, x.1 ≠ .X) →
      (routeS s pieces).map Prod.fst = (PassDriverChain.route pieces).map Prod.fst
  | [], _ => rfl
  | x :: r, h => by
      simp only [routeS, PassDriverChain.route, List.map_append]
      rw [pmS_pos s x (h x List.mem_cons_self),
        routeS_pos s r (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem mtail_ne_X (n : ℕ) : ∀ x ∈ PassDriverChain.mtail n, x.1 ≠ .X := by
  induction n with
  | zero => simp [PassDriverChain.mtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih x hx

private theorem qtail_ne_X (n : ℕ) (c : ℤ) : ∀ x ∈ PassDriverChain.qtail c n, x.1 ≠ .X := by
  induction n generalizing c with
  | zero => simp [PassDriverChain.qtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih (c + 1) x hx

private theorem wtail_ne_X (n : ℕ) (c : ℤ) : ∀ x ∈ PassDriverChain.wtail c n, x.1 ≠ .X := by
  induction n generalizing c with
  | zero => simp [PassDriverChain.wtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih (c - 1) x hx

/-- **The structural chain has the cells of the numeric chain.** -/
theorem walkMovesS_pos (s : Fin 4) (n m : ℕ) :
    (walkMovesS s n m).map Prod.fst = (PassDriverChain.walkMoves n m).map Prod.fst := by
  apply routeS_pos
  intro x hx
  simp only [List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | rfl | hx | hx | hx
  · simp
  · simp
  · exact mtail_ne_X n x hx
  · exact qtail_ne_X n 2 x hx
  · exact wtail_ne_X m n x hx

end Tile.Section4.Round3.P5TSim

#print axioms Tile.Section4.Round3.P5TSim.probeSim
#print axioms Tile.Section4.Round3.P5TSim.returnSim
#print axioms Tile.Section4.Round3.P5TSim.resetScheduleAtS_positions
#print axioms Tile.Section4.Round3.P5TSim.walkMovesS_pos
