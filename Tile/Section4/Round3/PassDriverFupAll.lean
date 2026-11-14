/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverFupTables
public import Tile.Section4.Round3.PassDriverFupStationCheckE
public import Tile.Section4.Round3.PassDriverFupStationCheckO
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Init.Prelude
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Int.Basic
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Defs
import all Init.Core
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Mathlib.Data.Finset.Dedup
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Data.Int.LeastGreatest
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Data.Fintype.Option
import all Mathlib.Order.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Mathlib.Order.PropInstances
import all Mathlib.Order.Bounds.Defs
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Order.Directed
import all Init.Data.Array.Basic
import all Mathlib.Data.Fin.Tuple.Basic
import all Init.WF
import all Mathlib.Logic.Function.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Mathlib.Algebra.BigOperators.Group.Finset.Defs
import all Mathlib.Order.Hom.Basic
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Logic.Function.Defs
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Mathlib.Order.RelIso.Basic
import all Mathlib.Order.Defs.Prop
import all Init.Data.Ord.Basic
import all Mathlib.Data.Set.Defs
import all Init.Data.Array.DecidableEq
import all Mathlib.Data.Finset.Empty
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Int.ConditionallyCompleteOrder
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Set.Basic
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Nat.Find
import all Mathlib.Data.Finset.Option
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Data.Int.Order.Basic
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.ConditionallyCompleteLattice.Defs

@[expose] public section


/-!
# The FUP station driver for every state and both parities (BOARD P11)

`PassDriverFup.fupDriver1E` is the station driver of `FUP.1` at parity `e`.
This module generalizes it to all nine FUP states and both generation
parities.  FUP is `lift.copy_driver("FUP", ...)`: one nine-state identity
driver table (`delta[(s,b)] = (b,s)`, the source analysis), so for a fixed parity `p` the
whole family is ONE `PassDriver.Driver 3 Label` with `State := Fin 9`
(`j` stands for `FUP.(j+1)`) and `step := fun s _ => s`; the entered state
selects the station template and the stock rows, and never changes inside a
pass.

The geometry is the the source analysis geometry verified against the instrumented
`fup_replay.py` trace (ROUND5-FUP-the source analysis-GEOMETRY-REPLAY): all blocker and
parent offsets are `j`- and parity-independent in the station frame
(`PassDriverFup.readGuardCell`, `PassDriverFup.exitGuardCell`, launch parent
`(-1,1,0)`, fork `(31,1,0)`).  The per-state tables and their kernel checks
are in `PassDriverFupTables`; the 72 whole-inventory route checks
(9 states × 2 parities × 2 bits × 2 finalities) are in `PassDriverFupStationCheckE`
and `PassDriverFupStationCheckO`.

* `fupDriver p`: the station driver at parity `p` (`false` = `e`).
* `fup_obligations p`: every obligation of `Driver.pass_forced` holds.
* `fup_pass_forced`: from a `PassCut`, the station row of any pass
  `FUP.(j+1)` at any parity, over any word, is one forced prefix placing
  exactly the station schedule and ending at the declared handoff.
* `fupDriver_false_zero_template`: at `(j, p) = (0, e)` the templates are
  those of `fupDriver1E`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverFupAll

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.PassDriverFUPPieceGenerated
open Tile.Section4.Round3.PassDriverFup
open Tile.Section4.Round3.PassDriverFupTables

/-! ## The route check, all 72 cases -/

/-- **The whole-inventory route check of every station**: every state, parity,
bit and finality, with blockers the read guard, the exit guard and the
launch parent. -/
theorem stationTable_route (j : Fin 9) (p b final : Bool) :
    rawRouteCheck [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))]
      (stationTable j p b ++ [exitTable j p final]) = true := by
  cases p
  · exact PassDriverFupStationCheckE.route_e j b final
  · exact PassDriverFupStationCheckO.route_o j b final

/-! ## The driver -/

/-- **The FUP station driver at parity `p`** (`false` = `e`, `true` = `o`).
`State := Fin 9`, state `j` being `FUP.(j+1)`; the table is the identity, so
the state entered at the start of a pass is the state of every station. -/
def fupDriver (p : Bool) : Driver 3 Label where
  State := Fin 9
  step := fun s _ => s
  shift := pos (-32) 0 0
  template := fun j b => (stationTable j p b).map decodeEntry
  first := fun j _ => decodeEntry ((-1), 1, 1, launchRow j p)
  exit := fun j _ final => decodeEntry (exitTable j p final)
  carried := fun _ b final => {readGuard b, exitGuard final}
  parent := fun _ _ _ => {pos (-1) 1 0}
  live := fun _ _ => true

/-- Cross-check against the `FUP.1`/`e` instance: same station templates. -/
theorem fupDriver_false_zero_template (b : Bool) :
    (fupDriver false).template (0 : Fin 9) b = fupDriver1E.template () b := by
  cases b <;> rfl

/-- Cross-check against the `FUP.1`/`e` instance: same exits. -/
theorem fupDriver_false_zero_exit (b final : Bool) :
    (fupDriver false).exit (0 : Fin 9) b final = fupDriver1E.exit () b final := by
  cases final <;> rfl

theorem cellPos_launchParent : cellPos (((-1 : ℤ), (1 : ℤ), (0 : ℤ)) : Cell) = pos (-1) 1 0 := by
  funext axis; fin_cases axis <;> simp [cellPos, pos]

theorem fup_carried_eq (b final : Bool) (j : Fin 9) (p : Bool) :
    ((([readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))] : List Cell).map
        cellPos)).toFinset = (fupDriver p).carried j b final ∪ (fupDriver p).parent j b final := by
  show ((([readGuardCell b, exitGuardCell final, ((-1:ℤ),(1:ℤ),(0:ℤ))] : List Cell).map
      cellPos)).toFinset =
    ({readGuard b, exitGuard final} : Finset (Position 3)) ∪ {pos (-1) 1 0}
  ext x
  simp [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
    Finset.mem_insert, Finset.mem_singleton, readGuard, exitGuard, cellPos_launchParent]

/-! ## The separation extent

The lo face `x = -1` carries the launch at both parities and, at parity `o`,
the guide column; the hi face `x = 31` carries the fork and the sheared
cells with `z ≥ 6`, `y ≤ 9`.  After the shift `-32` the hi face lands on
`x = -1` at cells that are either the launch parent `(-1,1,0)` or have
`z ≥ 6` and `y ≤ 9`, none of which is a lo-face cell. -/

/-- The `Extent` of the FUP station templates at parity `p`. -/
def fupExtent (p : Bool) : (fupDriver p).Extent where
  axis := 0
  lo := -1
  hi := 31
  Lo := fun q => (q 2 ≤ 2 ∧ q ≠ pos (-1) 1 0) ∨ 13 ≤ q 1
  Hi := fun q => q = pos 31 1 0 ∨ (6 ≤ q 2 ∧ q 1 ≤ 9)
  lo_lt_hi := by norm_num
  shift_axis := by simp [fupDriver, pos]
  extent := by
    intro j b q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    have h := stationTable_extent j p b e he
    simpa [decodeEntry] using h
  lo_face := by
    intro j b q hq hlo
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    have hlo' : e.cell.1 = -1 := by simpa [decodeEntry] using hlo
    rcases stationTable_lo_face j p b e he hlo' with ⟨hz, hne⟩ | hy
    · left
      refine ⟨?_, ?_⟩
      · show cellPos e.cell 2 ≤ 2
        rw [cellPos_two]; exact hz
      · show cellPos e.cell ≠ pos (-1) 1 0
        rw [← cellPos_launchParent]
        exact fun h => hne (cellPos_injective h)
    · right
      show 13 ≤ cellPos e.cell 1
      rw [cellPos_one]; exact hy
  hi_face := by
    intro j b q hq hhi
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    have hhi' : e.cell.1 = 31 := by simpa [decodeEntry] using hhi
    rcases stationTable_hi_face j p b e he hhi' with hcell | ⟨hz, hy⟩
    · left
      show cellPos e.cell = pos 31 1 0
      rw [hcell]
      decide
    · right
      show 6 ≤ cellPos e.cell 2 ∧ cellPos e.cell 1 ≤ 9
      rw [cellPos_two, cellPos_one]
      exact ⟨hz, hy⟩
  faces_apart := by
    rintro q (rfl | ⟨h6, h9⟩) (⟨h1, h2⟩ | h13)
    · apply h2
      funext axis
      fin_cases axis <;> simp [fupDriver, pos, Position.translate_apply]
    · simp [fupDriver, pos, Position.translate_apply] at h13
    · simp [fupDriver, pos, Position.translate_apply] at h1
      omega
    · simp [fupDriver, pos, Position.translate_apply] at h13
      omega
  exit_extent := by
    intro j b _
    have heq : (fupDriver p).exit j b true = decodeEntry (31, 2, 0, resetRow j p) := rfl
    rw [heq]
    show (-1:ℤ) ≤ cellPos ((31:ℤ), (2:ℤ), (0:ℤ)) 0 ∧ cellPos ((31:ℤ), (2:ℤ), (0:ℤ)) 0 ≤ 31
    rw [cellPos_zero]
    norm_num
  exit_lo := by
    intro j b _ h
    exfalso
    have heq : (fupDriver p).exit j b true = decodeEntry (31, 2, 0, resetRow j p) := rfl
    rw [heq] at h
    have h' : cellPos ((31:ℤ), (2:ℤ), (0:ℤ)) 0 = (-1:ℤ) := h
    rw [cellPos_zero] at h'
    norm_num at h'

/-! ## The obligations -/

set_option backward.isDefEq.respectTransparency false in
/-- **Every obligation of `Driver.pass_forced`** for the FUP station driver
at parity `p`, all nine states. -/
theorem fup_obligations (p : Bool) (S : System 3 Label) (hphysics : S.glue = physics) :
    (fupDriver p).Obligations S portIndex where
  head_first := by
    intro j b
    show ((stationTable j p b).map decodeEntry).head? = some (decodeEntry ((-1), 1, 1, launchRow j p))
    rw [List.head?_map, stationTable_head]
    rfl
  nodup := by
    intro j b final _
    show ((stationTable j p b).map decodeEntry ++ [decodeEntry (exitTable j p final)]).map Prod.fst
      |>.Nodup
    have heq : (stationTable j p b).map decodeEntry ++ [decodeEntry (exitTable j p final)] =
        (stationTable j p b ++ [exitTable j p final]).map decodeEntry := by
      rw [List.map_append]; rfl
    rw [heq]
    exact nodup_of_cells _ (stationTable_cells_nodup j p b final)
  route := by
    intro j b final _
    have hraw := rawRouteCheck_sound S hphysics _ _ (stationTable_route j p b final)
    have heq : (stationTable j p b ++ [exitTable j p final]).map decodeEntry =
        (fupDriver p).template j b ++ [(fupDriver p).exit j b final] := by
      show (stationTable j p b ++ [exitTable j p final]).map decodeEntry =
        (stationTable j p b).map decodeEntry ++ [decodeEntry (exitTable j p final)]
      rw [List.map_append]; rfl
    rw [heq] at hraw
    rwa [fup_carried_eq b final j p] at hraw
  exit_nonfinal := by
    intro j b b'
    show decodeEntry ((-1), 1, 1, launchRow j p) =
      translateMove (pos (-32) 0 0) (decodeEntry (31, 1, 1, launchRow j p))
    apply Prod.ext
    · show cellPos ((-1:ℤ), (1:ℤ), (1:ℤ)) =
        Position.translate (pos (-32) 0 0) (cellPos ((31:ℤ), (1:ℤ), (1:ℤ)))
      funext axis
      fin_cases axis <;> simp [cellPos, pos, Position.translate_apply]
    · rfl
  parent_produced := by
    intro j b b' final q hq
    simp only [fupDriver, Finset.mem_singleton] at hq
    subst hq
    refine ⟨decodeEntry (31, 1, 0, forkRow j p), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨_, stationTable_fork_mem j p b, rfl⟩
    · show pos (-1) 1 0 = Position.translate (pos (-32) 0 0) (cellPos ((31:ℤ),(1:ℤ),(0:ℤ)))
      funext axis
      fin_cases axis <;> simp [pos, cellPos, Position.translate_apply]
  separated := (fupExtent p).separated
  exit_separated := (fupExtent p).exit_separated

/-! ## The pass theorem -/

/-- **The station row of every FUP pass is forced.**  In the FUP system (tile
set the FUP stock, all glue strengths one, temperature one), for every
parity `p`, entered state `FUP.(j+1)` (`j : Fin 9`), input row `b :: w` and
start state `st`, from a `PassCut` (read guards and exit guards of every
station occupied, the first launch parent occupied, every station route and
the reset cell vacant, the first launch the unique enabled move) the system
has one forced prefix placing exactly the station schedule of the row, whose
endpoint frontier is exactly the declared handoff (the first tile of the
pass's own return route). -/
theorem fup_pass_forced (p : Bool) (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics) (hτ : S.temperature = 1)
    (w : List Bool) (j : Fin 9) (b : Bool) (st : S.State)
    (hcut : (fupDriver p).PassCut S st j b w) :
    ∃ (L : ℕ) (F : ForcedPrefix S L),
      F.state 0 = st ∧
      List.ofFn (fun i : Fin L =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
        (fupDriver p).passSchedule S j (b :: w) ∧
      ∃ fr : EnabledFrontier S (F.state (Fin.last L)),
        fr.moves = {(fupDriver p).finalExit j b w} := by
  have hindex : portIndex.checkB S.tileSet = true := by
    rw [hstock]; exact portIndex_check
  exact (fupDriver p).pass_forced S portIndex (fup_obligations p S hphysics) hindex hτ
    w j b st (by simp [fupDriver]) hcut

/-- The entered state is the state of every station (identity table). -/
theorem fupDriver_lastStation_fst (p : Bool) (j : Fin 9) (b : Bool) (w : List Bool) :
    ((fupDriver p).lastStation j b w).1 = j := by
  induction w generalizing b with
  | nil => rfl
  | cons b' w ih => exact ih b'

/-- The declared handoff of a pass: the final exit is the first tile of the
entered state's own return route, stock row `resetRow j p` at `(31,2,0)` in
the frame of the last station (which sits at the lattice origin). -/
theorem fupDriver_finalExit (p : Bool) (j : Fin 9) (b : Bool) (w : List Bool) :
    (fupDriver p).finalExit j b w = decodeEntry (31, 2, 0, resetRow j p) := by
  unfold Driver.finalExit
  rw [fupDriver_lastStation_fst]
  rfl

#print axioms fup_obligations
#print axioms fup_pass_forced

end Tile.Section4.Round3.PassDriverFupAll
