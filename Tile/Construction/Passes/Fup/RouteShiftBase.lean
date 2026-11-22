/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.SeamTables
public import Tile.Construction.Passes.Fup.StockFast
import all Tile.Construction.Passes.Fup.PieceGenerated
import Tile.Construction.Passes.Fup.TypedRows

@[expose] public section


/-!
# FUP route checks transport from pass `0` to every pass: the transport and the row condition

The tables of pass `j` are those of pass `0` with every stock row shifted by `876 * j`
(`Tile.Construction.Passes.Fup.Tables.stationTable_shift` and its siblings), and the cells do not
move. `rawRouteCheck` reads, at every tile but the last, the cells and the receivers of the tile's
row.  So if the receivers of row `r + n` are those of row `r` shifted by `n` (`RowShift`), the
check of the shifted route equals the check of the original one
(`rawRouteCheck_shiftEntries`).  A face whose neighbour is a blocker of the route is never
read for receivers, so the condition is only needed on the other faces (`ShiftOK`).  The
route-check modules then decide pass `0` only.

The row condition follows from the pass relabelling of the stock
(`Tile.Construction.Passes.Fup.StockG.rowShift_censusG`, from the generator).  It fails, as
designed, in two places, both excluded:
* the `zm` face of the launch tile (`launchRow 0 p`), whose label is shared with the
  previous pass's rows; its neighbour `(-1,1,0)` is a station blocker (`covered_fast`);
* the last head tile of parity `e` at the last pass (its `zp` face meets the FAN face
  instead of a next launch); it is excluded by `j < 8`, the only place it is needed.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteShift

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Fup.PieceGenerated
open Tile.Construction.Passes.Fup.Fup
open Tile.Construction.Passes.Fup.Tables
open Tile.Construction.Passes.Fup.RouteTables
open Tile.Construction.Passes.Fup.SeamTables
open Tile.Construction.Passes.Fup.TypedRows (stationT_row_lt firstT_row_lt segT_row_lt headT_row_lt
  stationT_row_ne firstT_row_ne segT_row_ne headT_dropLast_row_ne mem_dropLast_map)

/-! ### The check over a receiver parameter

All transport lemmas are proved for `rawRouteCheckG R`, the route check with the receiver
lookup `R` of a stock row as a variable, and specialised once to the stock by
`rawRouteCheck_eq`.  So no tactic in them can unfold the literal stock (`rfl`, `simp` and
`congrArg` see only the variable `R`). -/

/-- `rawRouteCheck` with the receivers of a stock row as a parameter. -/
def rawRouteCheckG (R : ℕ → Direction 3 → Array ℕ) : List Cell → List Entry → Bool
  | _, [] => true
  | _, [_] => true
  | occupied, current :: next :: rest =>
      decide (cellNbr current.cell (cellDir current.cell next.cell) = next.cell) &&
      decide (next.cell ∉ occupied) &&
      decide (R current.row (cellDir current.cell next.cell) = #[next.row]) &&
      ((directions 3).all fun d => decide (d = cellDir current.cell next.cell) ||
        decide (cellNbr current.cell d ∈ occupied) ||
        decide (R current.row d = #[])) &&
      rawRouteCheckG R (current.cell :: occupied) (next :: rest)

/-- The receivers of a stock row in one direction. -/
def stockR (r : ℕ) (d : Direction 3) : Array ℕ := receiverIndices (inventoryTileAt r) d

theorem stockR_eq (r : ℕ) (d : Direction 3) :
    stockR r d = receiverIndices (inventoryTileAt r) d := rfl

theorem rawRouteCheck_eq : ∀ (occupied : List Cell) (route : List Entry),
    rawRouteCheck occupied route = rawRouteCheckG stockR occupied route
  | _, [] => rfl
  | _, [_] => rfl
  | occupied, current :: next :: rest => by
      simp only [rawRouteCheck, rawRouteCheckG]
      rw [rawRouteCheck_eq (current.cell :: occupied) (next :: rest)]
      rfl

/-- At a route tile `e` with blockers `occupied`: every face either faces a blocker or its
receivers at row `e.row + n` are those at `e.row` shifted by `n`. -/
def ShiftOKG (R : ℕ → Direction 3 → Array ℕ) (n : ℕ) (occupied : List Cell) (e : Entry) :
    Prop :=
  ∀ d, cellNbr e.cell d ∈ occupied ∨ R (e.row + n) d = (R e.row d).map (· + n)

theorem list_map_add_inj (n : ℕ) : ∀ {a b : List ℕ}, a.map (· + n) = b.map (· + n) → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: a, y :: b, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [Nat.add_right_cancel h.1, list_map_add_inj n h.2]

theorem map_add_inj (n : ℕ) {a b : Array ℕ} (h : a.map (· + n) = b.map (· + n)) : a = b := by
  apply Array.toList_inj.mp
  have h' := congrArg Array.toList h
  simp only [Array.toList_map] at h'
  exact list_map_add_inj n h'

theorem map_add_singleton (n k : ℕ) : (#[k] : Array ℕ).map (· + n) = #[k + n] := by simp

theorem map_add_empty (n : ℕ) : (#[] : Array ℕ).map (· + n) = #[] := by simp

theorem decide_map_add_singleton (n k : ℕ) (a : Array ℕ) :
    decide (a.map (· + n) = #[k + n]) = decide (a = #[k]) :=
  decide_eq_decide.mpr ⟨fun h => map_add_inj n (by rw [h, map_add_singleton]),
    fun h => by rw [h, map_add_singleton]⟩

theorem decide_map_add_empty (n : ℕ) (a : Array ℕ) :
    decide (a.map (· + n) = #[]) = decide (a = #[]) :=
  decide_eq_decide.mpr ⟨fun h => map_add_inj n (by rw [h, map_add_empty]),
    fun h => by rw [h, map_add_empty]⟩

theorem ShiftOKG.mono {R : ℕ → Direction 3 → Array ℕ} {n : ℕ} {occ occ' : List Cell}
    {e : Entry}
    (hs : ∀ c ∈ occ, c ∈ occ') (h : ShiftOKG R n occ e) : ShiftOKG R n occ' e :=
  fun d => (h d).imp (hs _) id

theorem step_shiftG (R : ℕ → Direction 3 → Array ℕ) (n : ℕ) (occupied : List Cell)
    (c x c' x' : Entry) (hc : c'.cell = c.cell) (hcr : c'.row = c.row + n)
    (hx : x'.cell = x.cell) (hxr : x'.row = x.row + n) (h : ShiftOKG R n occupied c) :
    (decide (cellNbr c'.cell (cellDir c'.cell x'.cell) = x'.cell) &&
      decide (x'.cell ∉ occupied) &&
      decide (R c'.row (cellDir c'.cell x'.cell) = #[x'.row])) =
    (decide (cellNbr c.cell (cellDir c.cell x.cell) = x.cell) &&
      decide (x.cell ∉ occupied) &&
      decide (R c.row (cellDir c.cell x.cell) = #[x.row])) := by
  rw [hc, hcr, hx, hxr]
  rcases h (cellDir c.cell x.cell) with h | h
  · by_cases hn : cellNbr c.cell (cellDir c.cell x.cell) = x.cell
    · have hm : x.cell ∈ occupied := hn ▸ h
      simp only [hm, not_true_eq_false, decide_false, Bool.and_false, Bool.false_and]
    · simp only [hn, decide_false, Bool.false_and]
  · rw [h, decide_map_add_singleton]

theorem faces_shiftG (R : ℕ → Direction 3 → Array ℕ) (n : ℕ) (occupied : List Cell)
    (c c' : Entry) (dir : Direction 3) (hcell : c'.cell = c.cell) (hrow : c'.row = c.row + n)
    (h : ShiftOKG R n occupied c) :
    ((directions 3).all fun d => decide (d = dir) || decide (cellNbr c'.cell d ∈ occupied) ||
        decide (R c'.row d = #[])) =
    ((directions 3).all fun d => decide (d = dir) || decide (cellNbr c.cell d ∈ occupied) ||
        decide (R c.row d = #[])) := by
  rw [hcell, hrow]
  refine congrArg (List.all (directions 3)) (funext fun d => ?_)
  rcases h d with h | h
  · simp only [decide_eq_true h, Bool.or_true, Bool.true_or]
  · rw [h, decide_map_add_empty]

/-- **Route checks transport along a row shift.**  Shifting every stock row of a route by
`n` keeps its cells, so the check of the shifted route reads the same cells and, at every
tile but the last, the receivers shifted by `n` on the faces it reads. -/
theorem rawRouteCheckG_shiftEntries (R : ℕ → Direction 3 → Array ℕ) (n : ℕ) :
    ∀ (occupied : List Cell) (route : List Entry),
    (∀ e ∈ route.dropLast, ShiftOKG R n occupied e) →
    rawRouteCheckG R occupied (shiftEntries n route) = rawRouteCheckG R occupied route
  | _, [], _ => rfl
  | _, [_], _ => rfl
  | occupied, current :: next :: rest, h => by
      have hc : ShiftOKG R n occupied current := h current (by simp)
      have hr : ∀ e ∈ (next :: rest).dropLast, ShiftOKG R n (current.cell :: occupied) e :=
        fun e he => (h e (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ he)).mono
          (fun _ hm => List.mem_cons_of_mem _ hm)
      have ih := rawRouteCheckG_shiftEntries R n (current.cell :: occupied) (next :: rest) hr
      change rawRouteCheckG R occupied
        (shiftEntry n current :: shiftEntry n next :: shiftEntries n rest) = _
      simp only [rawRouteCheckG]
      rw [step_shiftG R n occupied current next (shiftEntry n current) (shiftEntry n next)
          rfl rfl rfl rfl hc,
        faces_shiftG R n occupied current (shiftEntry n current) _ rfl rfl hc, ← ih]
      rfl

/-! ### The stock instance -/

/-- The receivers of stock row `r + n` in direction `d` are those of row `r` shifted by `n`. -/
def RowShiftDir (n r : ℕ) (d : Direction 3) : Prop :=
  stockR (r + n) d = (stockR r d).map (· + n)

/-- `ShiftOKG` at the stock. -/
def ShiftOK (n : ℕ) (occupied : List Cell) (e : Entry) : Prop := ShiftOKG stockR n occupied e

/-- A route that ends in an exit, shifted. -/
theorem rawRouteCheck_shift_append (n : ℕ) (occupied : List Cell) (t : List Entry) (x : Entry)
    (h : ∀ e ∈ t, ShiftOK n occupied e) (h0 : rawRouteCheck occupied (t ++ [x]) = true) :
    rawRouteCheck occupied (shiftEntries n t ++ [shiftEntry n x]) = true := by
  have hs : shiftEntries n t ++ [shiftEntry n x] = shiftEntries n (t ++ [x]) := by
    simp only [shiftEntries, List.map_append, List.map_cons, List.map_nil]
  rw [rawRouteCheck_eq] at h0 ⊢
  rw [hs, rawRouteCheckG_shiftEntries stockR n occupied (t ++ [x])
    (by rw [List.dropLast_concat]; exact h), h0]

/-- A route without an exit, shifted. -/
theorem rawRouteCheck_shift (n : ℕ) (occupied : List Cell) (t : List Entry)
    (h : ∀ e ∈ t.dropLast, ShiftOK n occupied e) (h0 : rawRouteCheck occupied t = true) :
    rawRouteCheck occupied (shiftEntries n t) = true := by
  rw [rawRouteCheck_eq] at h0 ⊢
  rw [rawRouteCheckG_shiftEntries stockR n occupied t h, h0]

/-! ## The exits shift with their pass -/

theorem exitTable_shift (j : Fin 9) (p final : Bool) :
    exitTable j p final = shiftEntry (876 * j.val) (exitTable 0 p final) := by
  cases final
  · change ((31 : ℤ), (1 : ℤ), (1 : ℤ), launchRow j p) =
      ((31 : ℤ), (1 : ℤ), (1 : ℤ), launchRow 0 p + 876 * j.val)
    rw [launchRow_shift]
  · change ((31 : ℤ), (2 : ℤ), (0 : ℤ), resetRow j p) =
      ((31 : ℤ), (2 : ℤ), (0 : ℤ), resetRow 0 p + 876 * j.val)
    rw [resetRow_shift]

theorem prefixExit_shift (j : Fin 9) (p : Bool) :
    prefixExit j p = shiftEntry (876 * j.val) (prefixExit 0 p) := by
  change ((31 : ℤ), (8 : ℤ), (4 : ℤ), segRow j p true) =
    ((31 : ℤ), (8 : ℤ), (4 : ℤ), segRow 0 p true + 876 * j.val)
  rw [segRow_shift]

theorem segExit_shift (j : Fin 9) (p final : Bool) :
    segExit j p final = shiftEntry (876 * j.val) (segExit 0 p final) := by
  cases final
  · change ((-1 : ℤ), (8 : ℤ), (4 : ℤ), segRow j p false) =
      ((-1 : ℤ), (8 : ℤ), (4 : ℤ), segRow 0 p false + 876 * j.val)
    rw [segRow_shift]
  · change ((-1 : ℤ), (8 : ℤ), (6 : ℤ), headRow j p) =
      ((-1 : ℤ), (8 : ℤ), (6 : ℤ), headRow 0 p + 876 * j.val)
    rw [headRow_shift]

theorem nextLU_shift (j : Fin 9) (p : Bool) (hj : j.val < 8) :
    nextLU j p = shiftEntry (876 * j.val) (nextLU 0 p) := by
  have h1 : (j + 1 : Fin 9).val = j.val + 1 := by
    rw [Fin.val_add, Nat.mod_eq_of_lt (by change j.val + 1 < 9; omega)]
    rfl
  have h0 : ((0 : Fin 9) + 1).val = 1 := rfl
  change ((-1 : ℤ), (18 : ℤ), (8 : ℤ), launchRow (j + 1) (!p)) =
    ((-1 : ℤ), (18 : ℤ), (8 : ℤ), launchRow (0 + 1) (!p) + 876 * j.val)
  rw [launchRow_shift (j + 1), launchRow_shift (0 + 1), h1, h0,
    show 876 * (j.val + 1) = 876 * 1 + 876 * j.val by omega, Nat.add_assoc]

/-! ## The row condition on the stock -/

/-- The launch tile's `zm` face, the one designed exception to `RowShiftDir`. -/
def launchZmB (r : ℕ) (d : Direction 3) : Bool :=
  decide (d = zm) && (r == launchRow 0 false || r == launchRow 0 true)

/-- Every entry of a pass-`0` table that is not the last tile of its route, both parities. -/
def bodyEntries : List Entry :=
  stationTable 0 false false ++ stationTable 0 false true ++ segTable 0 false true ++
    segTable 0 false false ++ prefixTable 0 false ++ headBody 0 false ++
  stationTable 0 true false ++ stationTable 0 true true ++ segTable 0 true true ++
    segTable 0 true false ++ prefixTable 0 true ++ headBody 0 true

/-- A fact about every body entry, from the four families (rows are kept by the `x` shifts). -/
theorem bodyEntries_forall {P : Entry → Prop}
    (hst : ∀ p b : Bool, ∀ e ∈ stationTable 0 p b, P e)
    (hseg : ∀ p east : Bool, ∀ e ∈ segTable 0 p east, P e)
    (hpre : ∀ p : Bool, ∀ e ∈ prefixTable 0 p, P e)
    (hhd : ∀ p : Bool, ∀ e ∈ headBody 0 p, P e) : ∀ e ∈ bodyEntries, P e := by
  have app : ∀ l₁ l₂ : List Entry, (∀ e ∈ l₁, P e) → (∀ e ∈ l₂, P e) → ∀ e ∈ l₁ ++ l₂, P e :=
    fun _ _ h₁ h₂ e he => (List.mem_append.mp he).elim (h₁ e) (h₂ e)
  unfold bodyEntries
  exact (app _ _ (app _ _ (app _ _ (app _ _ (app _ _
      (app _ _ (app _ _ (app _ _ (app _ _ (app _ _ (app _ _ (hst false false) (hst false true))
      (hseg false true)) (hseg false false)) (hpre false)) (hhd false)) (hst true false))
      (hst true true)) (hseg true true)) (hseg true false)) (hpre true)) (hhd true))

/-- Every body row is a template row (`Tile.Construction.Passes.Fup.TypedRows`: each entry is linked
to its template), so below `876`. -/
theorem bodyEntries_row_lt : ∀ e ∈ bodyEntries, e.row < 876 := by
  refine bodyEntries_forall ?_ ?_ ?_ ?_
  · intro p b e he
    cases p <;> cases b
    · exact stationT_row_lt .even false e he
    · exact stationT_row_lt .even true e he
    · exact stationT_row_lt .odd false e he
    · exact stationT_row_lt .odd true e he
  · intro p east e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p <;> cases east
    · exact segT_row_lt .even false e' he'
    · exact segT_row_lt .even true e' he'
    · exact segT_row_lt .odd false e' he'
    · exact segT_row_lt .odd true e' he'
  · intro p e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p
    · exact firstT_row_lt .even e' he'
    · exact firstT_row_lt .odd e' he'
  · intro p e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp (List.dropLast_subset _ he)
    cases p
    · exact headT_row_lt .even e' he'
    · exact headT_row_lt .odd e' he'

/-- No body entry sits at a launch row (`432`, `875`: the head's last tile, the only template with
a launch label). -/
theorem bodyEntries_row_ne : ∀ e ∈ bodyEntries, e.row ≠ 432 ∧ e.row ≠ 875 := by
  refine bodyEntries_forall ?_ ?_ ?_ ?_
  · intro p b e he
    cases p <;> cases b
    · exact stationT_row_ne .even false e he
    · exact stationT_row_ne .even true e he
    · exact stationT_row_ne .odd false e he
    · exact stationT_row_ne .odd true e he
  · intro p east e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p <;> cases east
    · exact segT_row_ne .even false e' he'
    · exact segT_row_ne .even true e' he'
    · exact segT_row_ne .odd false e' he'
    · exact segT_row_ne .odd true e' he'
  · intro p e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p
    · exact firstT_row_ne .even e' he'
    · exact firstT_row_ne .odd e' he'
  · intro p e he
    obtain ⟨e', he', rfl⟩ := mem_dropLast_map (shiftX (-1)) (headRaw 0 p) he
    cases p
    · exact headT_dropLast_row_ne .even e' he'
    · exact headT_dropLast_row_ne .odd e' he'

/-! The row check of a pass is cut into blocks of 128 rows, one declaration each: a kernel check
reads only the rows and buckets it asks for (`Tile.Construction.Passes.Fup.StockFast`), so the peak
follows the size of the largest block. -/

end Tile.Construction.Passes.Fup.RouteShift
