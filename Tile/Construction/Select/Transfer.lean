/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.Fast

@[expose] public section


/-!
# Moving a BF certificate to a sibling table

The eight BF tables `BF<d><π>` (winner side `d`, stock parity `π`) are close
relatives (`docs/refactor/BF-STRUCTURAL.md`, sibling transfer):

* all tables of one parity have the same stock (kinds, shapes, class sites,
  extras, heads, live keys) as the side-`0` table of that parity; only the
  machine tables `keyTable`, `optTable` differ;
* all eight have the same key table, and the two parities of one side have the
  same machine table;
* the machine table of side `d` differs from the side-`0` table only at the rows
  of a few states, and none of the ALIGN, PACE or SELECT codes can reach them.

This module proves the facts that carry a certificate from one table to a
sibling, so that each fact is checked by the kernel once, on the side-`0`
table, and every sibling inherits it.

* `Data.withTable D kt ot` — `D` with its machine tables replaced.  The stock
  checks of `Data.WF` read the stock only, so they are unchanged
  (`withTable_completeB`, `withTable_routeB`, `withTable_slots`, …: `rfl`).
* `Data.TablesAgree R D E` — at every state outside the list `R` the two
  machine tables have the same options, all of them leading outside `R`, and
  the key tables and live keys are equal.  Then every table run from a state
  outside `R` is the same in both (`TablesAgree.tableScan`), and so are the
  symbol, end and header checks of a code table whose codes lie outside `R`
  (`TablesAgree.scanCheckB_eq`, `endScanCheckB_eq`, `headerScanCheckB_eq`).
  `TablesAgree.of_check` gets it from one linear walk over the two tables
  (`rowsAgreeB`); `TablesAgree.of_eq` from equal tables, with `R = []`.
* `TreeOK.of_tables` — the fit of the record tree (`Tile.Construction.Select.Fast`) depends
  only on the key table and the number of rows (`build_snd_length`).
-/

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

/-- `build d l` leaves exactly the elements past the first `2^d - 1`. -/
theorem build_snd_length {α : Type} : ∀ (d : ℕ) (l : List α),
    (build d l).2.length = l.length - (2 ^ d - 1)
  | 0, l => by simp [build]
  | d + 1, l => by
      have ih1 := build_snd_length d l
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      have h1 : 0 < 2 ^ d := Nat.pow_pos (by decide)
      unfold build
      split
      · rename_i lt heq
        rw [heq] at ih1
        simp only [List.length_nil] at ih1 ⊢
        omega
      · rename_i lt v l2 heq
        rw [heq] at ih1
        have ih2 := build_snd_length d l2
        split
        rename_i rt l3 heq2
        rw [heq2] at ih2
        simp only [List.length_cons] at ih1 ih2 ⊢
        omega

/-- **The tree fit moves to a table with the same key table and as many rows.** -/
theorem TreeOK.of_tables {D E : Data} (h : TreeOK D) (hk : E.keyTable = D.keyTable)
    (ho : E.optTable.length = D.optTable.length) : TreeOK E := by
  unfold TreeOK at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have hl := congrArg List.length h1
    rw [build_snd_length, zipRecs_length] at hl
    apply List.eq_nil_of_length_eq_zero
    rw [build_snd_length, zipRecs_length, hk]
    exact hl
  · rw [ho, hk]
    exact h2

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

/-! ## The stock is untouched by the machine tables -/

/-- The data `D` with the machine tables `kt`, `ot` in place of its own. -/
def withTable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ))) : Data :=
  { D with keyTable := kt, optTable := ot }

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

theorem withTable_luKind : (D.withTable kt ot).luKind = D.luKind := rfl

theorem withTable_extras : (D.withTable kt ot).extras = D.extras := rfl

theorem withTable_choiceKind : (D.withTable kt ot).choiceKind = D.choiceKind := rfl

/-- The class-site check reads the stock only. -/
theorem withTable_completeB : (D.withTable kt ot).completeB = D.completeB := rfl

/-- The route check reads the stock only (by the recursion of `routeB`). -/
theorem withTable_routeB_apply (b bp final : Bool) :
    ∀ (occ : List (Tile.Geometry.Position 3)) (l : List Slot),
      (D.withTable kt ot).routeB b bp final occ l = D.routeB b bp final occ l
  | _, [] => by simp only [routeB]
  | occ, [x] => by
      simp only [routeB]
      rfl
  | occ, x :: y :: rest => by
      simp only [routeB, withTable_routeB_apply b bp final (x.1 :: occ) (y :: rest)]
      rfl

theorem withTable_routeB : (D.withTable kt ot).routeB = D.routeB := by
  funext b bp final occ l
  exact withTable_routeB_apply D kt ot b bp final occ l

end WithTable

/-! ## Machine tables that agree outside a set of states -/

/-- One walk over two option tables (row `i` belongs to state `i / 2`): the
tables have the same length, and every row of a state outside `R` is the same
in both, with all targets outside `R`. -/
def rowsAgreeB (R : List ℕ) : ℕ → List (List (Bool × ℕ)) → List (List (Bool × ℕ)) → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | _, _ :: _, [] => false
  | i, l :: ls, l' :: ls' =>
      (R.contains (i / 2) || (decide (l = l') && l.all fun o => !R.contains o.2)) &&
        rowsAgreeB R (i + 1) ls ls'

theorem rowsAgreeB_spec (R : List ℕ) : ∀ (i : ℕ) (ls ls' : List (List (Bool × ℕ))),
    rowsAgreeB R i ls ls' = true → ls.length = ls'.length ∧
      ∀ j, R.contains ((i + j) / 2) = false →
        ls.getD j [] = ls'.getD j [] ∧ ∀ o ∈ ls.getD j [], R.contains o.2 = false
  | _, [], [], _ => ⟨rfl, fun j _ => by simp⟩
  | _, [], _ :: _, h => by simp [rowsAgreeB] at h
  | _, _ :: _, [], h => by simp [rowsAgreeB] at h
  | i, l :: ls, l' :: ls', h => by
      simp only [rowsAgreeB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.all_eq_true, Bool.not_eq_true'] at h
      obtain ⟨hrow, hrest⟩ := h
      obtain ⟨hlen, hget⟩ := rowsAgreeB_spec R (i + 1) ls ls' hrest
      refine ⟨by simp [hlen], fun j hj => ?_⟩
      cases j with
      | zero =>
        simp only [Nat.add_zero] at hj
        simp only [List.getD_cons_zero]
        rcases hrow with h0 | ⟨h1, h2⟩
        · rw [hj] at h0
          exact absurd h0 (by decide)
        · exact ⟨h1, h2⟩
      | succ j =>
        simp only [List.getD_cons_succ]
        exact hget j (by rw [show i + 1 + j = i + (j + 1) by omega]; exact hj)

/-- **Two machine tables agree outside `R`**: at every state outside `R` they
have the same options, all leading outside `R` (and `0`, the target of a
missing option, is outside `R`); the key tables and live keys are equal. -/
structure TablesAgree (R : List ℕ) (D E : Data) : Prop where
  zero : R.contains 0 = false
  opts : ∀ s, R.contains s = false → ∀ b, D.opts s b = E.opts s b
  targets : ∀ s, R.contains s = false → ∀ b, ∀ o ∈ D.opts s b, R.contains o.2 = false
  keys : D.keyTable = E.keyTable
  live : D.liveKeys = E.liveKeys

/-- The agreement from one walk over the two option tables. -/
theorem TablesAgree.of_check {R : List ℕ} {D E : Data} (hz : R.contains 0 = false)
    (h : rowsAgreeB R 0 D.optTable E.optTable = true) (hk : D.keyTable = E.keyTable)
    (hl : D.liveKeys = E.liveKeys) : TablesAgree R D E := by
  obtain ⟨-, hget⟩ := rowsAgreeB_spec R 0 _ _ h
  have hrow : ∀ s, R.contains s = false → ∀ b : Bool,
      R.contains ((0 + (2 * s + b.toNat)) / 2) = false := by
    intro s hs b
    have : (0 + (2 * s + b.toNat)) / 2 = s := by
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    rw [this]
    exact hs
  exact ⟨hz, fun s hs b => (hget _ (hrow s hs b)).1, fun s hs b => (hget _ (hrow s hs b)).2,
    hk, hl⟩

/-- Equal machine tables agree everywhere. -/
theorem TablesAgree.of_eq {D E : Data} (ho : D.optTable = E.optTable)
    (hk : D.keyTable = E.keyTable) (hl : D.liveKeys = E.liveKeys) : TablesAgree [] D E where
  zero := rfl
  opts := fun s _ b => by unfold Data.opts; rw [ho]
  targets := fun _ _ _ _ _ => rfl
  keys := hk
  live := hl

/-- Every code of a code table lies outside `R`. -/
theorem out_of_all {α : Type} {R : List ℕ} {ct : List (α × ℕ)}
    (hc : ct.all (fun x => !R.contains x.2) = true) {x : α × ℕ} (hx : x ∈ ct) :
    R.contains x.2 = false := by
  rw [List.all_eq_true] at hc
  simpa using hc x hx

/-- Nothing lies in the empty list. -/
theorem all_out_nil {α : Type} (ct : List (α × ℕ)) :
    ct.all (fun x => !([] : List ℕ).contains x.2) = true :=
  List.all_eq_true.2 fun _ _ => rfl

theorem all_congr_mem {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem getD_target {R : List ℕ} (hz : R.contains 0 = false) : ∀ (l : List (Bool × ℕ)),
    (∀ o ∈ l, R.contains o.2 = false) → ∀ i, R.contains (l.getD i (false, 0)).2 = false
  | [], _, _ => by simpa using hz
  | o :: _, hl, 0 => by simpa using hl o (by simp)
  | _ :: l, hl, i + 1 => by
      simp only [List.getD_cons_succ]
      exact getD_target hz l (fun x hx => hl x (by simp [hx])) i

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

/-- Outside `R` the two tables choose the same option. -/
theorem pick (h : TablesAgree R D E) {s : ℕ} (hs : R.contains s = false) :
    D.pick s = E.pick s := by
  funext b a
  unfold Data.pick
  rw [h.opts s hs b]

/-- The chosen option of a state outside `R` leads outside `R`. -/
theorem pick_target (h : TablesAgree R D E) {s : ℕ} (hs : R.contains s = false) (b a : Bool) :
    R.contains (D.pick s b a).2 = false := by
  unfold Data.pick
  split <;> exact getD_target h.zero _ (h.targets s hs b) _

/-- **Table runs from outside `R` are the same in both tables.** -/
theorem tableScan (h : TablesAgree R D E) :
    ∀ (w : List (Bool × Bool)) (s : ℕ), R.contains s = false → D.tableScan s w = E.tableScan s w
  | [], _, _ => rfl
  | σ :: w, s, hs => by
      have ih := TablesAgree.tableScan h w (D.pick s σ.1 σ.2).2 (h.pick_target hs σ.1 σ.2)
      simp only [Data.tableScan]
      rw [ih, h.pick hs]

theorem tableScan_fun (h : TablesAgree R D E) {s : ℕ} (hs : R.contains s = false) :
    D.tableScan s = E.tableScan s :=
  funext fun w => h.tableScan w s hs

/-- The agreement is symmetric. -/
theorem symm (h : TablesAgree R D E) : TablesAgree R E D where
  zero := h.zero
  opts := fun s hs b => (h.opts s hs b).symm
  targets := fun s hs b o ho => h.targets s hs b o (by rw [h.opts s hs b]; exact ho)
  keys := h.keys.symm
  live := h.live.symm

/-- A row of `D` from a state outside `R` is a row of `E`, and leads outside `R`. -/
theorem row_transfer (h : TablesAgree R D E) (hn : D.n = E.n) {r : Row} (hr : r ∈ D.rows)
    (hR : R.contains r.s = false) : r ∈ E.rows ∧ R.contains r.t = false := by
  obtain ⟨hlt, hmem⟩ := (D.mem_rows r).1 hr
  refine ⟨(E.mem_rows r).2 ⟨by rw [← hn]; exact hlt, ?_⟩, h.targets r.s hR r.b _ hmem⟩
  rw [← h.opts r.s hR r.b]
  exact hmem

theorem keyOf_eq (h : TablesAgree R D E) : D.keyOf = E.keyOf := by
  funext t
  unfold Data.keyOf
  rw [h.keys]

theorem keyOK_eq (h : TablesAgree R D E) : D.keyOK = E.keyOK := by
  funext kid k i
  unfold Data.keyOK
  rw [h.live]

section Scan

variable {σ : Type} [DecidableEq σ]

/-- **The symbol check of a code table outside `R` is the same in both tables.** -/
theorem scanCheckB_eq (h : TablesAgree R D E) (step : σ → Sym → Sym × σ)
    (adm : σ → Sym → Bool) (alpha : List Sym) {ct : List (σ × ℕ)}
    (hc : ct.all (fun x => !R.contains x.2) = true) :
    D.scanCheckB step adm alpha ct = E.scanCheckB step adm alpha ct := by
  unfold Data.scanCheckB
  refine all_congr_mem fun x hx => ?_
  unfold Data.rowCheckB
  rw [h.tableScan_fun (out_of_all hc hx)]

/-- **The end check of a code table outside `R` is the same in both tables.** -/
theorem endScanCheckB_eq (h : TablesAgree R D E) (key : σ → Key) (kid : Key → Option ℕ)
    {ct : List (σ × ℕ)} (hc : ct.all (fun x => !R.contains x.2) = true) :
    D.endScanCheckB key kid ct = E.endScanCheckB key kid ct := by
  unfold Data.endScanCheckB
  refine all_congr_mem fun x hx => ?_
  try dsimp only
  rw [h.tableScan_fun (out_of_all hc hx), h.keyOf_eq, h.keyOK_eq]

/-- **The header check from a start state outside `R` is the same in both tables.** -/
theorem headerScanCheckB_eq (h : TablesAgree R D E) (ct : List (σ × ℕ)) {start : ℕ}
    (hs : R.contains start = false) (q0 : σ) :
    D.headerScanCheckB ct start q0 = E.headerScanCheckB ct start q0 := by
  unfold Data.headerScanCheckB
  rw [h.pick hs]

theorem scanCheckB (h : TablesAgree R D E) {step : σ → Sym → Sym × σ}
    {adm : σ → Sym → Bool} {alpha : List Sym} {ct : List (σ × ℕ)}
    (hc : ct.all (fun x => !R.contains x.2) = true)
    (hD : D.scanCheckB step adm alpha ct = true) : E.scanCheckB step adm alpha ct = true :=
  (h.scanCheckB_eq step adm alpha hc).symm.trans hD

theorem endScanCheckB (h : TablesAgree R D E) {key : σ → Key} {kid : Key → Option ℕ}
    {ct : List (σ × ℕ)} (hc : ct.all (fun x => !R.contains x.2) = true)
    (hD : D.endScanCheckB key kid ct = true) : E.endScanCheckB key kid ct = true :=
  (h.endScanCheckB_eq key kid hc).symm.trans hD

theorem headerScanCheckB (h : TablesAgree R D E) {ct : List (σ × ℕ)} {start : ℕ} {q0 : σ}
    (hs : R.contains start = false)
    (hD : D.headerScanCheckB ct start q0 = true) : E.headerScanCheckB ct start q0 = true :=
  (h.headerScanCheckB_eq ct hs q0).symm.trans hD

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select

#print axioms Tile.Construction.Select.TraceTable.TreeOK.of_tables
#print axioms Tile.Construction.Select.Select.Data.TablesAgree.of_check
#print axioms Tile.Construction.Select.Select.Data.TablesAgree.scanCheckB
#print axioms Tile.Construction.Select.Select.Data.TablesAgree.endScanCheckB
#print axioms Tile.Construction.Select.Select.Data.TablesAgree.headerScanCheckB
