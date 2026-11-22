/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module

@[expose] public section


/-!
# The side digit of the BF machine

The BF pass driver has one machine per winner side `d ∈ {0, 1, 2, 3}`. They are one machine: the
side-`d` table is the side-`0` table with the transitions of three states rewired by the two bits of
`d`, the states that test the side digit. Bit `0` rewires states `961` and `2836` (option rows `2 *
state + read`), bit `1` rewires state `428`. Every other row, the key table, the symbol codes and
the whole station stock are the same on all four sides
(`.tilecc/rebuild/tables/gen_round5_bf_side_tables.py` checked this against the former literal
tables of all eight side/parity files, entry for entry).
-/

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BFSide

/-- The option rows `(index, options)` that bit `0` of the side digit sets (states `961` and
`2836`). -/
def bit0Rows : List (Nat × List (Bool × Nat)) :=
  [(1922, [(false, 1502)]), (1923, [(true, 1501)]), (5672, [(false, 1500)]), (5673, [(true, 1964)])]

/-- The option rows `(index, options)` that bit `1` of the side digit sets (state `428`). -/
def bit1Rows : List (Nat × List (Bool × Nat)) :=
  [(856, [(false, 652)]), (857, [(true, 653)])]

/-- Overwrite the given rows of an option table. -/
def setRows (t : List (List (Bool × Nat))) (rows : List (Nat × List (Bool × Nat))) :
    List (List (Bool × Nat)) :=
  rows.foldl (fun t r => t.set r.1 r.2) t

/-- The option table of side `d`, from the side-`0` table `base`. -/
def optTable (base : List (List (Bool × Nat))) (d : Nat) : List (List (Bool × Nat)) :=
  setRows (setRows base (if d % 2 = 1 then bit0Rows else []))
      (if d / 2 % 2 = 1 then bit1Rows else [])


/-- Overwriting entries preserves the number of option rows. -/
theorem setRows_length (t : List (List (Bool × Nat)))
    (rows : List (Nat × List (Bool × Nat))) :
    (setRows t rows).length = t.length := by
  induction rows generalizing t with
  | nil => rfl
  | cons row rows ih =>
      change (setRows (t.set row.1 row.2) rows).length = t.length
      rw [ih, List.length_set]

/-- A row predicate survives an overwrite when it holds for the new row. -/
theorem all_set (p : List (Bool × Nat) → Bool) (t : List (List (Bool × Nat)))
    (index : Nat) (row : List (Bool × Nat))
    (ht : t.all p = true) (hr : p row = true) :
    (t.set index row).all p = true := by
  induction t generalizing index with
  | nil => simp
  | cons head tail ih =>
      simp only [List.all_cons, Bool.and_eq_true] at ht
      cases index with
      | zero =>
          change (row :: tail).all p = true
          simpa only [List.all_cons, Bool.and_eq_true] using And.intro hr ht.2
      | succ index =>
          change (head :: tail.set index row).all p = true
          simpa only [List.all_cons, Bool.and_eq_true] using
            And.intro ht.1 (ih index ht.2)

/-- Every overwrite preserves a row predicate certified for each replacement. -/
theorem setRows_all (p : List (Bool × Nat) → Bool)
    (t : List (List (Bool × Nat))) (rows : List (Nat × List (Bool × Nat)))
    (ht : t.all p = true) (hr : rows.all (fun row => p row.2) = true) :
    (setRows t rows).all p = true := by
  induction rows generalizing t with
  | nil => exact ht
  | cons row rows ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hr
      change (setRows (t.set row.1 row.2) rows).all p = true
      exact ih _ (all_set p t row.1 row.2 ht hr.1) hr.2

/-- The side-digit changes preserve the number of rows for every base table. -/
theorem optTable_length (base : List (List (Bool × Nat))) (d : Nat) :
    (optTable base d).length = base.length := by
  simp only [optTable, setRows_length]

/-- Side-digit changes preserve any row property shared by the base and the
six replacement rows, without inspecting the generated table. -/
theorem optTable_all (p : List (Bool × Nat) → Bool)
    (base : List (List (Bool × Nat))) (d : Nat)
    (hb : base.all p = true)
    (hzero : bit0Rows.all (fun row => p row.2) = true)
    (hone : bit1Rows.all (fun row => p row.2) = true) :
    (optTable base d).all p = true := by
  have hzero' : (if d % 2 = 1 then bit0Rows else []).all
      (fun row => p row.2) = true := by
    split
    · exact hzero
    · rfl
  have hone' : (if d / 2 % 2 = 1 then bit1Rows else []).all
      (fun row => p row.2) = true := by
    split
    · exact hone
    · rfl
  unfold optTable
  exact setRows_all p _ _ (setRows_all p base _ hb hzero') hone'

end Tile.Construction.Select.Select.BFSide
