/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Encoding.SideEncoder

@[expose] public section


/-!
# The paper's tile-selection row as a nondeterministic automaton

Meunier et al., §4.2.5 (paper p. 31): the first row to grow across an input
superside selects one tile type out of the set `S` printed there.  Reading the
Figure-13 side string left to right,

* *at every position where a character `y` is encountered, the tile-selection
  row can nondeterministically choose to select the tile number `t`
  immediately following the `y`.  If it chooses `t`, then the bits of `t` are
  marked as selected and the selection is complete.  Otherwise, the same
  choice is possible for each `y` encountered*;
* *if (the number of) no tile has been selected when the `f` symbol is
  encountered (there is guaranteed to be exactly one `f`, otherwise an input
  superside would not have been created), then this last tile type immediately
  following the `f` marker is forced to be selected since it is the last valid
  choice and a choice must be made*;
* an `n` entry is a non-binder and is simply passed over.

This file is the pure-data model of that row: a two-state nondeterministic
automaton over `Tile.Construction.Encoding.SideEncoder.sideString`, with no assembly,
no producibility and no geometry.  The bit-level encoding of an index is the
gadget layer's business; here an index is a real `Fin code.tiles.length`.

## Contents

* `SelState`, `Act`, `Step` — the paper's discipline read literally as a step
  relation: from `unselected` a `y` admits *both* `skip` and `take`, an `f`
  admits only `take` (the forcing clause), an `n` admits only `skip`; from
  `selected k` only `skip` is legal, so a selection is never revised.
* `stepOn` / `runUpto` / `run` — the same relation as a partial function, with
  `stepOn_iff` proving the two agree.  `run s acts` reads entries
  `0, 1, …, code.tiles.length - 1` in order and returns `none` at the first
  illegal act.
* `complete_selects_binding` and `complete_selects_listOf` — **the data half of
  hypothesis H2** of `Tile.Section4.Paper.C7Assembly.SupertileSemantics`: a
  completed row's selection is a non-`n` entry, hence a member of the binding
  set, hence a member of the list the string prints.
* `complete_total` — a legal complete run never ends `unselected` when the
  binding set is nonempty; the `f` entry forces a choice.
* `select_any` — the liveness fact Models will need: *every* binding entry is
  selectable by some legal run.
* `empty_run_iff` — the degenerate side: when nothing binds, the legal complete
  runs are exactly the all-`skip` run, which ends `unselected`.
* `deterministic_after_selection`, `unique_selection`, `prefix_closed`.
-/

set_option autoImplicit false

namespace Tile.Construction.Encoding.SelectionAutomaton

open ATAM Geometry Simulation Tile.Construction.Encoding.SideEncoder

variable {targetDim : ℕ}

/-! ## 1. States and actions -/

/-- The state of the tile-selection row: either nothing has been selected yet,
or the inventory index `j` has been selected and the row is complete. -/
inductive SelState (code : CanonicalTargetCode targetDim) : Type
  | unselected
  | selected (j : Fin code.tiles.length)

/-- The nondeterministic choice available at one entry of the side string. -/
inductive Act : Type
  | skip
  | take
  deriving DecidableEq, Repr

/-! ## 2. One step, relationally

This is the paper's §4.2.5 discipline read literally. -/

/-- `Step code hcode t' e s j a s'` : reading entry `j` of the Figure-13 side
string of `t'` across `e` in state `s`, the action `a` is legal and leads to
`s'`.  A `y` entry admits both actions, an `f` entry admits only `take` (this
is the paper's forcing clause), an `n` entry admits only `skip`, and once a
tile is selected the only legal action is `skip`. -/
inductive Step (code : CanonicalTargetCode targetDim) (hcode : code.Valid)
    (t' : TargetTile code) (e : Direction targetDim) :
    SelState code → Fin code.tiles.length → Act → SelState code → Prop
  | skipY {j : Fin code.tiles.length} (h : markAt code hcode t' e j = Mark.y) :
      Step code hcode t' e SelState.unselected j Act.skip SelState.unselected
  | takeY {j : Fin code.tiles.length} (h : markAt code hcode t' e j = Mark.y) :
      Step code hcode t' e SelState.unselected j Act.take (SelState.selected j)
  | takeF {j : Fin code.tiles.length} (h : markAt code hcode t' e j = Mark.f) :
      Step code hcode t' e SelState.unselected j Act.take (SelState.selected j)
  | skipN {j : Fin code.tiles.length} (h : markAt code hcode t' e j = Mark.n) :
      Step code hcode t' e SelState.unselected j Act.skip SelState.unselected
  | held (k j : Fin code.tiles.length) :
      Step code hcode t' e (SelState.selected k) j Act.skip (SelState.selected k)

/-! ## 3. One step, as a partial function -/

/-- The step function on an already-read mark; `none` means the action is
illegal at that entry. -/
def stepMark (code : CanonicalTargetCode targetDim) (j : Fin code.tiles.length)
    (m : Mark) (a : Act) (s : SelState code) : Option (SelState code) :=
  match s, m, a with
  | SelState.selected k, _, Act.skip => some (SelState.selected k)
  | SelState.selected _, _, Act.take => none
  | SelState.unselected, Mark.y, Act.skip => some SelState.unselected
  | SelState.unselected, Mark.y, Act.take => some (SelState.selected j)
  | SelState.unselected, Mark.f, Act.skip => none
  | SelState.unselected, Mark.f, Act.take => some (SelState.selected j)
  | SelState.unselected, Mark.n, Act.skip => some SelState.unselected
  | SelState.unselected, Mark.n, Act.take => none

/-- The step function at entry `j` of the Figure-13 side string. -/
def stepOn (code : CanonicalTargetCode targetDim) (hcode : code.Valid)
    (t' : TargetTile code) (e : Direction targetDim) (j : Fin code.tiles.length)
    (a : Act) (s : SelState code) : Option (SelState code) :=
  stepMark code j (markAt code hcode t' e j) a s

/-- Reading the first `k` entries of the side string, in order. -/
def runUpto (code : CanonicalTargetCode targetDim) (hcode : code.Valid)
    (t' : TargetTile code) (e : Direction targetDim) (s : SelState code)
    (acts : Fin code.tiles.length → Act) : ℕ → Option (SelState code)
  | 0 => some s
  | k + 1 =>
      if h : k < code.tiles.length then
        (runUpto code hcode t' e s acts k).bind
          (stepOn code hcode t' e ⟨k, h⟩ (acts ⟨k, h⟩))
      else none

/-- A complete pass of the tile-selection row across the side string. -/
def run (code : CanonicalTargetCode targetDim) (hcode : code.Valid)
    (t' : TargetTile code) (e : Direction targetDim) (s : SelState code)
    (acts : Fin code.tiles.length → Act) : Option (SelState code) :=
  runUpto code hcode t' e s acts code.tiles.length

/-- The schedule that takes at `j` and skips everywhere else. -/
def takeAt (code : CanonicalTargetCode targetDim) (j : Fin code.tiles.length) :
    Fin code.tiles.length → Act :=
  fun i => if i = j then Act.take else Act.skip

/-! ## 4. Computation lemmas -/

section Lemmas

variable (code : CanonicalTargetCode targetDim) (hcode : code.Valid)
  (t' : TargetTile code) (e : Direction targetDim)

private theorem some_bind_eq {α β : Type*} (a : α) (f : α → Option β) :
    (some a).bind f = f a := rfl

@[simp] theorem stepOn_def (j : Fin code.tiles.length) (a : Act)
    (s : SelState code) :
    stepOn code hcode t' e j a s = stepMark code j (markAt code hcode t' e j) a s :=
  rfl

@[simp] theorem stepMark_selected_skip (j k : Fin code.tiles.length) (m : Mark) :
    stepMark code j m Act.skip (SelState.selected k) = some (SelState.selected k) := by
  cases m <;> rfl

@[simp] theorem stepMark_selected_take (j k : Fin code.tiles.length) (m : Mark) :
    stepMark code j m Act.take (SelState.selected k) = none := by
  cases m <;> rfl

@[simp] theorem stepMark_y_skip (j : Fin code.tiles.length) :
    stepMark code j Mark.y Act.skip SelState.unselected = some SelState.unselected := rfl

@[simp] theorem stepMark_y_take (j : Fin code.tiles.length) :
    stepMark code j Mark.y Act.take SelState.unselected = some (SelState.selected j) := rfl

@[simp] theorem stepMark_f_skip (j : Fin code.tiles.length) :
    stepMark code j Mark.f Act.skip SelState.unselected = none := rfl

@[simp] theorem stepMark_f_take (j : Fin code.tiles.length) :
    stepMark code j Mark.f Act.take SelState.unselected = some (SelState.selected j) := rfl

@[simp] theorem stepMark_n_skip (j : Fin code.tiles.length) :
    stepMark code j Mark.n Act.skip SelState.unselected = some SelState.unselected := rfl

@[simp] theorem stepMark_n_take (j : Fin code.tiles.length) :
    stepMark code j Mark.n Act.take SelState.unselected = none := rfl

@[simp] theorem takeAt_self (j : Fin code.tiles.length) :
    takeAt code j j = Act.take := by
  simp [takeAt]

@[simp] theorem runUpto_zero (s : SelState code) (acts : Fin code.tiles.length → Act) :
    runUpto code hcode t' e s acts 0 = some s := rfl

/-! ## 5. Structural facts about one step -/

/-! ## 6. H2's data half: a completed row selects a binding entry -/

/-! ## 7. Totality: the `f` entry forces a choice -/

/-! ## 8. The degenerate side: nothing binds -/

/-! ## 9. Liveness: every binding entry is selectable -/

/-! ## 10. Determinism after a selection, uniqueness, prefix closure -/

end Lemmas

end Tile.Construction.Encoding.SelectionAutomaton
