/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Paper.SideEncoder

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
automaton over `Tile.Section4.Paper.SideEncoder.sideString`, with no assembly,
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

namespace Tile
namespace Section4
namespace Paper
namespace SelectionAutomaton

open ATAM Geometry Simulation SideEncoder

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

private theorem bind_eq_some_of {α β : Type*} {x : Option α} {f : α → Option β}
    {y : β} (h : x.bind f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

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

theorem takeAt_of_ne {i j : Fin code.tiles.length} (h : i ≠ j) :
    takeAt code j i = Act.skip := by
  simp [takeAt, h]

@[simp] theorem runUpto_zero (s : SelState code) (acts : Fin code.tiles.length → Act) :
    runUpto code hcode t' e s acts 0 = some s := rfl

theorem runUpto_succ (s : SelState code) (acts : Fin code.tiles.length → Act) (k : ℕ)
    (h : k < code.tiles.length) :
    runUpto code hcode t' e s acts (k + 1) =
      (runUpto code hcode t' e s acts k).bind
        (stepOn code hcode t' e ⟨k, h⟩ (acts ⟨k, h⟩)) := by
  rw [runUpto, dif_pos h]

theorem runUpto_succ_of_ge (s : SelState code) (acts : Fin code.tiles.length → Act) (k : ℕ)
    (h : ¬ k < code.tiles.length) :
    runUpto code hcode t' e s acts (k + 1) = none := by
  rw [runUpto, dif_neg h]

/-- The step function computes the step relation. -/
theorem stepOn_iff (j : Fin code.tiles.length) (a : Act) (s s' : SelState code) :
    stepOn code hcode t' e j a s = some s' ↔ Step code hcode t' e s j a s' := by
  constructor
  · intro h
    cases s with
    | selected k =>
        cases a with
        | skip =>
            rw [stepOn_def, stepMark_selected_skip] at h
            rw [← Option.some.inj h]
            exact Step.held k j
        | take =>
            rw [stepOn_def, stepMark_selected_take] at h
            simp at h
    | unselected =>
        cases hm : markAt code hcode t' e j with
        | y =>
            cases a with
            | skip =>
                rw [stepOn_def, hm, stepMark_y_skip] at h
                rw [← Option.some.inj h]
                exact Step.skipY hm
            | take =>
                rw [stepOn_def, hm, stepMark_y_take] at h
                rw [← Option.some.inj h]
                exact Step.takeY hm
        | f =>
            cases a with
            | skip =>
                rw [stepOn_def, hm, stepMark_f_skip] at h
                simp at h
            | take =>
                rw [stepOn_def, hm, stepMark_f_take] at h
                rw [← Option.some.inj h]
                exact Step.takeF hm
        | n =>
            cases a with
            | skip =>
                rw [stepOn_def, hm, stepMark_n_skip] at h
                rw [← Option.some.inj h]
                exact Step.skipN hm
            | take =>
                rw [stepOn_def, hm, stepMark_n_take] at h
                simp at h
  · intro h
    cases h with
    | skipY hy => rw [stepOn_def, hy, stepMark_y_skip]
    | takeY hy => rw [stepOn_def, hy, stepMark_y_take]
    | takeF hf => rw [stepOn_def, hf, stepMark_f_take]
    | skipN hn => rw [stepOn_def, hn, stepMark_n_skip]
    | held k j => rw [stepOn_def, stepMark_selected_skip]

/-! ## 5. Structural facts about one step -/

/-- A selection is never revised: from `selected k` only `skip` is legal, and
it leaves the selection alone. -/
theorem stepOn_selected_eq {j k : Fin code.tiles.length} {a : Act} {s' : SelState code}
    (h : stepOn code hcode t' e j a (SelState.selected k) = some s') :
    s' = SelState.selected k ∧ a = Act.skip := by
  cases a with
  | skip =>
      rw [stepOn_def, stepMark_selected_skip] at h
      exact ⟨(Option.some.inj h).symm, rfl⟩
  | take =>
      rw [stepOn_def, stepMark_selected_take] at h
      simp at h

/-- A step that selects, selects the entry it is reading, and that entry is
marked `y` or `f`. -/
theorem stepOn_unselected_selected {j m : Fin code.tiles.length} {a : Act}
    (h : stepOn code hcode t' e j a SelState.unselected = some (SelState.selected m)) :
    m = j ∧ markAt code hcode t' e j ≠ Mark.n := by
  cases hm : markAt code hcode t' e j with
  | y =>
      cases a with
      | skip =>
          rw [stepOn_def, hm, stepMark_y_skip] at h
          simp at h
      | take =>
          rw [stepOn_def, hm, stepMark_y_take] at h
          exact ⟨(SelState.selected.inj (Option.some.inj h)).symm, by simp⟩
  | f =>
      cases a with
      | skip =>
          rw [stepOn_def, hm, stepMark_f_skip] at h
          simp at h
      | take =>
          rw [stepOn_def, hm, stepMark_f_take] at h
          exact ⟨(SelState.selected.inj (Option.some.inj h)).symm, by simp⟩
  | n =>
      cases a with
      | skip =>
          rw [stepOn_def, hm, stepMark_n_skip] at h
          simp at h
      | take =>
          rw [stepOn_def, hm, stepMark_n_take] at h
          simp at h

/-- **The forcing clause.**  A step that leaves the row unselected must be a
`skip` over an entry that is not the `f`. -/
theorem stepOn_unselected_unselected {j : Fin code.tiles.length} {a : Act}
    (h : stepOn code hcode t' e j a SelState.unselected = some SelState.unselected) :
    a = Act.skip ∧ markAt code hcode t' e j ≠ Mark.f := by
  cases hm : markAt code hcode t' e j with
  | y =>
      refine ⟨?_, by simp⟩
      cases a with
      | skip => rfl
      | take =>
          rw [stepOn_def, hm, stepMark_y_take] at h
          simp at h
  | f =>
      exfalso
      cases a with
      | skip =>
          rw [stepOn_def, hm, stepMark_f_skip] at h
          simp at h
      | take =>
          rw [stepOn_def, hm, stepMark_f_take] at h
          simp at h
  | n =>
      refine ⟨?_, by simp⟩
      cases a with
      | skip => rfl
      | take =>
          rw [stepOn_def, hm, stepMark_n_take] at h
          simp at h

/-! ## 6. H2's data half: a completed row selects a binding entry -/

theorem runUpto_selected_mark_ne_n (acts : Fin code.tiles.length → Act) :
    ∀ (k : ℕ) (j : Fin code.tiles.length),
      runUpto code hcode t' e SelState.unselected acts k = some (SelState.selected j) →
        markAt code hcode t' e j ≠ Mark.n := by
  intro k
  induction k with
  | zero =>
      intro j h
      rw [runUpto_zero] at h
      simp at h
  | succ k ih =>
      intro j h
      by_cases hk : k < code.tiles.length
      · rw [runUpto_succ code hcode t' e SelState.unselected acts k hk] at h
        obtain ⟨s0, hs0, hstep⟩ := bind_eq_some_of h
        cases s0 with
        | unselected =>
            obtain ⟨hj, hmk⟩ := stepOn_unselected_selected code hcode t' e hstep
            rw [hj]
            exact hmk
        | selected m =>
            have hEq := (stepOn_selected_eq code hcode t' e hstep).1
            rw [SelState.selected.inj hEq]
            exact ih m hs0
      · rw [runUpto_succ_of_ge code hcode t' e SelState.unselected acts k hk] at h
        simp at h

/-- **H2, data half (marks).**  A completed tile-selection row selects an entry
that the Figure-13 string does not mark `n`. -/
theorem complete_selects_binding {acts : Fin code.tiles.length → Act}
    {j : Fin code.tiles.length}
    (h : run code hcode t' e SelState.unselected acts = some (SelState.selected j)) :
    markAt code hcode t' e j ≠ Mark.n :=
  runUpto_selected_mark_ne_n code hcode t' e acts code.tiles.length j h

/-- The selected entry binds, read off the printed string via
`SideEncoder.mark_ne_n_iff`. -/
theorem complete_selects_binds {acts : Fin code.tiles.length → Act}
    {j : Fin code.tiles.length}
    (h : run code hcode t' e SelState.unselected acts = some (SelState.selected j)) :
    Binds code hcode t' e (tileAt code j) := by
  have hj : (j : ℕ) < (sideString code hcode t' e).length := by
    rw [sideString_length]
    exact j.isLt
  rw [← mark_ne_n_iff code hcode t' e j hj, sideString_getElem_fst code hcode t' e j hj]
  exact complete_selects_binding code hcode t' e h

/-- **H2, data half.**  A completed tile-selection row selects a member of the
anchor's binding set across that side. -/
theorem complete_selects_binding_mem {acts : Fin code.tiles.length → Act}
    {j : Fin code.tiles.length}
    (h : run code hcode t' e SelState.unselected acts = some (SelState.selected j)) :
    tileAt code j ∈ bindingSet code hcode t' e :=
  (mem_bindingSet code hcode t' e _).mpr
    ⟨tileAt_mem_tileFinset code j, complete_selects_binds code hcode t' e h⟩

/-- **H2, data half, in list form.**  The selected tile is one of the tiles the
Figure-13 side string actually names. -/
theorem complete_selects_listOf {acts : Fin code.tiles.length → Act}
    {j : Fin code.tiles.length}
    (h : run code hcode t' e SelState.unselected acts = some (SelState.selected j)) :
    tileAt code j ∈ listOf code hcode t' e := by
  rw [listOf_eq_bindingSet]
  exact complete_selects_binding_mem code hcode t' e h

/-! ## 7. Totality: the `f` entry forces a choice -/

theorem runUpto_selected_of_f (acts : Fin code.tiles.length → Act) :
    ∀ (k : ℕ) (s : SelState code),
      runUpto code hcode t' e SelState.unselected acts k = some s →
      ∀ jf : Fin code.tiles.length, (jf : ℕ) < k →
        markAt code hcode t' e jf = Mark.f → ∃ m, s = SelState.selected m := by
  intro k
  induction k with
  | zero => intro s _ jf hlt _; exact absurd hlt (Nat.not_lt_zero _)
  | succ k ih =>
      intro s h jf hlt hf
      by_cases hk : k < code.tiles.length
      · rw [runUpto_succ code hcode t' e SelState.unselected acts k hk] at h
        obtain ⟨s0, hs0, hstep⟩ := bind_eq_some_of h
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hjk | hjk
        · obtain ⟨m, rfl⟩ := ih s0 hs0 jf hjk hf
          exact ⟨m, (stepOn_selected_eq code hcode t' e hstep).1⟩
        · have hkj : (⟨k, hk⟩ : Fin code.tiles.length) = jf := Fin.eq_of_val_eq hjk.symm
          cases s0 with
          | selected m => exact ⟨m, (stepOn_selected_eq code hcode t' e hstep).1⟩
          | unselected =>
              refine ⟨jf, ?_⟩
              cases hact : acts ⟨k, hk⟩ with
              | skip =>
                  rw [hact, stepOn_def, hkj, hf, stepMark_f_skip] at hstep
                  simp at hstep
              | take =>
                  rw [hact, stepOn_def, hkj, hf, stepMark_f_take] at hstep
                  exact (Option.some.inj hstep).symm
      · rw [runUpto_succ_of_ge code hcode t' e SelState.unselected acts k hk] at h
        simp at h

/-- **Totality.**  If anything binds on this side then the Figure-13 string
carries an `f`, and no legal complete run of the tile-selection row can end
without a selection. -/
theorem complete_total (hne : (bindingSet code hcode t' e).Nonempty)
    (acts : Fin code.tiles.length → Act) {s : SelState code}
    (h : run code hcode t' e SelState.unselected acts = some s) :
    ∃ j, s = SelState.selected j := by
  obtain ⟨jf, hjf⟩ := (exists_f_iff code hcode t' e).mpr hne
  exact runUpto_selected_of_f code hcode t' e acts code.tiles.length s h jf jf.isLt hjf

/-! ## 8. The degenerate side: nothing binds -/

theorem markAt_eq_n_of_empty (hemp : bindingSet code hcode t' e = ∅)
    (j : Fin code.tiles.length) : markAt code hcode t' e j = Mark.n := by
  rw [markAt_eq_n_iff]
  intro hb
  have hmem : tileAt code j ∈ bindingSet code hcode t' e :=
    (mem_bindingSet code hcode t' e _).mpr ⟨tileAt_mem_tileFinset code j, hb⟩
  rw [hemp] at hmem
  exact absurd hmem (by simp)

theorem empty_runUpto_forward (hemp : bindingSet code hcode t' e = ∅)
    (acts : Fin code.tiles.length → Act) :
    ∀ (k : ℕ) (s : SelState code),
      runUpto code hcode t' e SelState.unselected acts k = some s →
        s = SelState.unselected ∧
          ∀ i : Fin code.tiles.length, (i : ℕ) < k → acts i = Act.skip := by
  intro k
  induction k with
  | zero =>
      intro s h
      rw [runUpto_zero] at h
      exact ⟨(Option.some.inj h).symm, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
      intro s h
      by_cases hk : k < code.tiles.length
      · rw [runUpto_succ code hcode t' e SelState.unselected acts k hk] at h
        obtain ⟨s0, hs0, hstep⟩ := bind_eq_some_of h
        obtain ⟨rfl, hskip⟩ := ih s0 hs0
        have hmk : markAt code hcode t' e ⟨k, hk⟩ = Mark.n :=
          markAt_eq_n_of_empty code hcode t' e hemp ⟨k, hk⟩
        cases hact : acts ⟨k, hk⟩ with
        | skip =>
            rw [hact, stepOn_def, hmk, stepMark_n_skip] at hstep
            refine ⟨(Option.some.inj hstep).symm, ?_⟩
            intro i hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | hik
            · exact hskip i hik
            · have hif : i = (⟨k, hk⟩ : Fin code.tiles.length) := Fin.eq_of_val_eq hik
              rw [hif]
              exact hact
        | take =>
            rw [hact, stepOn_def, hmk, stepMark_n_take] at hstep
            simp at hstep
      · rw [runUpto_succ_of_ge code hcode t' e SelState.unselected acts k hk] at h
        simp at h

theorem empty_runUpto_backward (hemp : bindingSet code hcode t' e = ∅)
    (acts : Fin code.tiles.length → Act) (hskip : ∀ j, acts j = Act.skip) :
    ∀ (k : ℕ), k ≤ code.tiles.length →
      runUpto code hcode t' e SelState.unselected acts k = some SelState.unselected := by
  intro k
  induction k with
  | zero => intro _; rw [runUpto_zero]
  | succ k ih =>
      intro hle
      have hk : k < code.tiles.length := Nat.lt_of_succ_le hle
      rw [runUpto_succ code hcode t' e SelState.unselected acts k hk,
        ih (Nat.le_of_succ_le hle), some_bind_eq, hskip ⟨k, hk⟩, stepOn_def,
        markAt_eq_n_of_empty code hcode t' e hemp ⟨k, hk⟩, stepMark_n_skip]

/-- **The empty side, exactly.**  When nothing binds across `e`, every entry is
marked `n`, so the legal complete runs of the tile-selection row are precisely
the all-`skip` run, and it ends with no selection.  (In particular no legal run
ends `selected`; and the naive reading "*every* schedule completes unselected"
is false, since a `take` anywhere is illegal.) -/
theorem empty_run_iff (hemp : bindingSet code hcode t' e = ∅)
    (acts : Fin code.tiles.length → Act) (s : SelState code) :
    run code hcode t' e SelState.unselected acts = some s ↔
      ((∀ j, acts j = Act.skip) ∧ s = SelState.unselected) := by
  constructor
  · intro h
    obtain ⟨hs, hall⟩ :=
      empty_runUpto_forward code hcode t' e hemp acts code.tiles.length s h
    exact ⟨fun j => hall j j.isLt, hs⟩
  · rintro ⟨hall, rfl⟩
    exact empty_runUpto_backward code hcode t' e hemp acts hall code.tiles.length
      (le_refl _)

/-- No legal complete run selects anything when nothing binds. -/
theorem empty_never_selects (hemp : bindingSet code hcode t' e = ∅)
    (acts : Fin code.tiles.length → Act) {s : SelState code}
    (h : run code hcode t' e SelState.unselected acts = some s) :
    s = SelState.unselected :=
  ((empty_run_iff code hcode t' e hemp acts s).mp h).2

/-- The naive reading of the empty side — *every* schedule completes
unselected — is false: as soon as a schedule takes somewhere, it has no legal
complete run at all, because a `take` over an `n` entry is illegal. -/
theorem empty_take_no_run (hemp : bindingSet code hcode t' e = ∅)
    (acts : Fin code.tiles.length → Act) (j : Fin code.tiles.length)
    (hj : acts j = Act.take) (s : SelState code) :
    run code hcode t' e SelState.unselected acts ≠ some s := by
  intro h
  have hs := ((empty_run_iff code hcode t' e hemp acts s).mp h).1 j
  rw [hj] at hs
  simp at hs

/-- And the all-`skip` run really is legal. -/
theorem empty_run_skip (hemp : bindingSet code hcode t' e = ∅) :
    run code hcode t' e SelState.unselected (fun _ => Act.skip) =
      some SelState.unselected :=
  (empty_run_iff code hcode t' e hemp _ _).mpr ⟨fun _ => rfl, rfl⟩

/-! ## 9. Liveness: every binding entry is selectable -/

/-- Before the `f` entry there is no `f`: any entry strictly below a binding
index is not the last binder. -/
theorem markAt_ne_f_of_lt {j : Fin code.tiles.length}
    (hj : markAt code hcode t' e j ≠ Mark.n) (i : Fin code.tiles.length)
    (hi : (i : ℕ) < (j : ℕ)) : markAt code hcode t' e i ≠ Mark.f := by
  intro hf
  have hbind : Binds code hcode t' e (tileAt code j) := by
    by_contra hb
    exact hj ((markAt_eq_n_iff code hcode t' e j).mpr hb)
  have hle : j ≤ i := f_is_last code hcode t' e i hf j hbind
  exact absurd hle (not_le.mpr (show i < j from hi))

theorem takeAt_runUpto {j : Fin code.tiles.length}
    (hj : markAt code hcode t' e j ≠ Mark.n) :
    ∀ k : ℕ, k ≤ code.tiles.length →
      runUpto code hcode t' e SelState.unselected (takeAt code j) k =
        some (if (j : ℕ) < k then SelState.selected j else SelState.unselected) := by
  intro k
  induction k with
  | zero =>
      intro _
      rw [runUpto_zero, if_neg (Nat.not_lt_zero _)]
  | succ k ih =>
      intro hle
      have hk : k < code.tiles.length := Nat.lt_of_succ_le hle
      rw [runUpto_succ code hcode t' e SelState.unselected (takeAt code j) k hk,
        ih (Nat.le_of_succ_le hle), some_bind_eq]
      rcases lt_trichotomy (j : ℕ) k with hlt | heq | hgt
      · have hne : (⟨k, hk⟩ : Fin code.tiles.length) ≠ j := by
          intro hEq
          have hv : k = (j : ℕ) := congrArg Fin.val hEq
          omega
        have h2 : (j : ℕ) < k + 1 := Nat.lt_succ_of_lt hlt
        rw [if_pos hlt, if_pos h2, takeAt_of_ne code hne, stepOn_def,
          stepMark_selected_skip]
      · have hkj : (⟨k, hk⟩ : Fin code.tiles.length) = j := Fin.eq_of_val_eq heq.symm
        have h1 : ¬ ((j : ℕ) < k) := by omega
        have h2 : (j : ℕ) < k + 1 := by omega
        rw [if_neg h1, if_pos h2, hkj, takeAt_self, stepOn_def]
        cases hm : markAt code hcode t' e j with
        | y => rw [stepMark_y_take]
        | f => rw [stepMark_f_take]
        | n => exact absurd hm hj
      · have hne : (⟨k, hk⟩ : Fin code.tiles.length) ≠ j := by
          intro hEq
          have hv : k = (j : ℕ) := congrArg Fin.val hEq
          omega
        have h1 : ¬ ((j : ℕ) < k) := by omega
        have h2 : ¬ ((j : ℕ) < k + 1) := by omega
        have h3 : ((⟨k, hk⟩ : Fin code.tiles.length) : ℕ) < (j : ℕ) := by
          simpa using hgt
        rw [if_neg h1, if_neg h2, takeAt_of_ne code hne, stepOn_def]
        cases hm : markAt code hcode t' e ⟨k, hk⟩ with
        | y => rw [stepMark_y_skip]
        | f => exact absurd hm (markAt_ne_f_of_lt code hcode t' e hj ⟨k, hk⟩ h3)
        | n => rw [stepMark_n_skip]

/-- **Liveness.**  Every entry the Figure-13 string marks `y` or `f` — that is,
every member of the binding set — is selected by some legal complete run of the
tile-selection row: take at that entry, skip everywhere else. -/
theorem select_any {j : Fin code.tiles.length}
    (hj : markAt code hcode t' e j ≠ Mark.n) :
    ∃ acts : Fin code.tiles.length → Act,
      run code hcode t' e SelState.unselected acts = some (SelState.selected j) := by
  refine ⟨takeAt code j, ?_⟩
  rw [run, takeAt_runUpto code hcode t' e hj code.tiles.length (le_refl _),
    if_pos j.isLt]

/-- The same liveness fact indexed by the binding set itself. -/
theorem select_any_of_mem_bindingSet {j : Fin code.tiles.length}
    (hj : tileAt code j ∈ bindingSet code hcode t' e) :
    ∃ acts : Fin code.tiles.length → Act,
      run code hcode t' e SelState.unselected acts = some (SelState.selected j) :=
  select_any code hcode t' e (fun h =>
    (markAt_eq_n_iff code hcode t' e j).mp h ((mem_bindingSet code hcode t' e _).mp hj).2)

/-! ## 10. Determinism after a selection, uniqueness, prefix closure -/

/-- Once a tile is selected, no legal continuation changes the selection. -/
theorem deterministic_after_selection (acts : Fin code.tiles.length → Act)
    (m : Fin code.tiles.length) :
    ∀ (k : ℕ) (s : SelState code),
      runUpto code hcode t' e (SelState.selected m) acts k = some s →
        s = SelState.selected m := by
  intro k
  induction k with
  | zero =>
      intro s h
      rw [runUpto_zero] at h
      exact (Option.some.inj h).symm
  | succ k ih =>
      intro s h
      by_cases hk : k < code.tiles.length
      · rw [runUpto_succ code hcode t' e (SelState.selected m) acts k hk] at h
        obtain ⟨s0, hs0, hstep⟩ := bind_eq_some_of h
        rw [ih s0 hs0] at hstep
        exact (stepOn_selected_eq code hcode t' e hstep).1
      · rw [runUpto_succ_of_ge code hcode t' e (SelState.selected m) acts k hk] at h
        simp at h

/-- A schedule determines its selection. -/
theorem unique_selection (acts : Fin code.tiles.length → Act)
    {j j' : Fin code.tiles.length}
    (h : run code hcode t' e SelState.unselected acts = some (SelState.selected j))
    (h' : run code hcode t' e SelState.unselected acts = some (SelState.selected j')) :
    j = j' :=
  SelState.selected.inj (Option.some.inj (h.symm.trans h'))

/-- A legal run restricts to legal runs of all its prefixes. -/
theorem prefix_closed (s : SelState code) (acts : Fin code.tiles.length → Act) :
    ∀ (k : ℕ) (s' : SelState code),
      runUpto code hcode t' e s acts k = some s' →
      ∀ m : ℕ, m ≤ k → ∃ s'', runUpto code hcode t' e s acts m = some s'' := by
  intro k
  induction k with
  | zero =>
      intro s' _ m hm
      rw [Nat.le_zero.mp hm]
      exact ⟨s, rfl⟩
  | succ k ih =>
      intro s' h m hm
      rcases Nat.eq_or_lt_of_le hm with hmk | hmk
      · exact ⟨s', by rw [hmk]; exact h⟩
      · have hk : k < code.tiles.length := by
          by_contra hk
          rw [runUpto_succ_of_ge code hcode t' e s acts k hk] at h
          simp at h
        rw [runUpto_succ code hcode t' e s acts k hk] at h
        obtain ⟨s0, hs0, _⟩ := bind_eq_some_of h
        exact ih s0 hs0 m (Nat.le_of_lt_succ hmk)

end Lemmas

#print axioms complete_selects_binding
#print axioms complete_selects_binding_mem
#print axioms complete_selects_listOf
#print axioms complete_total
#print axioms select_any
#print axioms empty_run_iff
#print axioms empty_run_skip
#print axioms empty_take_no_run
#print axioms stepOn_iff
#print axioms deterministic_after_selection
#print axioms prefix_closed

end SelectionAutomaton
end Paper
end Section4
end Tile
