/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.CarriedWord
public import Tile.Section4.Paper.TileSetEncoder

@[expose] public section


/-!
# The carried word's records are the Figure-13 listing; SELECT is the selection row

`CarriedWord` treats the flag lists of the carried word as arbitrary lists of
Figure-13 marks.  This file instantiates them with the paper's encoding and
connects the word-level passes to the existing paper-level semantics, instead
of redefining it:

* `codeTab` — record `r ≥ 1` of the carried word is tile `r - 1`, and its
  segment `s` (N, E, S, W) lists the marks of `TileSetEncoder.sideOf`, i.e.
  `SideEncoder.sideString` of that tile across `segDir s`;
* `takeable_iff_mem_bindingSet` — a flag of a segment is takeable exactly when
  its tile is in the `SideEncoder` binding set of that side, so the takeable
  flags of the LIVE segment are the candidate list `SideEncoder.listOf`;
* `selRun_eq_run` — the word-level selection run is
  `SelectionAutomaton.run` (schedules indexed by ordinal vs. by
  `Fin |T|`), so `select_pass_code` reads: **SELECT on the carried word is the
  paper's tile-selection row**;
* `select_sound`, `select_live` — P9's soundness and liveness transported to
  the word: a SELECT that exposes `ALIGN` has put T on a member of the binding
  set, and every member of the binding set is selectable;
* `out_halt_iff_bindingSet_empty` — OUT's `HALT` is exactly an empty binding
  set on the new LIVE side (all-`n` suppression).

**Orientation (resolved 2026-09-29).**  Segment `s` is `b2.py`'s `rho` side `s`: it
lists the tiles placed one `s`-step from the record's tile, so its candidates bind to
the record tile across `segDir s = (side4 (s + 2)).dir` (`SideEncoder.Binds`: the placed
tile's face against the anchor's opposite face).  With the installed OUT tables
(`T.side = -w`, `design-round5/u4/global_frame_contract.py`) OUT writes `LIVE` on the
exit side `ρ_d(k)` (ROUND3.md §2.1 and OUT_k), and the child, sitting on that side of
its parent, reads it (`R5WordCodec.outSide_neg_exit`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.CarriedWordSelection

open Tile.Geometry Tile.Simulation
open Tile.Section4.Paper
open Tile.Section4.Paper.SideEncoder (Mark TargetTile tileAt bindingSet markAt Binds)
open Tile.Section4.Paper.SelectionAutomaton (Act SelState run runUpto stepMark stepOn)
open Tile.Section4.Paper.TileSetEncoder (Side4)
open Tile.Section4.Round3.CarriedWord

/-- Segment index to Figure-13 compass side: N, E, S, W. -/
def side4 (s : Fin 4) : Side4 :=
  match s with
  | ⟨0, _⟩ => Side4.N
  | ⟨1, _⟩ => Side4.E
  | ⟨2, _⟩ => Side4.S
  | _ => Side4.W

/-- **The direction a segment's tiles bind across.**  Segment `s` of a record lists the
tiles placed one `s`-step from the record's tile (`b2.py` `rho`: flag `j` is `y` iff face
`s` of the record's tile meets face `opp s` of tile `j`), which is ROUND3's `ρ_d(k)`: OUT
writes `LIVE` on the absolute exit side.  Such a child reaches its parent one
`(side4 (s + 2)).dir`-step away, the `SideEncoder.Binds` orientation. -/
def segDir (s : Fin 4) : Direction 2 := (side4 (s + 2)).dir

/-- `s + 2` is the opposite compass side. -/
@[simp] theorem side4_add_two (s : Fin 4) : side4 (s + 2) = (side4 s).opp := by
  fin_cases s <;> rfl

/-- A segment's tiles bind across the opposite of the segment's own direction. -/
theorem segDir_eq (s : Fin 4) : segDir s = (side4 s).dir.opposite := by
  rw [segDir, side4_add_two, TileSetEncoder.Side4.dir_opp]

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- The flag table of the carried word built from a target code: record `r`
(`1 ≤ r ≤ |T|`) is tile `r - 1`; its segment `s` is the mark column of the
Figure-13 side string `TileSetEncoder.sideOf (r - 1) (side4 (s + 2))`, the tiles placed
one `s`-step from tile `r - 1` (`segDir`). -/
def codeTab (r : ℕ) (s : Fin 4) : List Mark :=
  if h : 1 ≤ r ∧ r - 1 < code.tiles.length then
    (TileSetEncoder.sideOf code hcode ⟨r - 1, h.2⟩ (side4 (s + 2))).map Prod.fst
  else []

/-- The carried word's content for a target code (the counters, digits and
probe bits are free). -/
def codeContent (dig : Bool × Bool) (cb : List (List (Bool × Bool))) (probe : List Bool) :
    Content :=
  ⟨code.tiles.length, dig, cb, codeTab code hcode, probe⟩

/-- The tile whose record is `r`. -/
def recTile (r : ℕ) (h : 1 ≤ r ∧ r ≤ code.tiles.length) : TargetTile code :=
  tileAt code ⟨r - 1, by omega⟩

/-- A segment of a real record is the `SideEncoder` mark column of that tile's
side. -/
theorem codeTab_eq (r : ℕ) (h : 1 ≤ r ∧ r ≤ code.tiles.length) (s : Fin 4) :
    codeTab code hcode r s =
      List.ofFn (markAt code hcode (recTile code r h) (segDir s)) := by
  unfold codeTab
  rw [dif_pos ⟨h.1, by omega⟩, TileSetEncoder.sideOf_eq_sideString]
  simp [SideEncoder.sideString, List.map_ofFn, Function.comp_def, recTile, segDir]

/-- The code's carried word is well formed: every segment lists all `|T|`
tiles. -/
theorem codeContent_wf (dig : Bool × Bool) (cb : List (List (Bool × Bool))) (probe : List Bool) :
    (codeContent code hcode dig cb probe).WF := by
  intro r s h1 h2
  simp only [codeContent] at h2 ⊢
  rw [codeTab_eq code hcode r ⟨h1, h2⟩ s, List.length_ofFn]

/-- **The takeable flags are the SideEncoder candidates.**  In segment `s` of
record `r`, the flag at ordinal `j` is takeable (`≠ n`) exactly when tile `j`
is in the binding set of the record's tile across that side. -/
theorem takeable_iff_mem_bindingSet (r : ℕ) (h : 1 ≤ r ∧ r ≤ code.tiles.length) (s : Fin 4)
    (j : Fin code.tiles.length) :
    (codeTab code hcode r s)[(j : ℕ)]'(by
        rw [codeTab_eq code hcode r h, List.length_ofFn]; exact j.isLt) ≠ Mark.n ↔
      tileAt code j ∈ bindingSet code hcode (recTile code r h) (segDir s) := by
  simp only [codeTab_eq code hcode r h, List.getElem_ofFn, ne_eq,
    SideEncoder.markAt_eq_n_iff, not_not, SideEncoder.mem_bindingSet,
    SideEncoder.tileAt_mem_tileFinset, true_and]

/-! ## SELECT is `SelectionAutomaton.run` -/

/-- A `Fin |T|`-indexed schedule read by ordinal. -/
def extActs (acts : Fin code.tiles.length → Act) : ℕ → Act :=
  fun i => if h : i < code.tiles.length then acts ⟨i, h⟩ else Act.skip

/-- The selection state as the ordinal it has taken. -/
def toOpt : SelState code → Option ℕ
  | SelState.unselected => none
  | SelState.selected j => some j.val

theorem selRun_step (j : Fin code.tiles.length) (m : Mark) (a : Act) (s : SelState code)
    (rest : List Mark) (f : ℕ → Act) :
    ((selMark (toOpt code s) j.val m a).bind fun r => selRun f (j.val + 1) r.1 rest) =
      (stepMark code j m a s).bind fun s' => selRun f (j.val + 1) (toOpt code s') rest := by
  cases s <;> cases m <;> cases a <;> rfl

theorem selRun_prefix (t' : TargetTile code) (e : Direction 2)
    (acts : Fin code.tiles.length → Act) :
    ∀ k, k ≤ code.tiles.length →
      selRun (extActs code acts) 0 none (List.ofFn (markAt code hcode t' e)) =
        (runUpto code hcode t' e SelState.unselected acts k).bind fun s =>
          selRun (extActs code acts) k (toOpt code s) ((List.ofFn (markAt code hcode t' e)).drop k)
  | 0, _ => by simp [toOpt]
  | k + 1, hk => by
      have hk' : k < code.tiles.length := by omega
      rw [selRun_prefix t' e acts k (by omega),
        SelectionAutomaton.runUpto_succ code hcode t' e _ acts k hk', Option.bind_assoc]
      congr 1
      funext s
      have hlen : k < (List.ofFn (markAt code hcode t' e)).length := by simpa using hk'
      rw [List.drop_eq_getElem_cons hlen, List.getElem_ofFn]
      simp only [selRun, SelectionAutomaton.stepOn_def]
      have hx : extActs code acts k = acts ⟨k, hk'⟩ := by simp [extActs, hk']
      rw [hx]
      exact selRun_step code ⟨k, hk'⟩ _ _ s _ _

/-- **The word-level selection run is the paper's selection automaton**: on a
segment printed by the Figure-13 encoder, `selRun` under a schedule succeeds
exactly when `SelectionAutomaton.run` does, with the same selection. -/
theorem selRun_eq_run (t' : TargetTile code) (e : Direction 2)
    (acts : Fin code.tiles.length → Act) :
    selRun (extActs code acts) 0 none (List.ofFn (markAt code hcode t' e)) =
      (run code hcode t' e SelState.unselected acts).map (toOpt code) := by
  rw [selRun_prefix code hcode t' e acts code.tiles.length le_rfl]
  have : (List.ofFn (markAt code hcode t' e)).drop code.tiles.length = [] := by simp
  rw [this, run]
  cases runUpto code hcode t' e SelState.unselected acts code.tiles.length <;> rfl

/-- **SELECT on the carried word is the tile-selection row.**  For the working
row with `LIVE` on segment `s` of record `p`, the SELECT pass under a schedule
`acts` is the paper's selection run over the Figure-13 string of record `p`'s
tile across `segDir s`, pushed through the layout. -/
theorem select_pass_code (dig : Bool × Bool) (cb : List (List (Bool × Bool))) (probe : List Bool)
    (p : ℕ) (hp : 1 ≤ p ∧ p ≤ code.tiles.length) (s : Fin 4)
    (acts : Fin code.tiles.length → Act) :
    selectPass (extActs code acts) (render (codeContent code hcode dig cb probe) (selInMarks (p, s))) =
      ((run code hcode (recTile code p hp) (segDir s) SelState.unselected acts).map
          (toOpt code)).map fun x =>
        (render (codeContent code hcode dig cb probe) (selOutMarks (p, s) x),
          if x.isSome then Key.ALIGN else Key.HALT) := by
  rw [select_pass _ _ p hp.1 hp.2 s]
  simp only [codeContent]
  rw [codeTab_eq code hcode p hp s, selRun_eq_run]

/-- **Soundness of SELECT** (P9, first conjunct, on the word): a SELECT that
exposes `ALIGN` has put T on some ordinal `j` whose tile is in the binding set
of the parent tile across the LIVE side, and has written the post-SELECT word
`stage … j … 0`. -/
theorem select_sound (dig : Bool × Bool) (cb : List (List (Bool × Bool))) (probe : List Bool)
    (p : ℕ) (hp : 1 ≤ p ∧ p ≤ code.tiles.length) (s : Fin 4)
    (acts : Fin code.tiles.length → Act) (w : List Sym)
    (h : selectPass (extActs code acts)
      (render (codeContent code hcode dig cb probe) (selInMarks (p, s))) = some (w, Key.ALIGN)) :
    ∃ j : Fin code.tiles.length,
      tileAt code j ∈ bindingSet code hcode (recTile code p hp) (segDir s) ∧
      w = render (codeContent code hcode dig cb probe) (stage (p, s) j code.tiles.length 0) := by
  rw [select_pass_code code hcode dig cb probe p hp s acts] at h
  cases hr : run code hcode (recTile code p hp) (segDir s) SelState.unselected acts with
  | none => simp [hr] at h
  | some st =>
      cases st with
      | unselected => simp [hr, toOpt] at h
      | selected j =>
          simp only [hr, Option.map_some, toOpt, Option.some.injEq, Prod.mk.injEq] at h
          refine ⟨j, SelectionAutomaton.complete_selects_binding_mem code hcode _ _ hr, ?_⟩
          rw [← h.1, selOutMarks_some]

/-- **Liveness of SELECT** (P9, second conjunct, on the word): every tile of the
binding set is selectable — some schedule makes SELECT put T on it and expose
`ALIGN`. -/
theorem select_live (dig : Bool × Bool) (cb : List (List (Bool × Bool))) (probe : List Bool)
    (p : ℕ) (hp : 1 ≤ p ∧ p ≤ code.tiles.length) (s : Fin 4) (j : Fin code.tiles.length)
    (hj : tileAt code j ∈ bindingSet code hcode (recTile code p hp) (segDir s)) :
    ∃ acts : Fin code.tiles.length → Act,
      selectPass (extActs code acts)
          (render (codeContent code hcode dig cb probe) (selInMarks (p, s))) =
        some (render (codeContent code hcode dig cb probe) (stage (p, s) j code.tiles.length 0),
          Key.ALIGN) := by
  obtain ⟨acts, hacts⟩ := SelectionAutomaton.select_any_of_mem_bindingSet code hcode _ _ hj
  refine ⟨acts, ?_⟩
  rw [select_pass_code code hcode dig cb probe p hp s acts, hacts]
  simp [toOpt, selOutMarks_some (p, s) j.val code.tiles.length]

/-- **All-`n` suppression, in the paper's terms.**  After OUT writes `LIVE` on
segment `outSide d k` of record `a`, the key is `HALT` exactly when no target
tile binds to tile `a - 1` across that side. -/
theorem out_halt_iff_bindingSet_empty (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) (d : Fin 4) (mk : Marks) (a : ℕ) (ha : 1 ≤ a ∧ a ≤ code.tiles.length)
    (hdag : mk.bdag = some a) :
    (outPass d (render (codeContent code hcode dig cb probe) mk)).2 = Key.HALT ↔
      bindingSet code hcode (recTile code a ha) (segDir (outSide d (digVal dig))) = ∅ := by
  rw [out_halt_iff_all_n _ d mk a ha.1 ha.2 hdag]
  simp only [codeContent, codeTab_eq code hcode a ha, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, SideEncoder.markAt_eq_n_iff]
  constructor
  · intro h
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    rw [SideEncoder.mem_bindingSet] at ht
    obtain ⟨j, rfl⟩ := (SideEncoder.mem_tileFinset_iff code t).mp ht.1
    exact h j ht.2
  · intro h j hb
    have : tileAt code j ∈ bindingSet code hcode (recTile code a ha)
        (segDir (outSide d (digVal dig))) :=
      (SideEncoder.mem_bindingSet code hcode _ _ _).mpr ⟨SideEncoder.tileAt_mem_tileFinset code j, hb⟩
    rw [h] at this
    exact absurd this (Finset.notMem_empty _)

#print axioms side4_add_two
#print axioms segDir_eq
#print axioms codeContent_wf
#print axioms takeable_iff_mem_bindingSet
#print axioms selRun_eq_run
#print axioms select_pass_code
#print axioms select_sound
#print axioms select_live
#print axioms out_halt_iff_bindingSet_empty

end Tile.Section4.Round3.CarriedWordSelection
