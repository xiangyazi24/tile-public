/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.SelectReachTable
public import Tile.Section4.Round3.PassDriverBFSelectTable
public import Tile.Section4.Round3.PassDriverBFScan
public import Tile.Checker.IndexTree
public import Tile.Section4.Round3.PassDriverBFFast
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated

@[expose] public section


/-!
# The SELECT trace fact of the four even tables

`R5SelectWordTrace.SelTraceFact T` (field 8, `take_last`, through
`R5SelectWorldFacts.facts_of`) is the nondeterministic form of a table's committed SELECT
certificates. It was checked by `#eval` on `BF`, `BF1e`, `BF2e`, `BF3e`, not in Lean. This module
proves it, stated as `TraceFact D selStart selCode` (the same five fields, with `T.base.data`,
`T.selStart`, `T.selCode` as parameters; `OptPath` is `R5SelectWordTrace.OptPath` verbatim). The
Round3 adapter instantiates it at `R5SelExhaustion.tab k`.

Method:
* option paths are followed as state sets (`runSet`); `optPath_mem` shows every endpoint lies in
  the set;
* the sets are computed against a balanced index tree of per-state records
  `(keyOf s, opts s false, opts s true)` (`build`, `zipRecs`, `recAt_eq`), so each lookup is
  logarithmic;
* one `decide +kernel` check per table (`traceCheck`), over its 81 codes, 15 symbols, and every
  prefix of each symbol's bits.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.SelectTraceTable

open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.CarriedWord (Sym)
open Tile.Checker.IndexTree

/-! ## 1. Option paths and the trace fact (verbatim from `R5SelectWordTrace`) -/

/-- An option path of the table along a bit list, never leaving a live state. -/
inductive OptPath (D : Data) : ℕ → List Bool → ℕ → Prop
  | nil (s : ℕ) : OptPath D s [] s
  | cons (s : ℕ) (b : Bool) (bs : List Bool) (t : ℕ) (r : Row) (hr : r ∈ D.rows) (hs : r.s = s)
      (hb : r.b = b) (hk : 4 ≤ D.keyOf s) (h : OptPath D r.t bs t) : OptPath D s (b :: bs) t

/-- `R5SelectWordTrace.SelTraceFact T` with `T.base.data`, `T.selStart`, `T.selCode` as
parameters. -/
structure TraceFact (D : Data) (selStart : ℕ) (selCode : SelCode) : Prop where
  header : ∀ t, OptPath D selStart [true] t →
    ∃ x ∈ selCode, x.1.1 = ph0 ∧ x.2 = t
  codes : ∀ x ∈ selCode, 4 ≤ D.keyOf x.2
  scan : ∀ x ∈ selCode, ∀ s ∈ selAlphabetF, phStep x.1.1 s ≠ phBad →
    ∀ (k : ℕ) (t : ℕ), k ≤ (encF s).length → OptPath D x.2 ((encF s).take k) t →
      (1 ≤ k → 4 ≤ D.keyOf t) ∧
      (k = (encF s).length → ∃ y ∈ selCode, y.1.1 = phStep x.1.1 s ∧ y.2 = t)
  final : ∀ x ∈ selCode, ∀ (k t : ℕ), 1 ≤ k → k < (encF Sym.E).length →
    OptPath D x.2 ((encF Sym.E).take k) t → 4 ≤ D.keyOf t
  start : 4 ≤ D.keyOf selStart

/-! ## 2. Per-state records in a balanced tree

`Rec`, `zipRecs`, `build`, `recTree`, `recAt`, `TreeOK`, `recAt_eq`, `keyT`, `optsT` and their
lemmas live in `Round3.PassDriverBFFast` (same names), where the BF table certificates use them. -/

/-! ## 3. Option paths as state sets -/

/-- One bit from a set of states, through non-live states only. -/
def stepSet (t : T Rec) (S : List ℕ) (b : Bool) : List ℕ :=
  S.flatMap fun s => if 4 ≤ keyT t s then (optsT t s b).map Prod.snd else []

/-- A bit list from a set of states. -/
def runSet (t : T Rec) : List ℕ → List Bool → List ℕ
  | S, [] => S
  | S, b :: bs => runSet t (stepSet t S b) bs

/-- **Every option path ends in the state set.** -/
theorem optPath_mem (D : Data) (h : TreeOK D) {s : ℕ} {bs : List Bool} {t : ℕ}
    (hp : OptPath D s bs t) : ∀ S : List ℕ, s ∈ S → t ∈ runSet (recTree D) S bs := by
  induction hp with
  | nil s => intro S hS; exact hS
  | cons s b bs t r hr hs hb hk _ ih =>
    intro S hS
    apply ih
    obtain ⟨o, ho, ht⟩ := SelectReachTable.row_opt D r hr
    unfold stepSet
    refine List.mem_flatMap.mpr ⟨s, hS, ?_⟩
    rw [keyT_eq D h, if_pos hk, optsT_eq D h]
    rw [hs, hb] at ho
    exact List.mem_map.mpr ⟨o, ho, ht.symm⟩

/-! ## 4. The check -/

/-- `c` is the state of a code of phase `p`. -/
def isCode (selCode : SelCode) (p : Ph) (c : ℕ) : Bool :=
  selCode.any fun y => decide (y.1.1 = p) && decide (y.2 = c)

/-- The scan clause of one code and one symbol. -/
def scanOK (t : T Rec) (selCode : SelCode) (x : (Ph × (Bool × Bool × Bool × Bool)) × ℕ)
    (s : Sym) : Bool :=
  decide (phStep x.1.1 s = phBad) ||
    (List.range ((encF s).length + 1)).all fun k =>
      (runSet t [x.2] ((encF s).take k)).all fun u =>
        (decide (k < 1) || decide (4 ≤ keyT t u)) &&
        (!decide (k = (encF s).length) || isCode selCode (phStep x.1.1 s) u)

/-- The final clause of one code. -/
def finalOK (t : T Rec) (x : (Ph × (Bool × Bool × Bool × Bool)) × ℕ) : Bool :=
  (List.range (encF Sym.E).length).all fun k =>
    decide (k < 1) || (runSet t [x.2] ((encF Sym.E).take k)).all fun u => decide (4 ≤ keyT t u)

/-- **The trace check of a table.** -/
def traceCheck (t : T Rec) (selStart : ℕ) (selCode : SelCode) : Bool :=
  (runSet t [selStart] [true]).all (isCode selCode ph0) &&
  selCode.all (fun x => decide (4 ≤ keyT t x.2)) &&
  selCode.all (fun x => selAlphabetF.all (scanOK t selCode x)) &&
  selCode.all (finalOK t) &&
  decide (4 ≤ keyT t selStart)

theorem isCode_spec {selCode : SelCode} {p : Ph} {c : ℕ} (h : isCode selCode p c = true) :
    ∃ y ∈ selCode, y.1.1 = p ∧ y.2 = c := by
  unfold isCode at h
  obtain ⟨y, hy, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨y, hy, hc⟩

/-- **The check gives the trace fact.** -/
theorem traceFact_of_check (D : Data) (h : TreeOK D) (selStart : ℕ) (selCode : SelCode)
    (hc : traceCheck (recTree D) selStart selCode = true) : TraceFact D selStart selCode := by
  unfold traceCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hh, hcodes⟩, hscan⟩, hfin⟩, hstart⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact isCode_spec (hh t (optPath_mem D h ht [selStart] (List.mem_singleton_self _)))
  · intro x hx
    rw [← keyT_eq D h]
    exact hcodes x hx
  · intro x hx s hs hbad k t hk ht
    have h1 := hscan x hx s hs
    unfold scanOK at h1
    simp only [Bool.or_eq_true, decide_eq_true_eq, hbad, false_or, List.all_eq_true,
      List.mem_range, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    have h2 := h1 k (by omega) t (optPath_mem D h ht [x.2] (List.mem_singleton_self _))
    obtain ⟨h3, h4⟩ := h2
    refine ⟨fun hk1 => ?_, fun hkl => ?_⟩
    · rw [← keyT_eq D h]
      rcases h3 with h3 | h3
      · omega
      · exact h3
    · rcases h4 with h4 | h4
      · exact absurd hkl h4
      · exact isCode_spec h4
  · intro x hx k t hk1 hk ht
    have h1 := hfin x hx
    unfold finalOK at h1
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 k hk with h2 | h2
    · omega
    · rw [← keyT_eq D h]
      exact h2 t (optPath_mem D h ht [x.2] (List.mem_singleton_self _))
  · rw [← keyT_eq D h]
    exact hstart

/-! ## 5. The four even tables -/

/-- The `(phase, signature)` code table of a generated `selCode` (as `BF.selCodeS`). -/
def codeOf (l : List ((ℕ × ℕ × Bool) × (Bool × Bool × Bool × Bool) × ℕ)) : SelCode :=
  l.map fun x => ((x.1, x.2.1), x.2.2)

theorem treeOK_BF : TreeOK BF.data := by decide +kernel
theorem treeOK_BF1e : TreeOK BF1e.data := by decide +kernel
theorem treeOK_BF2e : TreeOK BF2e.data := by decide +kernel
theorem treeOK_BF3e : TreeOK BF3e.data := by decide +kernel

theorem check_BF : traceCheck (recTree BF.data) BF.selStart (codeOf BF.selCode) = true := by
  decide +kernel

theorem check_BF1e :
    traceCheck (recTree BF1e.data) BF1e.selStart (codeOf BF1e.selCode) = true := by
  decide +kernel

theorem check_BF2e :
    traceCheck (recTree BF2e.data) BF2e.selStart (codeOf BF2e.selCode) = true := by
  decide +kernel

theorem check_BF3e :
    traceCheck (recTree BF3e.data) BF3e.selStart (codeOf BF3e.selCode) = true := by
  decide +kernel

theorem trace_BF : TraceFact BF.data BF.selStart (codeOf BF.selCode) :=
  traceFact_of_check _ treeOK_BF _ _ check_BF
theorem trace_BF1e : TraceFact BF1e.data BF1e.selStart (codeOf BF1e.selCode) :=
  traceFact_of_check _ treeOK_BF1e _ _ check_BF1e
theorem trace_BF2e : TraceFact BF2e.data BF2e.selStart (codeOf BF2e.selCode) :=
  traceFact_of_check _ treeOK_BF2e _ _ check_BF2e
theorem trace_BF3e : TraceFact BF3e.data BF3e.selStart (codeOf BF3e.selCode) :=
  traceFact_of_check _ treeOK_BF3e _ _ check_BF3e

end Tile.Section4.U4.SelectTraceTable

#print axioms Tile.Section4.U4.SelectTraceTable.trace_BF
#print axioms Tile.Section4.U4.SelectTraceTable.trace_BF1e
#print axioms Tile.Section4.U4.SelectTraceTable.trace_BF2e
#print axioms Tile.Section4.U4.SelectTraceTable.trace_BF3e
