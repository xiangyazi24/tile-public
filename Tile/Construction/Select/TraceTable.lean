/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.ReachTable
public import Tile.Construction.Select.SelectTable
public import Tile.Construction.Select.Scan
public import Tile.Checker.IndexTree
public import Tile.Construction.Select.Fast
public import Tile.Construction.Select.Certificate
public import Tile.Construction.Select.BF1eCertificate
public import Tile.Construction.Select.BF2eCertificate
public import Tile.Construction.Select.BF3eCertificate
public import Tile.Construction.Select.BF1eSelect
public import Tile.Construction.Select.BF2eSelect
public import Tile.Construction.Select.BF3eSelect
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.Generated

@[expose] public section


/-!
# The SELECT trace fact of the four even tables

`Tile.Construction.Select.WordTrace.SelTraceFact T` (field 8, `take_last`, through
`R5SelectWorldFacts.facts_of`) is the nondeterministic form of a table's committed SELECT
certificates. It was checked by `#eval` on `BF`, `BF1e`, `BF2e`, `BF3e`, not in Lean. This module
proves it, stated as `TraceFact D selStart selCode` (the same five fields, with `T.base.data`,
`T.selStart`, `T.selCode` as parameters; `OptPath` is `Tile.Construction.Select.WordTrace.OptPath`
verbatim). The Round3 adapter instantiates it at `Tile.Construction.Labels.SelExhaustion.tab k`.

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

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select
open Tile.Construction.Passes.Out.CarriedWord (Sym)
open Tile.Checker.IndexTree

/-! ## 1. Option paths and the trace fact (verbatim from `Tile.Construction.Select.WordTrace`) -/

/-- An option path of the table along a bit list, never leaving a live state. -/
inductive OptPath (D : Data) : ℕ → List Bool → ℕ → Prop
  | nil (s : ℕ) : OptPath D s [] s
  | cons (s : ℕ) (b : Bool) (bs : List Bool) (t : ℕ) (r : Row) (hr : r ∈ D.rows) (hs : r.s = s)
      (hb : r.b = b) (hk : 4 ≤ D.keyOf s) (h : OptPath D r.t bs t) : OptPath D s (b :: bs) t

/-- `Tile.Construction.Select.WordTrace.SelTraceFact T` with `T.base.data`, `T.selStart`,
`T.selCode` as parameters. -/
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
lemmas live in `Tile.Construction.Select.Fast` (same names), where the BF table certificates use
them. -/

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
    obtain ⟨o, ho, ht⟩ := Tile.Construction.Select.ReachTable.row_opt D r hr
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

/-! ## 4a. Moving the trace fact to a sibling table

Two tables that agree outside a set `R` of states (`Data.TablesAgree`,
`Tile.Construction.Select.Transfer`) have the same option paths from every state outside `R`;
so a trace fact whose codes and start lie outside `R` moves from one to the other. -/

/-- **An option path of `D` from outside `R` is an option path of `E`**, and ends outside `R`. -/
theorem optPath_transfer {R : List ℕ} {D E : Data} (h : Data.TablesAgree R D E) (hn : D.n = E.n)
    {s : ℕ} {bs : List Bool} {t : ℕ} (hp : OptPath D s bs t) :
    R.contains s = false → OptPath E s bs t ∧ R.contains t = false := by
  induction hp with
  | nil s => exact fun hs => ⟨OptPath.nil s, hs⟩
  | cons s b bs t r hr hs hb hk _ ih =>
    intro hR
    have hR' : R.contains r.s = false := by rw [hs]; exact hR
    obtain ⟨hrE, ht⟩ := h.row_transfer hn hr hR'
    obtain ⟨hp', htR⟩ := ih ht
    exact ⟨OptPath.cons s b bs t r hrE hs hb (by rw [← h.keyOf_eq]; exact hk) hp', htR⟩

/-- **The trace fact moves to a table that agrees outside `R`**, when the codes and the
start lie outside `R`. -/
theorem TraceFact.transfer {R : List ℕ} {D E : Data} (h : Data.TablesAgree R D E) (hn : D.n = E.n)
    {selStart : ℕ} {selCode : SelCode} (hc : selCode.all (fun x => !R.contains x.2) = true)
    (hs : R.contains selStart = false) (hD : TraceFact D selStart selCode) :
    TraceFact E selStart selCode where
  header t hp := hD.header t (optPath_transfer h.symm hn.symm hp hs).1
  codes x hx := by
    rw [← h.keyOf_eq]
    exact hD.codes x hx
  scan x hx s hs' hph k t hk hp := by
    obtain ⟨h1, h2⟩ := hD.scan x hx s hs' hph k t hk
      (optPath_transfer h.symm hn.symm hp (Data.out_of_all hc hx)).1
    exact ⟨fun hk1 => by rw [← h.keyOf_eq]; exact h1 hk1, h2⟩
  final x hx k t hk1 hk2 hp := by
    rw [← h.keyOf_eq]
    exact hD.final x hx k t hk1 hk2 (optPath_transfer h.symm hn.symm hp (Data.out_of_all hc hx)).1
  start := by
    rw [← h.keyOf_eq]
    exact hD.start

/-! ## 5. The four even tables -/

/-- The `(phase, signature)` code table of a generated `selCode` (as `BF.selCodeS`). -/
def codeOf (l : List ((ℕ × ℕ × Bool) × (Bool × Bool × Bool × Bool) × ℕ)) : SelCode :=
  l.map fun x => ((x.1, x.2.1), x.2.2)

/-- The tree fits of the even tables are the certificate modules' `treeOK` (side `0` a kernel
walk, sides `1`-`3` by `TreeOK.of_tables`, `Tile.Construction.Select.Transfer`). -/
theorem treeOK_BF : TreeOK BF.data := BF.treeOK
theorem treeOK_BF1e : TreeOK BF1e.data := BF1e.treeOK
theorem treeOK_BF2e : TreeOK BF2e.data := BF2e.treeOK
theorem treeOK_BF3e : TreeOK BF3e.data := BF3e.treeOK

theorem check_BF : traceCheck (recTree BF.data) BF.selStart (codeOf BF.selCode) = true := by
  decide +kernel

theorem trace_BF : TraceFact BF.data BF.selStart (codeOf BF.selCode) :=
  traceFact_of_check _ treeOK_BF _ _ check_BF
/-- The side-`1` trace fact: the `BF` trace fact, transferred (`BF1e.tables_agree`; the
SELECT codes and start lie outside `BF1e.diffStates`). -/
theorem trace_BF1e : TraceFact BF1e.data BF1e.selStart (codeOf BF1e.selCode) :=
  TraceFact.transfer BF1e.tables_agree
    ((show BF.data.n = 2904 from rfl).trans (show BF1e.data.n = 2904 from rfl).symm)
    BF1e.sel_out (by decide) trace_BF
/-- The side-`2` trace fact: the `BF` trace fact, transferred (`BF2e.tables_agree`; the
SELECT codes and start lie outside `BF2e.diffStates`). -/
theorem trace_BF2e : TraceFact BF2e.data BF2e.selStart (codeOf BF2e.selCode) :=
  TraceFact.transfer BF2e.tables_agree
    ((show BF.data.n = 2904 from rfl).trans (show BF2e.data.n = 2904 from rfl).symm)
    BF2e.sel_out (by decide) trace_BF
/-- The side-`3` trace fact: the `BF` trace fact, transferred (`BF3e.tables_agree`; the
SELECT codes and start lie outside `BF3e.diffStates`). -/
theorem trace_BF3e : TraceFact BF3e.data BF3e.selStart (codeOf BF3e.selCode) :=
  TraceFact.transfer BF3e.tables_agree
    ((show BF.data.n = 2904 from rfl).trans (show BF3e.data.n = 2904 from rfl).symm)
    BF3e.sel_out (by decide) trace_BF

end Tile.Construction.Select.TraceTable

#print axioms Tile.Construction.Select.TraceTable.trace_BF
#print axioms Tile.Construction.Select.TraceTable.trace_BF1e
#print axioms Tile.Construction.Select.TraceTable.trace_BF2e
#print axioms Tile.Construction.Select.TraceTable.trace_BF3e
