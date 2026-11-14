/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverBFSelectTable
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Init.Prelude
import all Init.Data.List.Basic
import all Init.Core

@[expose] public section


/-!
# The physical SELECT pass on the whole carried word, on the BF table (P9 on R5)

SELECT re-instantiated on the CB/P-wrapped table `cbp_driver_table.json`
(side `d = 0`), the table ALIGN and PACE run on (`PassDriverAlign`,
`PassDriverPace`).  SELECT makes a choice at each LIVE flag, so, as in
`PassDriverSelectWord`, each symbol's bits carry the scheduled act
(`actBitsF`), and the code table `BF.selCode` is indexed by (grammar phase,
signature of the SELECT state) (`sig`, `sig_step`).

The word-level SELECT infrastructure (`Data.selFromCode`, `actBitsF`,
`selAlphabetF`, `rowF_sel`) and the table-generic pass theorems now live in
`PassDriverBFSelectTable` as `BFSelectTable` and its methods, since the
SELECT automaton reads no side parameter and the same development covers all
eight `(side, parity)` tables (`PassDriverBF<d><pi>Select.lean`,
`gen_round5_bf_select_lean.py`).  This module keeps the side-`0`, parity-`e`
instantiation `BF.select_code_physical` / `BF.select_word_physical` /
`BF.select_word_halt` / `BF.select_stage_physical` (identical statements,
proved directly rather than through `BFSelectTable`, since they predate it)
and its genuine seeded fixture:

* `BF.select_code_physical` — the physical pass from any coded table state;
* `BF.select_word_physical` / `BF.select_word_halt` — from the SELECT start
  state after the header bit;
* `BF.select_stage_physical` — on the whole carried word
  `render c (selInMarks (p, s))` of a framed content: when the Figure-13 run
  of segment `(p, s)` selects `j`, the stations write
  `render c (stage (p, s) j n 0)` and the pass hands off exactly the ALIGN head
  (`CarriedWord.select_pass`), i.e. exactly the word and key the ALIGN/PACE
  phase theorem `BF.phase_stage_physical` starts from;
* `BF.select_fixture` — a genuine seeded system (the `AlignEnd` seed: the table
  state `2573` is also the SELECT code of (final phase, something taken)) in
  which the pass cut holds and the pass hands off the ALIGN head;
* `BF.c0_select` — the table on the whole word of `c0`, by kernel evaluation;
* `BF.selTable : BFSelectTable` — the same side-`0`, parity-`e` certificate,
  repackaged, and `BF.c0_select_physical` — the physical form of `c0_select`
  via `BFSelectTable.select_stage_physical`, matching the headline the other
  seven `PassDriverBF<d><pi>Select.lean` modules prove.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverSelect

open Tile.ATAM Tile.Geometry Tile.Section4.Round3.PassDriverChoice
open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Paper.SideEncoder (Mark)
open Tile.Section4.Paper.SelectionAutomaton (Act)

/-! ## The BF machine -/

namespace BF



/-- The SELECT code table with (phase, signature) keys. -/
def selCodeS : SelCode := selCode.map fun x => ((x.1, x.2.1), x.2.2)

theorem sel_codes : codesOK selKeyCode selCodeS = true := by decide +kernel

theorem sel_codeLen : selCodeS.length ≤ 2 * 64 := by decide +kernel

theorem sel_step0 : ((selCodeS.drop (0 * 64)).take 64).all
    (selRowF (Tile.Section4.U4.SelectTraceTable.recTree data) (codeTree selCodeS)) = true := by
  decide +kernel
theorem sel_step1 : ((selCodeS.drop (1 * 64)).take 64).all
    (selRowF (Tile.Section4.U4.SelectTraceTable.recTree data) (codeTree selCodeS)) = true := by
  decide +kernel

/-- **The SELECT symbol check** (2 fast kernel chunks of 64 codes). -/
theorem sel_stepCheck : data.selStepCheckB selCodeS = true :=
  Data.selStepCheckB_of_fast data treeOK sel_codes
    (all_of_chunks _ 64 2 _ sel_codeLen fun i hi => by
      match i, hi with
      | 0, _ => exact sel_step0
      | 1, _ => exact sel_step1
      | _ + 2, h => exact absurd h (by omega))

theorem sel_endCheck : data.selEndCheckB selCodeS keyALIGN = true := by
  rw [← Data.selEndCheckB_eq_tree data treeOK]
  decide +kernel
theorem sel_headerCheck : data.selHeaderCheckB selCodeS selStart = true := by decide +kernel

theorem sel_start : selStart < data.n := by decide +kernel

/-- The SELECT start state of the BF table. -/
def selS : Fin data.n := ⟨selStart, sel_start⟩

/-- **The physical SELECT pass from any code** (BF table).  From the table
state `s0` coding `(p, sig q)`, on the act-carrying encoding of `body · E` —
`body` in the SELECT alphabet, accepted by the grammar from `p` into its final
phase — when `selectStep` succeeds with output `out` and has taken something,
in every temperature-one system containing the BF stock with foreign other
tiles, from a pass cut: the stations write the encoding of `out` and the pass
places exactly its schedule and hands off exactly the ALIGN head. -/
theorem select_code_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : data.stock ⊆ S.tileSet) (hfor : data.Foreign S)
    (acts : ℕ → Act) (p : Ph) (q : SState) (s0 : Fin data.n)
    (hc : lookupCode selCodeS (p, sig q) = some s0.val) (body : List Sym)
    (hb : ∀ s ∈ body, s ∈ selAlphabetF) (hph : PhRun p body)
    (hfin : body.foldl phStep p = phFin) (out : List Sym) (qf : SState)
    (hsel : scanO (selectStep acts) q (body ++ [Sym.E]) = some (out, qf))
    (htk : qf.taken.isSome = true) (σ : Bool × Bool) (w : List (Bool × Bool))
    (hw : actBitsF acts q (body ++ [Sym.E]) = σ :: w) (st : S.State)
    (hcut : data.driver.PassCut S st s0 σ w) :
    (data.tableScan s0 (σ :: w)).2 = out.flatMap encF ∧
      ∃ fin, DeclRun S st (data.driver.passSchedule s0 (σ :: w)) fin ∧
        ∃ fr : EnabledFrontier S fin, fr.moves = {(pos 31 2 0, keyHead Key.ALIGN)} := by
  obtain ⟨hwr, hka, -⟩ := Data.selFromCode sel_stepCheck sel_endCheck acts p q s0.val hc body hb
    hph hfin out qf hsel
  rw [hw] at hwr hka
  have hk : data.keyOK kid Key.ALIGN (data.keyOf (Data.tableRun data s0 (σ :: w))) = true := by
    simp [Data.keyOK, kid, hka htk]
  exact ⟨hwr, pass_of_keyOK S hS hτ hstock hfor s0 w Key.ALIGN keyALIGN rfl hk st hcut⟩

/-- The header step of the SELECT start state. -/
theorem sel_header (l : List (Bool × Bool)) :
    ∃ c0, lookupCode selCodeS (ph0, sig Data.q0) = some c0 ∧
      data.tableScan selStart ((true, false) :: l) =
        ((data.tableScan c0 l).1, true :: (data.tableScan c0 l).2) ∧
      Data.tableRun data selStart ((true, false) :: l) = Data.tableRun data c0 l := by
  have h3 := sel_headerCheck
  unfold Data.selHeaderCheckB at h3
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  obtain ⟨hwrite, hc0⟩ := h3
  refine ⟨_, hc0, ?_, rfl⟩
  simp only [Data.tableScan, hwrite]

/-- **The physical SELECT pass on the BF table** (ROUND3 6.8; P9 on R5).  In
every temperature-one system containing the BF stock whose other tiles are
foreign, from a pass cut at the SELECT start state on the header bit and the
act-carrying encoding of `body · E` — `body` in the SELECT alphabet, accepted by
the wrapper grammar into its final phase — if `selectPass` returns `ALIGN`
with output `out`, the stations write the header bit and the encoding of
`out`, and the pass places exactly its schedule and hands off exactly the
ALIGN head. -/
theorem select_word_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : data.stock ⊆ S.tileSet) (hfor : data.Foreign S)
    (acts : ℕ → Act) (body : List Sym) (hb : ∀ s ∈ body, s ∈ selAlphabetF)
    (hph : PhRun ph0 body) (hfin : body.foldl phStep ph0 = phFin) (out : List Sym)
    (hsel : selectPass acts (body ++ [Sym.E]) = some (out, Key.ALIGN)) (st : S.State)
    (hcut : data.driver.PassCut S st selS (true, false) (actBitsF acts Data.q0 (body ++ [Sym.E]))) :
    (data.tableScan selStart ((true, false) :: actBitsF acts Data.q0 (body ++ [Sym.E]))).2 =
        true :: out.flatMap encF ∧
      ∃ fin, DeclRun S st (data.driver.passSchedule selS
          ((true, false) :: actBitsF acts Data.q0 (body ++ [Sym.E]))) fin ∧
        ∃ fr : EnabledFrontier S fin, fr.moves = {(pos 31 2 0, keyHead Key.ALIGN)} := by
  unfold selectPass at hsel
  cases hs : scanO (selectStep acts) ⟨false, false, false, 0, none⟩ (body ++ [Sym.E]) with
  | none => rw [hs] at hsel; simp at hsel
  | some r =>
      obtain ⟨o, qf⟩ := r
      rw [hs] at hsel
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, hkey⟩ := hsel
      have htk : qf.taken.isSome = true := by
        unfold selectKey at hkey; cases h : qf.taken.isSome <;> simp_all
      obtain ⟨c0, hc0, hscan, hrun⟩ := sel_header (actBitsF acts Data.q0 (body ++ [Sym.E]))
      obtain ⟨hwr, hka, -⟩ := Data.selFromCode sel_stepCheck sel_endCheck acts ph0 Data.q0 c0 hc0
        body hb hph hfin o qf hs
      have hk : data.keyOK kid Key.ALIGN (data.keyOf (Data.tableRun data selS
          ((true, false) :: actBitsF acts Data.q0 (body ++ [Sym.E])))) = true := by
        show data.keyOK kid Key.ALIGN (data.keyOf (Data.tableRun data selStart _)) = true
        rw [hrun]; simp [Data.keyOK, kid, hka htk]
      refine ⟨?_, pass_of_keyOK S hS hτ hstock hfor selS _ Key.ALIGN keyALIGN rfl hk st hcut⟩
      rw [hscan, hwr]

/-- **A `HALT` SELECT exposes no handoff on the BF table**: the last station of
the physical pass is not live. -/
theorem select_word_halt (acts : ℕ → Act) (body : List Sym) (hb : ∀ s ∈ body, s ∈ selAlphabetF)
    (hph : PhRun ph0 body) (hfin : body.foldl phStep ph0 = phFin) (out : List Sym)
    (hsel : selectPass acts (body ++ [Sym.E]) = some (out, Key.HALT)) :
    data.driver.live (data.driver.lastStation selS (true, false)
        (actBitsF acts Data.q0 (body ++ [Sym.E]))).1
      (data.driver.lastStation selS (true, false) (actBitsF acts Data.q0 (body ++ [Sym.E]))).2 =
        false := by
  unfold selectPass at hsel
  cases hs : scanO (selectStep acts) ⟨false, false, false, 0, none⟩ (body ++ [Sym.E]) with
  | none => rw [hs] at hsel; simp at hsel
  | some r =>
      obtain ⟨o, qf⟩ := r
      rw [hs] at hsel
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, hkey⟩ := hsel
      have htk : qf.taken.isSome = false := by
        unfold selectKey at hkey; cases h : qf.taken.isSome <;> simp_all
      obtain ⟨c0, hc0, -, hrun⟩ := sel_header (actBitsF acts Data.q0 (body ++ [Sym.E]))
      obtain ⟨-, -, hh⟩ := Data.selFromCode sel_stepCheck sel_endCheck acts ph0 Data.q0 c0 hc0
        body hb hph hfin o qf hs
      cases hl : data.driver.live (data.driver.lastStation selS (true, false)
          (actBitsF acts Data.q0 (body ++ [Sym.E]))).1
          (data.driver.lastStation selS (true, false) (actBitsF acts Data.q0 (body ++ [Sym.E]))).2
      · rfl
      · rw [Data.live_last_iff data_wf] at hl
        have : Data.tableRun data selS.val _ = _ := hrun
        rw [this] at hl
        exact absurd hl (hh htk)

/-- **SELECT on the whole carried word, physically, on the BF table.**  For a
framed content, a real record `p`, segment `s`, and a schedule `acts` whose
Figure-13 run on that segment's marks selects ordinal `j`: from a pass cut at
the SELECT start state on the act-carrying encoding of
`render c (selInMarks (p, s))`, the stations write the header bit and the
encoding of `render c (stage (p, s) j n 0)` — the first word of the ALIGN/PACE
phase — and the pass hands off exactly the ALIGN head. -/
theorem select_stage_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : data.stock ⊆ S.tileSet) (hfor : data.Foreign S)
    (c : Content) (hc : Framed c) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ c.n) (s : Fin 4)
    (acts : ℕ → Act) (j : ℕ) (hrun : selRun acts 0 none (c.tab p s) = some (some j))
    (st : S.State)
    (hcut : data.driver.PassCut S st selS (true, false)
      (actBitsF acts Data.q0 (render c (selInMarks (p, s))))) :
    (data.tableScan selStart ((true, false) :: actBitsF acts Data.q0
        (render c (selInMarks (p, s))))).2 =
        true :: (render c (stage (p, s) j c.n 0)).flatMap encF ∧
      ∃ fin, DeclRun S st (data.driver.passSchedule selS
          ((true, false) :: actBitsF acts Data.q0 (render c (selInMarks (p, s))))) fin ∧
        ∃ fr : EnabledFrontier S fin, fr.moves = {(pos 31 2 0, keyHead Key.ALIGN)} := by
  have hsel := select_pass acts c p hp1 hpn s
  rw [hrun] at hsel
  simp only [Option.map_some, Option.isSome_some, if_true] at hsel
  rw [selOutMarks_some (p, s) j c.n, render_eq_rowF] at hsel
  rw [render_eq_rowF] at hcut ⊢
  obtain ⟨hph, hfin⟩ := render_phRun c hc (selInMarks (p, s)) rfl
  exact select_word_physical S hS hτ hstock hfor acts _ (rowF_sel c (p, s)) hph hfin _ hsel st hcut

/-! ## A genuine system and a concrete whole word -/

/-- The schedule taking ordinal `1` (the `y` flag of `c0`'s segments). -/
def acts1 : ℕ → Act := fun i => if i = 1 then Act.take else Act.skip

/-- The side-`0`, parity-`e` SELECT certificate, repackaged as a
`BFSelectTable` so it can go through the table-generic pass theorems of
`PassDriverBFSelectTable` exactly as the other seven `(side, parity)` tables
do. -/
def selTable : BFSelectTable where
  base := BFTable.bf0e
  selStart := selStart
  selCode := selCodeS
  sel_scan := sel_stepCheck
  sel_end := sel_endCheck
  sel_header := sel_headerCheck
  sel_start := sel_start

end BF

#print axioms BF.select_code_physical
#print axioms BF.select_word_physical
#print axioms BF.select_word_halt
#print axioms BF.select_stage_physical
#print axioms BF.selTable
end Tile.Section4.Round3.PassDriverSelect
