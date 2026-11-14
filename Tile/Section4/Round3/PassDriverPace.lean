/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverAlign
import all Tile.Section4.Round3.PassDriverBFGenerated

@[expose] public section


/-!
# The physical PACE pass computes `CarriedWord.pacePass` on the whole carried word (P10)

PACE, like ALIGN, runs on the BF stock (`cbp_driver_table.json`, side `d = 0`):
it is the BF driver started at the PACE header state `BF.paceStart`, reading
the header bit and the physical encoding `encF` of the whole carried word.
This module instantiates `Data.wrapped_pass` of `PassDriverBFScan` with the
PACE scan `CarriedWord.paceStep` (state `(ds, wk)`, code table `BF.paceCode`
by (grammar phase, state)), and then assembles the whole ALIGN/PACE phase
along `CarriedWord.cursor_invariant`.

**Admissible** here is the complement of the one error sink of `b2.py` `pace`
that `paceStep` lacks: a second `B*`.  A rendered carried word has at most one
`B*` (`render_countP_Bstar`); the PACE alphabet contains every header (`B*`,
`B†`), segment header, flag, digit and auxiliary symbol.

## Main results

* `BF.pace_word_physical`, `BF.pace_render_physical` — as for ALIGN;
* `BF.pace_stage_physical` — for `j < i ≤ n`, the `i`-th post-SELECT pass is a
  PACE pass writing `render c (stage (i+1))` and handing off `PACE` (`i < n`)
  or, on the "no next `B`" pass `i = n`, `OUT`, whose physical key is `FUP`
  (R5: PACE-final `OUT` hands off to the physical FUP return);
* `BF.phase_stage_physical` — **the whole phase**: for every `i ≤ n`, the
  `i`-th post-SELECT pass, started at the ALIGN start state when `i ≤ j` and
  at the PACE start state otherwise, writes `render c (stage (i+1))` and hands
  off exactly the head of `stageKey (i+1)`.  With `exactly_n_succ_passes` this
  is `ALIGN^(j+1) · PACE^(n−j)` followed by the FUP head, at every `n`.

Scope as in `PassDriverAlign`: the whole carried word of a `Framed` content,
the BF stock (side `d = 0`, parity `e`, symbolic labels); consecutive passes
are separate pass theorems (each from its own pass cut); the geometry that
turns one pass's handoff head into the next pass's cut is the business of the
block layout, not of these theorems.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverSelect

open Tile.ATAM Tile.Geometry Tile.Section4.Round3.PassDriverChoice
open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Paper.SideEncoder (Mark)

/-! ## The PACE alphabet and admissibility -/

/-- The symbols a PACE pass reads: digits, all four headers, segment headers,
flags, and the auxiliary symbols of the wrapper. -/
def paceAlphabet : List Sym :=
  [Sym.D false, Sym.D true, Sym.B false false, Sym.B false true, Sym.B true false,
    Sym.B true true, Sym.SEG false, Sym.SEG true] ++ flagAlphabet ++ auxAlphabet

/-- Every symbol of a carried word without `S*` is in the PACE alphabet. -/
theorem rowF_pace (c : Content) (mk : Marks) (hs : mk.sstar = none) :
    ∀ x ∈ rowF c mk, x ∈ paceAlphabet := by
  apply rowF_mem paceAlphabet c mk hs
  · intro x; cases x <;> simp [paceAlphabet]
  · intro x hx; simp [paceAlphabet, hx]
  · intro st r; cases st <;> cases decide (mk.bdag = some r) <;> simp [paceAlphabet]
  · intro x hx
    cases x with
    | SEG l => cases l <;> simp [paceAlphabet]
    | flag m e t => simp [paceAlphabet, flag_mem m e t]
    | _ => simp [InSeg] at hx

/-- The steps `b2.py` `pace` accepts: no second `B*`. -/
def paceAdm (q : PState) : Sym → Bool
  | Sym.B true _ => decide (q.wk = 0)
  | _ => true

theorem paceStep_wk (q : PState) (s : Sym) (h : (paceStep q s).2.wk ≠ 0) :
    q.wk ≠ 0 ∨ isBstar s = true := by
  cases s with
  | B st dg =>
      cases st
      · simp only [paceStep, Bool.false_eq_true, if_false] at h
        split_ifs at h with h1
        · left; omega
        · exact Or.inl h
      · exact Or.inr rfl
  | _ => exact Or.inl h

/-- **At most one `B*` makes an admissible PACE run.** -/
theorem admRun_pace : ∀ (w : List Sym) (q : PState),
    (q.wk ≠ 0 → w.countP isBstar = 0) → w.countP isBstar ≤ 1 → AdmRun paceStep paceAdm q w
  | [], _ => fun _ _ => trivial
  | s :: w, q => by
      intro hb cb
      simp only [List.countP_cons] at hb cb
      refine ⟨?_, admRun_pace w _ ?_ (by split at cb <;> omega)⟩
      · cases s with
        | B st dg =>
            cases st
            · rfl
            · by_contra hq
              have : q.wk ≠ 0 := by simpa [paceAdm] using hq
              have := hb this
              simp [isBstar] at this
        | _ => rfl
      · intro h
        rcases paceStep_wk q s h with h1 | h1
        · have := hb h1; split at this <;> omega
        · rw [h1, if_pos rfl] at cb; omega

/-- The initial PACE state. -/
def pq0 : PState := ⟨false, 0⟩

/-- **Every carried word is an admissible PACE run.** -/
theorem admRun_rowF_pace (c : Content) (mk : Marks) :
    AdmRun paceStep paceAdm pq0 (rowF c mk) := by
  apply admRun_pace _ pq0 (fun h => absurd rfl h)
  rw [countP_rowF isBstar rfl]
  exact render_countP_Bstar c mk

/-! ## The BF machine -/

namespace BF

/-- The PACE code table with (phase, `PState`) keys. -/
def paceCodeS : List ((Ph × PState) × ℕ) :=
  paceCode.map fun x => ((x.1, ⟨x.2.1.1, x.2.1.2⟩), x.2.2)

theorem pace_codes : codesOK paceKeyCode (paceCodeS) = true := by decide +kernel

theorem pace_scan0 : (((paceCodeS).drop (0 * 64)).take 64).all
    (rowCheckF (gstep paceStep) (admG paceAdm) paceAlphabet (Tile.Section4.U4.SelectTraceTable.recTree data)
      paceKeyCode (codeTree (paceCodeS))) = true := by
  decide +kernel
theorem pace_codeLen : (paceCodeS).length ≤ 1 * 64 := by decide +kernel

/-- **The PACE symbol check** (1 fast kernel chunks of 64 codes). -/
theorem pace_scanCheck :
    data.scanCheckB (gstep paceStep) (admG paceAdm) paceAlphabet (paceCodeS) = true :=
  Data.scanCheckB_of_fast (gstep paceStep) (admG paceAdm) paceAlphabet data treeOK paceKeyCode pace_codes
    (all_of_chunks _ 64 1 _ pace_codeLen fun i hi => by
      match i, hi with
      | 0, _ => exact pace_scan0
      | _ + 1, h => exact absurd h (by omega))

theorem pace_endCheck : data.endScanCheckB (keyG paceKey) kid paceCodeS = true := by
  rw [← Data.endScanCheckB_eq_tree data treeOK]
  decide +kernel
theorem pace_headerCheck : data.headerScanCheckB paceCodeS paceStart (ph0, pq0) = true := by
  decide +kernel

theorem pace_start : paceStart < data.n := by decide +kernel

/-- The PACE start state of the BF table. -/
def paceS : Fin data.n := ⟨paceStart, pace_start⟩

/-- **The physical PACE pass computes `pacePass`** (ROUND3 6.9; P10; R5 CB/P
wrapper).  In every temperature-one system containing the BF stock whose other
tiles are foreign, from a pass cut at the PACE start state on the header bit
and the encoding `encF` of a word `body · E` — `body` in the PACE alphabet,
accepted by the wrapper grammar into its final phase, admissible for PACE —
the bits the stations write are the header bit and the encoding of
`pacePass`'s output, and when `pacePass` exposes `PACE` or `OUT` the declared
run places exactly the pass schedule and its endpoint frontier is exactly that
key's head (`OUT` ↦ the FUP head). -/
theorem pace_word_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : data.stock ⊆ S.tileSet) (hfor : data.Foreign S)
    (body : List Sym) (hb : ∀ s ∈ body, s ∈ paceAlphabet) (hph : PhRun ph0 body)
    (hfin : body.foldl phStep ph0 = phFin) (hadm : AdmRun paceStep paceAdm pq0 body)
    (out : List Sym) (k : Key)
    (hpass : pacePass (body ++ [Sym.E]) = (out, k)) (j : ℕ) (hj : kid k = some j)
    (st : S.State) (hcut : data.driver.PassCut S st paceS (true, false) (bitsF (body ++ [Sym.E]))) :
    (data.tableScan paceStart ((true, false) :: bitsF (body ++ [Sym.E]))).2 =
        true :: out.flatMap encF ∧
      ∃ fin, DeclRun S st (data.driver.passSchedule paceS ((true, false) :: bitsF (body ++ [Sym.E])))
          fin ∧ ∃ fr : EnabledFrontier S fin, fr.moves = {(pos 31 2 0, keyHead k)} := by
  obtain ⟨hw, hk⟩ := Data.wrapped_pass data paceStep paceAdm paceAlphabet pace_scanCheck
    pace_endCheck pace_headerCheck (fun _ => rfl) body hb hph hfin hadm
  have hpass' : ((scan paceStep pq0 (body ++ [Sym.E])).1,
      paceKey (scan paceStep pq0 (body ++ [Sym.E])).2) = (out, k) := hpass
  simp only [Prod.mk.injEq] at hpass'
  obtain ⟨hout, hkey⟩ := hpass'
  rw [hout] at hw
  rw [hkey] at hk
  exact ⟨hw, pass_of_keyOK S hS hτ hstock hfor paceS _ k j hj hk st hcut⟩

/-- **The physical PACE pass from any code** (the general form of
`pace_word_physical`): from the table state `s0` coding `(p, q)`, on
`bitsF (body · E)` with `body` accepted by the grammar from `p` into its final
phase and admissible for PACE from `q`, from a pass cut, the stations write
the encoding of the scan's output and, when the key `paceKey` names has a
receiver (`PACE`, or `OUT` ↦ FUP), the pass hands off exactly its head. -/
theorem pace_code_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : data.stock ⊆ S.tileSet) (hfor : data.Foreign S)
    (p : Ph) (q : PState) (s0 : Fin data.n) (hc : lookupCode paceCodeS (p, q) = some s0.val)
    (body : List Sym) (hb : ∀ s ∈ body, s ∈ paceAlphabet) (hph : PhRun p body)
    (hfin : body.foldl phStep p = phFin) (hadm : AdmRun paceStep paceAdm q body)
    (σ : Bool × Bool) (w : List (Bool × Bool)) (hw : bitsF (body ++ [Sym.E]) = σ :: w)
    (k : Key) (hk : paceKey (scan paceStep q (body ++ [Sym.E])).2 = k) (j : ℕ)
    (hj : kid k = some j) (st : S.State) (hcut : data.driver.PassCut S st s0 σ w) :
    (data.tableScan s0 (σ :: w)).2 = (scan paceStep q (body ++ [Sym.E])).1.flatMap encF ∧
      ∃ fin, DeclRun S st (data.driver.passSchedule s0 (σ :: w)) fin ∧
        ∃ fr : EnabledFrontier S fin, fr.moves = {(pos 31 2 0, keyHead k)} := by
  obtain ⟨hwr, hkk⟩ := Data.wrapped_from data paceStep paceAdm paceAlphabet pace_scanCheck
    pace_endCheck (fun _ => rfl) p q s0.val hc body hb hph hfin hadm
  rw [hw] at hwr hkk
  rw [hk] at hkk
  exact ⟨hwr, pass_of_keyOK S hS hτ hstock hfor s0 w k j hj hkk st hcut⟩

/-- **The physical PACE pass on any framed carried word** (arbitrary `n`,
arbitrary marks without `S*`), on the whole word. -/
theorem pace_render_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : data.stock ⊆ S.tileSet) (hfor : data.Foreign S)
    (c : Content) (hc : Framed c) (mk : Marks) (hs : mk.sstar = none) (out : List Sym) (k : Key)
    (hpass : pacePass (render c mk) = (out, k)) (j : ℕ) (hj : kid k = some j) (st : S.State)
    (hcut : data.driver.PassCut S st paceS (true, false) (bitsF (render c mk))) :
    (data.tableScan paceStart ((true, false) :: bitsF (render c mk))).2 =
        true :: out.flatMap encF ∧
      ∃ fin, DeclRun S st (data.driver.passSchedule paceS
          ((true, false) :: bitsF (render c mk))) fin ∧
        ∃ fr : EnabledFrontier S fin, fr.moves = {(pos 31 2 0, keyHead k)} := by
  rw [render_eq_rowF] at hpass hcut ⊢
  obtain ⟨hph, hfin⟩ := render_phRun c hc mk hs
  exact pace_word_physical S hS hτ hstock hfor _ (rowF_pace c mk hs) hph hfin
    (admRun_rowF_pace c mk) _ k hpass j hj st hcut

/-- **The PACE passes of the ALIGN/PACE phase, physically, on the whole
carried word** (ROUND3 6.9; P10; R5 CB/P).  For every framed content, LIVE
segment `(p, s)` of a real record, selected ordinal `j < n` and `j < i ≤ n`:
from a pass cut at the PACE start state on the encoding of
`render c (stage (p, s) j n i)`, the stations write the header bit and the
encoding of `render c (stage (i + 1))`, and the pass places exactly its
schedule and hands off exactly the head of `stageKey (i + 1)`: PACE for
`i < n`, OUT (physical FUP) on the "no next `B`" pass `i = n`. -/
theorem pace_stage_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : data.stock ⊆ S.tileSet) (hfor : data.Foreign S)
    (c : Content) (hc : Framed c) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ c.n)
    (s : Fin 4) (j : ℕ) (hj : j < c.n) (i : ℕ) (hji : j < i) (hi : i ≤ c.n) (st : S.State)
    (hcut : data.driver.PassCut S st paceS (true, false)
      (bitsF (render c (stage (p, s) j c.n i)))) :
    (data.tableScan paceStart
        ((true, false) :: bitsF (render c (stage (p, s) j c.n i)))).2 =
        true :: (render c (stage (p, s) j c.n (i + 1))).flatMap encF ∧
      ∃ fin, DeclRun S st (data.driver.passSchedule paceS
          ((true, false) :: bitsF (render c (stage (p, s) j c.n i)))) fin ∧
        ∃ fr : EnabledFrontier S fin,
          fr.moves = {(pos 31 2 0, keyHead (stageKey j c.n (i + 1)))} := by
  have hstep := stage_step c hwf p hp1 hpn s j hj i hi
  have hkey : stageKey j c.n i = Key.PACE := by
    simp [stageKey, show ¬ i ≤ j by omega, hi]
  rw [hkey] at hstep
  exact pace_render_physical S hS hτ hstock hfor c hc _ (stage_sstar _ j c.n i) _ _ hstep
    _ (kid_stageKey j c.n (i + 1) (by omega)) st hcut

/-- The start state of the `i`-th post-SELECT pass: ALIGN for `i ≤ j`, PACE
after FOUND. -/
def phaseStart (j i : ℕ) : Fin data.n := if i ≤ j then alignS else paceS

/-- **The ALIGN/PACE phase, physically, on the whole carried word, at every
`n`** (ROUND3 6.9; P10; R5 CB/P).  For every framed content, LIVE segment
`(p, s)` of a real record, selected ordinal `j < n` and `i ≤ n`: from a pass
cut at `phaseStart j i` on the encoding of `render c (stage (p, s) j n i)`,
the stations write the header bit and the encoding of
`render c (stage (i + 1))`, and the pass places exactly its schedule and hands
off exactly the head of `stageKey (i + 1)`.  So the passes are
`ALIGN^(j+1) · PACE^(n−j)` and the last one hands off the FUP head
(`CarriedWord.exactly_n_succ_passes`). -/
theorem phase_stage_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : data.stock ⊆ S.tileSet) (hfor : data.Foreign S)
    (c : Content) (hc : Framed c) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ c.n)
    (s : Fin 4) (j : ℕ) (hj : j < c.n) (i : ℕ) (hi : i ≤ c.n) (st : S.State)
    (hcut : data.driver.PassCut S st (phaseStart j i) (true, false)
      (bitsF (render c (stage (p, s) j c.n i)))) :
    (data.tableScan (phaseStart j i).val
        ((true, false) :: bitsF (render c (stage (p, s) j c.n i)))).2 =
        true :: (render c (stage (p, s) j c.n (i + 1))).flatMap encF ∧
      ∃ fin, DeclRun S st (data.driver.passSchedule (phaseStart j i)
          ((true, false) :: bitsF (render c (stage (p, s) j c.n i)))) fin ∧
        ∃ fr : EnabledFrontier S fin,
          fr.moves = {(pos 31 2 0, keyHead (stageKey j c.n (i + 1)))} := by
  by_cases hij : i ≤ j
  · simp only [phaseStart, hij, if_true] at hcut ⊢
    exact align_stage_physical S hS hτ hstock hfor c hc hwf p hp1 hpn s j hj i hij st hcut
  · simp only [phaseStart, hij, if_false] at hcut ⊢
    exact pace_stage_physical S hS hτ hstock hfor c hc hwf p hp1 hpn s j hj i (by omega) hi st
      hcut

/-- The handoff heads along the phase: the ALIGN head while `i ≤ j`, the PACE
head up to `i ≤ n`, the FUP head after the last pass. -/
theorem keyHead_stageKey (j n i : ℕ) :
    keyHead (stageKey j n i) =
      if i ≤ j then headALIGN else if i ≤ n then headPACE else headFUP := by
  unfold keyHead stageKey kid
  split_ifs <;> rfl

end BF

#print axioms BF.pace_word_physical
#print axioms BF.pace_code_physical
#print axioms BF.pace_render_physical
#print axioms BF.pace_stage_physical
#print axioms BF.phase_stage_physical
#print axioms BF.keyHead_stageKey

end Tile.Section4.Round3.PassDriverSelect
