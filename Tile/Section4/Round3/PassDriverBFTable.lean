/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverPace

@[expose] public section


/-!
# The ALIGN/PACE phase theorem for any certified BF table (P11/I2)

`PassDriverAlign` / `PassDriverPace` prove the physical ALIGN/PACE phase on
one concrete table, `BF.data` (side `d = 0`, parity `e`).  Their proofs use of
that table only: `Data.WF`, the ALIGN and PACE code tables with their three
kernel checks (symbol, end, header), the start states, and the three live
reset-key ids.  This module packages exactly these facts as a structure
`BFTable` and proves the whole phase for every inhabitant.

Why a record and not a rotation: the other winner sides are **not** conjugate
to side 0 (`design-round5/cbp/bf_side_conjugacy.json`: the OUT step reads
`a = (2 d0 + d1 - d) % 4`, so the 22-state OUT `D` prefix differs; at parity
`e` the generated `optTable` differs in 2-6 rows), and parity `o` has another
stock (other kinds, slots and sites).  Each `(side, parity)` is therefore its
own generated data module (`gen_round5_bf_side_lean.py`) with its own kernel
certificate, and this module turns each certificate into the phase theorem.

## Main results

* `BFTable.pass_of_keyOK` — a pass whose table run ends on a key with a
  receiver hands off exactly that key's head;
* `BFTable.align_render_physical`, `BFTable.pace_render_physical` — the
  physical ALIGN / PACE pass on any framed carried word;
* `BFTable.phase_stage_physical` — the whole ALIGN/PACE phase at every `n`;
* `BFTable.bf0e` — side `0`, parity `e` (`BF.data`) is an instance, from the
  existing checks of `PassDriverAlign` / `PassDriverPace`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverSelect

open Tile.ATAM Tile.Geometry Tile.Section4.Round3.PassDriverChoice
open Tile.Section4.Round3.CarriedWord

/-- The reset-key id of a word-level key with a receiver, for key ids
`a` (ALIGN), `p` (PACE), `f` (FUP, the physical key of PACE's `OUT`). -/
def kidOf (a p f : ℕ) : Key → Option ℕ
  | Key.ALIGN => some a
  | Key.PACE => some p
  | Key.OUT => some f
  | _ => none

/-- The generated ALIGN code list with `AState` keys. -/
def alignCodeOf (l : List ((ℕ × ℕ × Bool) × (ℕ × ℕ × Bool) × ℕ)) : List ((Ph × AState) × ℕ) :=
  l.map fun x => ((x.1, ⟨x.2.1.1, x.2.1.2.1, x.2.1.2.2⟩), x.2.2)

/-- The generated PACE code list with `PState` keys. -/
def paceCodeOf (l : List ((ℕ × ℕ × Bool) × (Bool × ℕ) × ℕ)) : List ((Ph × PState) × ℕ) :=
  l.map fun x => ((x.1, ⟨x.2.1.1, x.2.1.2⟩), x.2.2)

/-- **A certified BF table**: a symbolic driver stock that is well formed,
with ALIGN and PACE code tables that pass the symbol, end and header checks of
`PassDriverBFScan` against the table, and whose three phase keys are live.
Every field is a closed kernel fact about generated data. -/
structure BFTable where
  /-- the generated station data -/
  data : Data
  /-- `Data.WF` of the data (the physical route certificate) -/
  wf : data.WF
  /-- ALIGN / PACE header states -/
  alignStart : ℕ
  paceStart : ℕ
  /-- reset-key ids of ALIGN, PACE, FUP -/
  keyALIGN : ℕ
  keyPACE : ℕ
  keyFUP : ℕ
  /-- the tile exposed for a key without receiver (never used by the theorems) -/
  guard : PTile
  /-- generated ALIGN / PACE code lists -/
  alignCode : List ((ℕ × ℕ × Bool) × (ℕ × ℕ × Bool) × ℕ)
  paceCode : List ((ℕ × ℕ × Bool) × (Bool × ℕ) × ℕ)
  align_scan : data.scanCheckB (gstep alignStep) (admG alignAdm) alignAlphabet
    (alignCodeOf alignCode) = true
  align_end : data.endScanCheckB (keyG alignKey) (kidOf keyALIGN keyPACE keyFUP)
    (alignCodeOf alignCode) = true
  align_header : data.headerScanCheckB (alignCodeOf alignCode) alignStart (ph0, aq0) = true
  align_start : alignStart < data.n
  pace_scan : data.scanCheckB (gstep paceStep) (admG paceAdm) paceAlphabet
    (paceCodeOf paceCode) = true
  pace_end : data.endScanCheckB (keyG paceKey) (kidOf keyALIGN keyPACE keyFUP)
    (paceCodeOf paceCode) = true
  pace_header : data.headerScanCheckB (paceCodeOf paceCode) paceStart (ph0, pq0) = true
  pace_start : paceStart < data.n
  live : keyALIGN ∈ data.liveKeys ∧ keyPACE ∈ data.liveKeys ∧ keyFUP ∈ data.liveKeys

namespace BFTable

variable (T : BFTable)

/-- The reset-key id of a word-level key with a receiver. -/
def kid : Key → Option ℕ := kidOf T.keyALIGN T.keyPACE T.keyFUP

/-- The handoff head of a word-level key (the guard tile if it has none). -/
def keyHead (k : Key) : PTile := match T.kid k with
  | some j => T.data.head j
  | none => T.guard

/-- The ALIGN / PACE start states. -/
def alignS : Fin T.data.n := ⟨T.alignStart, T.align_start⟩
def paceS : Fin T.data.n := ⟨T.paceStart, T.pace_start⟩

theorem kid_live (k : Key) (j : ℕ) (hj : T.kid k = some j) : j ∈ T.data.liveKeys := by
  obtain ⟨ha, hp, hf⟩ := T.live
  cases k <;> simp only [kid, kidOf, Option.some.injEq, reduceCtorEq] at hj <;> subst hj <;>
    assumption

/-- **A pass whose table run ends on a key with a receiver hands off exactly
that key's head** (the table-generic form of `BF.pass_of_keyOK`). -/
theorem pass_of_keyOK (S : System 3 Label) (hS : S.glue = physics) (hτ : S.temperature = 1)
    (hstock : T.data.stock ⊆ S.tileSet) (hfor : T.data.Foreign S) (s0 : Fin T.data.n)
    {σ : Bool × Bool} (bits : List (Bool × Bool)) (k : Key) (j : ℕ) (hj : T.kid k = some j)
    (hk : T.data.keyOK T.kid k (T.data.keyOf (Data.tableRun T.data s0 (σ :: bits))) = true)
    (st : S.State) (hcut : T.data.driver.PassCut S st s0 σ bits) :
    ∃ fin, DeclRun S st (T.data.driver.passSchedule s0 (σ :: bits)) fin ∧
      ∃ fr : EnabledFrontier S fin, fr.moves = {(pos 31 2 0, T.keyHead k)} := by
  have hkey : T.data.keyOf (Data.tableRun T.data s0 (σ :: bits)) = j := by
    unfold Data.keyOK at hk; rw [hj] at hk; simpa using hk
  have hlive : T.data.driver.live (T.data.driver.lastStation s0 σ bits).1
      (T.data.driver.lastStation s0 σ bits).2 = true := by
    rw [Data.live_last_iff T.wf, hkey]; exact T.kid_live k j hj
  obtain ⟨fin, hrun, fr, hfr⟩ :=
    Data.select_pass T.wf S hS hτ hstock hfor _ s0 _ st hlive hcut
  refine ⟨fin, hrun, fr, ?_⟩
  rw [hfr, Data.finalExit_eq T.wf, hkey]
  simp [keyHead, hj]

/-! ## ALIGN -/

/-- **The physical ALIGN pass computes `alignPass`** on any word of the ALIGN
alphabet accepted by the grammar and admissible for ALIGN. -/
theorem align_word_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : T.data.stock ⊆ S.tileSet) (hfor : T.data.Foreign S)
    (body : List Sym) (hb : ∀ s ∈ body, s ∈ alignAlphabet) (hph : PhRun ph0 body)
    (hfin : body.foldl phStep ph0 = phFin) (hadm : AdmRun alignStep alignAdm aq0 body)
    (out : List Sym) (k : Key)
    (hpass : alignPass (body ++ [Sym.E]) = (out, k)) (j : ℕ) (hj : T.kid k = some j)
    (st : S.State)
    (hcut : T.data.driver.PassCut S st T.alignS (true, false) (bitsF (body ++ [Sym.E]))) :
    (T.data.tableScan T.alignStart ((true, false) :: bitsF (body ++ [Sym.E]))).2 =
        true :: out.flatMap encF ∧
      ∃ fin, DeclRun S st (T.data.driver.passSchedule T.alignS
          ((true, false) :: bitsF (body ++ [Sym.E]))) fin ∧
        ∃ fr : EnabledFrontier S fin, fr.moves = {(pos 31 2 0, T.keyHead k)} := by
  obtain ⟨hw, hk⟩ := Data.wrapped_pass T.data alignStep alignAdm alignAlphabet T.align_scan
    T.align_end T.align_header (fun _ => rfl) body hb hph hfin hadm
  have hpass' : ((scan alignStep aq0 (body ++ [Sym.E])).1,
      alignKey (scan alignStep aq0 (body ++ [Sym.E])).2) = (out, k) := hpass
  simp only [Prod.mk.injEq] at hpass'
  obtain ⟨hout, hkey⟩ := hpass'
  rw [hout] at hw
  rw [hkey] at hk
  exact ⟨hw, T.pass_of_keyOK S hS hτ hstock hfor T.alignS _ k j hj hk st hcut⟩

/-- **The physical ALIGN pass on any framed carried word without `B†`.** -/
theorem align_render_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : T.data.stock ⊆ S.tileSet) (hfor : T.data.Foreign S)
    (c : Content) (hc : Framed c) (mk : Marks) (hs : mk.sstar = none) (hdag : mk.bdag = none)
    (out : List Sym) (k : Key)
    (hpass : alignPass (render c mk) = (out, k)) (j : ℕ) (hj : T.kid k = some j) (st : S.State)
    (hcut : T.data.driver.PassCut S st T.alignS (true, false) (bitsF (render c mk))) :
    (T.data.tableScan T.alignStart ((true, false) :: bitsF (render c mk))).2 =
        true :: out.flatMap encF ∧
      ∃ fin, DeclRun S st (T.data.driver.passSchedule T.alignS
          ((true, false) :: bitsF (render c mk))) fin ∧
        ∃ fr : EnabledFrontier S fin, fr.moves = {(pos 31 2 0, T.keyHead k)} := by
  rw [render_eq_rowF] at hpass hcut ⊢
  obtain ⟨hph, hfin⟩ := render_phRun c hc mk hs
  exact T.align_word_physical S hS hτ hstock hfor _ (rowF_align c mk hs hdag) hph hfin
    (admRun_rowF_align c mk) _ k hpass j hj st hcut

/-- The keys along the ALIGN/PACE phase have receivers. -/
theorem kid_stageKey (j n i : ℕ) (_hi : i ≤ n + 1) :
    T.kid (stageKey j n i) =
      some (if i ≤ j then T.keyALIGN else if i ≤ n then T.keyPACE else T.keyFUP) := by
  unfold stageKey
  split_ifs <;> rfl

/-- **The ALIGN passes of the phase, physically** (`i ≤ j`). -/
theorem align_stage_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : T.data.stock ⊆ S.tileSet) (hfor : T.data.Foreign S)
    (c : Content) (hc : Framed c) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ c.n)
    (s : Fin 4) (j : ℕ) (hj : j < c.n) (i : ℕ) (hi : i ≤ j) (st : S.State)
    (hcut : T.data.driver.PassCut S st T.alignS (true, false)
      (bitsF (render c (stage (p, s) j c.n i)))) :
    (T.data.tableScan T.alignStart
        ((true, false) :: bitsF (render c (stage (p, s) j c.n i)))).2 =
        true :: (render c (stage (p, s) j c.n (i + 1))).flatMap encF ∧
      ∃ fin, DeclRun S st (T.data.driver.passSchedule T.alignS
          ((true, false) :: bitsF (render c (stage (p, s) j c.n i)))) fin ∧
        ∃ fr : EnabledFrontier S fin,
          fr.moves = {(pos 31 2 0, T.keyHead (stageKey j c.n (i + 1)))} := by
  have hstep := BF.stage_step c hwf p hp1 hpn s j hj i (by omega)
  have hkey : stageKey j c.n i = Key.ALIGN := by simp [stageKey, hi]
  rw [hkey] at hstep
  exact T.align_render_physical S hS hτ hstock hfor c hc _ (BF.stage_sstar _ j c.n i)
    (BF.stage_bdag_align _ j c.n i hi) _ _ hstep _ (T.kid_stageKey j c.n (i + 1) (by omega))
    st hcut

/-! ## PACE -/

/-- **The physical PACE pass computes `pacePass`.** -/
theorem pace_word_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : T.data.stock ⊆ S.tileSet) (hfor : T.data.Foreign S)
    (body : List Sym) (hb : ∀ s ∈ body, s ∈ paceAlphabet) (hph : PhRun ph0 body)
    (hfin : body.foldl phStep ph0 = phFin) (hadm : AdmRun paceStep paceAdm pq0 body)
    (out : List Sym) (k : Key)
    (hpass : pacePass (body ++ [Sym.E]) = (out, k)) (j : ℕ) (hj : T.kid k = some j)
    (st : S.State)
    (hcut : T.data.driver.PassCut S st T.paceS (true, false) (bitsF (body ++ [Sym.E]))) :
    (T.data.tableScan T.paceStart ((true, false) :: bitsF (body ++ [Sym.E]))).2 =
        true :: out.flatMap encF ∧
      ∃ fin, DeclRun S st (T.data.driver.passSchedule T.paceS
          ((true, false) :: bitsF (body ++ [Sym.E]))) fin ∧
        ∃ fr : EnabledFrontier S fin, fr.moves = {(pos 31 2 0, T.keyHead k)} := by
  obtain ⟨hw, hk⟩ := Data.wrapped_pass T.data paceStep paceAdm paceAlphabet T.pace_scan
    T.pace_end T.pace_header (fun _ => rfl) body hb hph hfin hadm
  have hpass' : ((scan paceStep pq0 (body ++ [Sym.E])).1,
      paceKey (scan paceStep pq0 (body ++ [Sym.E])).2) = (out, k) := hpass
  simp only [Prod.mk.injEq] at hpass'
  obtain ⟨hout, hkey⟩ := hpass'
  rw [hout] at hw
  rw [hkey] at hk
  exact ⟨hw, T.pass_of_keyOK S hS hτ hstock hfor T.paceS _ k j hj hk st hcut⟩

/-- **The physical PACE pass on any framed carried word.** -/
theorem pace_render_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : T.data.stock ⊆ S.tileSet) (hfor : T.data.Foreign S)
    (c : Content) (hc : Framed c) (mk : Marks) (hs : mk.sstar = none) (out : List Sym) (k : Key)
    (hpass : pacePass (render c mk) = (out, k)) (j : ℕ) (hj : T.kid k = some j) (st : S.State)
    (hcut : T.data.driver.PassCut S st T.paceS (true, false) (bitsF (render c mk))) :
    (T.data.tableScan T.paceStart ((true, false) :: bitsF (render c mk))).2 =
        true :: out.flatMap encF ∧
      ∃ fin, DeclRun S st (T.data.driver.passSchedule T.paceS
          ((true, false) :: bitsF (render c mk))) fin ∧
        ∃ fr : EnabledFrontier S fin, fr.moves = {(pos 31 2 0, T.keyHead k)} := by
  rw [render_eq_rowF] at hpass hcut ⊢
  obtain ⟨hph, hfin⟩ := render_phRun c hc mk hs
  exact T.pace_word_physical S hS hτ hstock hfor _ (rowF_pace c mk hs) hph hfin
    (admRun_rowF_pace c mk) _ k hpass j hj st hcut

/-- **The PACE passes of the phase, physically** (`j < i ≤ n`). -/
theorem pace_stage_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : T.data.stock ⊆ S.tileSet) (hfor : T.data.Foreign S)
    (c : Content) (hc : Framed c) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ c.n)
    (s : Fin 4) (j : ℕ) (hj : j < c.n) (i : ℕ) (hji : j < i) (hi : i ≤ c.n) (st : S.State)
    (hcut : T.data.driver.PassCut S st T.paceS (true, false)
      (bitsF (render c (stage (p, s) j c.n i)))) :
    (T.data.tableScan T.paceStart
        ((true, false) :: bitsF (render c (stage (p, s) j c.n i)))).2 =
        true :: (render c (stage (p, s) j c.n (i + 1))).flatMap encF ∧
      ∃ fin, DeclRun S st (T.data.driver.passSchedule T.paceS
          ((true, false) :: bitsF (render c (stage (p, s) j c.n i)))) fin ∧
        ∃ fr : EnabledFrontier S fin,
          fr.moves = {(pos 31 2 0, T.keyHead (stageKey j c.n (i + 1)))} := by
  have hstep := BF.stage_step c hwf p hp1 hpn s j hj i hi
  have hkey : stageKey j c.n i = Key.PACE := by
    simp [stageKey, show ¬ i ≤ j by omega, hi]
  rw [hkey] at hstep
  exact T.pace_render_physical S hS hτ hstock hfor c hc _ (BF.stage_sstar _ j c.n i) _ _ hstep
    _ (T.kid_stageKey j c.n (i + 1) (by omega)) st hcut

/-! ## The whole phase -/

/-- The start state of the `i`-th post-SELECT pass: ALIGN for `i ≤ j`, PACE
after FOUND. -/
def phaseStart (j i : ℕ) : Fin T.data.n := if i ≤ j then T.alignS else T.paceS

/-- **The ALIGN/PACE phase, physically, on the whole carried word, at every
`n`, for any certified BF table** (ROUND3 6.9; P10/P11; R5 CB/P).  For every
framed content, LIVE segment `(p, s)` of a real record, selected ordinal
`j < n` and `i ≤ n`: from a pass cut at `phaseStart j i` on the encoding of
`render c (stage (p, s) j n i)`, the stations write the header bit and the
encoding of `render c (stage (i + 1))`, and the pass places exactly its
schedule and hands off exactly the head of `stageKey (i + 1)`. -/
theorem phase_stage_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : T.data.stock ⊆ S.tileSet) (hfor : T.data.Foreign S)
    (c : Content) (hc : Framed c) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ c.n)
    (s : Fin 4) (j : ℕ) (hj : j < c.n) (i : ℕ) (hi : i ≤ c.n) (st : S.State)
    (hcut : T.data.driver.PassCut S st (T.phaseStart j i) (true, false)
      (bitsF (render c (stage (p, s) j c.n i)))) :
    (T.data.tableScan (T.phaseStart j i).val
        ((true, false) :: bitsF (render c (stage (p, s) j c.n i)))).2 =
        true :: (render c (stage (p, s) j c.n (i + 1))).flatMap encF ∧
      ∃ fin, DeclRun S st (T.data.driver.passSchedule (T.phaseStart j i)
          ((true, false) :: bitsF (render c (stage (p, s) j c.n i)))) fin ∧
        ∃ fr : EnabledFrontier S fin,
          fr.moves = {(pos 31 2 0, T.keyHead (stageKey j c.n (i + 1)))} := by
  by_cases hij : i ≤ j
  · simp only [phaseStart, hij, if_true] at hcut ⊢
    exact T.align_stage_physical S hS hτ hstock hfor c hc hwf p hp1 hpn s j hj i hij st hcut
  · simp only [phaseStart, hij, if_false] at hcut ⊢
    exact T.pace_stage_physical S hS hτ hstock hfor c hc hwf p hp1 hpn s j hj i (by omega) hi st
      hcut

/-- The handoff heads along the phase: the ALIGN head while `i ≤ j`, the PACE
head up to `i ≤ n`, the FUP head after the last pass. -/
theorem keyHead_stageKey (j n i : ℕ) :
    T.keyHead (stageKey j n i) =
      if i ≤ j then T.data.head T.keyALIGN else if i ≤ n then T.data.head T.keyPACE
      else T.data.head T.keyFUP := by
  unfold keyHead stageKey kid kidOf
  split_ifs <;> rfl

/-! ## Side 0, parity `e` is an instance -/

/-- **`BF.data` (side `0`, parity `e`) is a certified BF table**, from the
checks already made in `PassDriverBFCertificate`, `PassDriverAlign` and
`PassDriverPace`. -/
def bf0e : BFTable where
  data := BF.data
  wf := BF.data_wf
  alignStart := BF.alignStart
  paceStart := BF.paceStart
  keyALIGN := BF.keyALIGN
  keyPACE := BF.keyPACE
  keyFUP := BF.keyFUP
  guard := BF.guardTile
  alignCode := BF.alignCode
  paceCode := BF.paceCode
  align_scan := BF.align_scanCheck
  align_end := BF.align_endCheck
  align_header := BF.align_headerCheck
  align_start := BF.align_start
  pace_scan := BF.pace_scanCheck
  pace_end := BF.pace_endCheck
  pace_header := BF.pace_headerCheck
  pace_start := BF.pace_start
  live := ⟨BF.kid_live Key.ALIGN _ rfl, BF.kid_live Key.PACE _ rfl, BF.kid_live Key.OUT _ rfl⟩

end BFTable

end Tile.Section4.Round3.PassDriverSelect

#print axioms Tile.Section4.Round3.PassDriverSelect.BFTable.phase_stage_physical
#print axioms Tile.Section4.Round3.PassDriverSelect.BFTable.keyHead_stageKey
#print axioms Tile.Section4.Round3.PassDriverSelect.BFTable.bf0e
