/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverBFTable

@[expose] public section


/-!
# The physical SELECT pass on any certified BF table (P9/P11/I2)

SELECT makes the take/skip choice at each LIVE flag (R1_SA of the flag's `p4`
bit station).  Its automaton (`CarriedWord.selectStep`/`SState`, keyed by the
grammar phase and the SELECT-state signature `sig`) reads no side parameter
`d`: only the table state numbers differ across the eight `(side, parity)`
tables (`gen_round5_bf_side_lean.py`'s `selCode`), the same way `alignCode` /
`paceCode` do for ALIGN/PACE.  This module packages the SELECT symbol, end and
header checks as a structure `BFSelectTable`, layered on top of `BFTable`
(P11's ALIGN/PACE record), and proves the whole physical SELECT pass once, for
every inhabitant of `BFSelectTable` — the table-generic form of the pass
theorem `PassDriverBFSelect.BF` proves directly on the side-`0`, parity-`e`
table.

## Main results

* `Data.selFromCode` — the table simulation of `selectStep` from any code:
  written bits, and at `E` the ALIGN reset key if something was taken, no live
  key otherwise;
* `BFSelectTable.select_code_physical` — the physical pass from any coded
  table state;
* `BFSelectTable.select_word_physical` / `BFSelectTable.select_word_halt` —
  from the SELECT start state after the header bit;
* `BFSelectTable.select_stage_physical` — on the whole carried word
  `render c (selInMarks (p, s))` of a framed content: when the Figure-13 run
  of segment `(p, s)` selects `j`, the stations write
  `render c (stage (p, s) j n 0)` and the pass hands off exactly the ALIGN
  head (`CarriedWord.select_pass`), i.e. exactly the word and key the
  ALIGN/PACE phase theorem `BFTable.phase_stage_physical` starts from.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverSelect

open Tile.ATAM Tile.Geometry Tile.Section4.Round3.PassDriverChoice
open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Paper.SideEncoder (Mark)
open Tile.Section4.Paper.SelectionAutomaton (Act)


/-- The symbols SELECT reads on the BF table: the SELECT body alphabet (marks
clear) and the auxiliary symbols of the wrapper. -/
def selAlphabetF : List Sym := alphabet ++ auxAlphabet

/-- The `(bit, act)` driver symbols of a word read from the SELECT state `q`,
in the physical encoding `encF`: every bit of a symbol carries the act
scheduled for the current ordinal. -/
def actBitsF (acts : ℕ → Act) : SState → List Sym → List (Bool × Bool)
  | _, [] => []
  | q, s :: w => (encF s).map (fun b => (b, isTake (acts q.ord))) ++
      match selectStep acts q s with
      | some r => actBitsF acts r.2 w
      | none => []

/-- A SELECT code table on the BF table: (phase, signature) ↦ table state. -/
abbrev SelCode := List ((Ph × (Bool × Bool × Bool × Bool)) × ℕ)

namespace Data

variable (D : Data)

/-- The SELECT symbol check at one code: every symbol of the alphabet the
grammar accepts, under either act that `selectStep` accepts, is scanned to the
code of the next (phase, signature), writing the encoding of the output. -/
def selRowB (ct : SelCode) (x : (Ph × (Bool × Bool × Bool × Bool)) × ℕ) : Bool :=
  selAlphabetF.all fun s => [Act.skip, Act.take].all fun a =>
    decide (phStep x.1.1 s = phBad) ||
    match selectStep (fun _ => a) (canon x.1.2) s with
    | none => true
    | some r => match lookupCode ct (phStep x.1.1 s, sig r.2) with
      | none => false
      | some c' => D.tableScan x.2 ((encF s).map fun b => (b, isTake a)) == (c', encF r.1)

/-- **The SELECT symbol check** at every code. -/
def selStepCheckB (ct : SelCode) : Bool := ct.all (D.selRowB ct)

/-- **The SELECT end check**: at `E`, under either act, the table writes `E`
and reaches the ALIGN reset key in the final phase with something taken, and
no live key otherwise. -/
def selEndCheckB (ct : SelCode) (kAlign : ℕ) : Bool :=
  ct.all fun x => [false, true].all fun a =>
    (D.tableScan x.2 ((encF Sym.E).map fun b => (b, a))).2 == encF Sym.E &&
    (if decide (x.1.1 = phFin) && x.1.2.2.2.2 then
      D.keyOf (D.tableScan x.2 ((encF Sym.E).map fun b => (b, a))).1 == kAlign
    else !(D.liveKeys.contains (D.keyOf (D.tableScan x.2 ((encF Sym.E).map fun b => (b, a))).1)))

/-- **The SELECT header check**: the start state reads the header bit `1`,
writes it, and reaches the code of (initial phase, initial signature). -/
def selHeaderCheckB (ct : SelCode) (start : ℕ) : Bool :=
  (D.pick start true false).1 && lookupCode ct (ph0, sig q0) == some (D.pick start true false).2

theorem selStepCheck_sound {ct : SelCode} (h : D.selStepCheckB ct = true) {p : Ph}
    {g : Bool × Bool × Bool × Bool} {c : ℕ} (hc : lookupCode ct (p, g) = some c) {s : Sym}
    (hs : s ∈ selAlphabetF) (hp : phStep p s ≠ phBad) (a : Act) {s' : Sym} {q' : SState}
    (hstep : selectStep (fun _ => a) (canon g) s = some (s', q')) :
    ∃ c', lookupCode ct (phStep p s, sig q') = some c' ∧
      D.tableScan c ((encF s).map fun b => (b, isTake a)) = (c', encF s') := by
  have h1 := List.all_eq_true.mp h _ (mem_of_lookupCode hc)
  unfold selRowB at h1
  have h2 := List.all_eq_true.mp h1 s hs
  have h3 := List.all_eq_true.mp h2 a (by cases a <;> simp)
  simp only [hp, decide_false, Bool.false_or, hstep] at h3
  cases hq : lookupCode ct (phStep p s, sig q') with
  | none => rw [hq] at h3; simp at h3
  | some c' =>
      rw [hq] at h3
      exact ⟨c', rfl, by simpa using h3⟩

variable {D}

/-- **The table scans a word as `selectStep` does**, from any code. -/
theorem table_bodyF {ct : SelCode} (h : D.selStepCheckB ct = true) (acts : ℕ → Act) :
    ∀ (w : List Sym) (p : Ph) (q : SState) (c : ℕ) (out : List Sym) (qf : SState),
      (∀ s ∈ w, s ∈ selAlphabetF) → PhRun p w → lookupCode ct (p, sig q) = some c →
      scanO (selectStep acts) q w = some (out, qf) →
      ∃ cf, lookupCode ct (w.foldl phStep p, sig qf) = some cf ∧
        D.tableScan c (actBitsF acts q w) = (cf, out.flatMap encF) := by
  intro w
  induction w with
  | nil =>
      intro p q c out qf _ _ hc hscan
      simp only [scanO, Option.some.injEq, Prod.mk.injEq] at hscan
      obtain ⟨rfl, rfl⟩ := hscan
      exact ⟨c, hc, rfl⟩
  | cons s w ih =>
      intro p q c out qf hw hph hc hscan
      cases hs : selectStep acts q s with
      | none => simp [scanO, hs] at hscan
      | some r =>
          obtain ⟨s', q1⟩ := r
          cases hrest : scanO (selectStep acts) q1 w with
          | none => simp [scanO, hs, hrest] at hscan
          | some t =>
              obtain ⟨o, qf'⟩ := t
              simp only [scanO, hs, hrest, Option.bind_some, Option.map_some,
                Option.some.injEq, Prod.mk.injEq] at hscan
              obtain ⟨rfl, rfl⟩ := hscan
              have hsig := sig_step acts q s
              rw [hs] at hsig
              obtain ⟨r', hr', hr'eq⟩ := Option.map_eq_some_iff.mp hsig.symm
              obtain ⟨s'', q''⟩ := r'
              simp only [Prod.mk.injEq] at hr'eq
              obtain ⟨rfl, hq''⟩ := hr'eq
              obtain ⟨c1, hc1, hscan1⟩ :=
                selStepCheck_sound D h hc (hw s (by simp)) hph.1 (acts q.ord) hr'
              rw [hq''] at hc1
              obtain ⟨cf, hcf, hscanf⟩ := ih (phStep p s) q1 c1 o qf'
                (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hph.2 hc1 hrest
              refine ⟨cf, by simpa using hcf, ?_⟩
              simp only [actBitsF, hs]
              rw [D.tableScan_append, hscan1]
              simp only [hscanf, List.flatMap_cons]

/-- `actBitsF` of a concatenation, once the first part has been scanned. -/
theorem actBitsF_append (acts : ℕ → Act) :
    ∀ (body : List Sym) (q : SState) (outb : List Sym) (qf : SState),
      scanO (selectStep acts) q body = some (outb, qf) → ∀ l : List Sym,
        actBitsF acts q (body ++ l) = actBitsF acts q body ++ actBitsF acts qf l := by
  intro body
  induction body with
  | nil =>
      intro q outb qf h l
      simp only [scanO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp [actBitsF]
  | cons s body ih =>
      intro q outb qf h l
      cases hs : selectStep acts q s with
      | none => simp [scanO, hs] at h
      | some r =>
          cases hr : scanO (selectStep acts) r.2 body with
          | none => simp [scanO, hs, hr] at h
          | some t =>
              simp only [scanO, hs, hr, Option.bind_some, Option.map_some, Option.some.injEq,
                Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              simp only [List.cons_append, actBitsF, hs, List.append_assoc]
              rw [ih r.2 t.1 t.2 hr l]

/-- **The table computes a SELECT pass from any code**: from the table state
coding `(p, sig q)`, on a word the grammar accepts from `p` into its final
phase and whose symbols are in the alphabet, followed by `E`, when
`selectStep` succeeds with output `out` and final state `qf`: the table writes
the encoding of `out`; its reset key is `kAlign` if `qf` has taken something,
and not live otherwise. -/
theorem selFromCode {ct : SelCode} {kAlign : ℕ} (h1 : D.selStepCheckB ct = true)
    (h2 : D.selEndCheckB ct kAlign = true) (acts : ℕ → Act) (p : Ph) (q : SState) (c : ℕ)
    (hc : lookupCode ct (p, sig q) = some c) (body : List Sym)
    (hb : ∀ s ∈ body, s ∈ selAlphabetF) (hph : PhRun p body)
    (hfin : body.foldl phStep p = phFin) (out : List Sym) (qf : SState)
    (hsel : scanO (selectStep acts) q (body ++ [Sym.E]) = some (out, qf)) :
    (D.tableScan c (actBitsF acts q (body ++ [Sym.E]))).2 = out.flatMap encF ∧
      (qf.taken.isSome = true →
        D.keyOf (tableRun D c (actBitsF acts q (body ++ [Sym.E]))) = kAlign) ∧
      (qf.taken.isSome = false →
        D.keyOf (tableRun D c (actBitsF acts q (body ++ [Sym.E]))) ∉ D.liveKeys) := by
  rw [scanO_append] at hsel
  cases hbody : scanO (selectStep acts) q body with
  | none => simp [hbody] at hsel
  | some rb =>
      obtain ⟨outb, qb⟩ := rb
      rw [hbody] at hsel
      have hE : scanO (selectStep acts) qb [Sym.E] = some ([Sym.E], qb) := rfl
      simp only [Option.bind_some, hE, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨cf, hcf, hscan⟩ := table_bodyF h1 acts body p q c outb qb hb hph hc hbody
      rw [hfin] at hcf
      have hbits : actBitsF acts q (body ++ [Sym.E]) =
          actBitsF acts q body ++ (encF Sym.E).map fun b => (b, isTake (acts qb.ord)) := by
        rw [actBitsF_append acts body q outb qb hbody]
        simp [actBitsF, selectStep]
      have hend := List.all_eq_true.mp h2 _ (mem_of_lookupCode hcf)
      have hend' := List.all_eq_true.mp hend (isTake (acts qb.ord)) (by cases isTake (acts qb.ord) <;> simp)
      simp only [Bool.and_eq_true, beq_iff_eq] at hend'
      obtain ⟨hEw, hEk⟩ := hend'
      rw [← D.tableScan_fst, hbits, D.tableScan_append, hscan]
      dsimp only
      refine ⟨?_, fun ht => ?_, fun ht => ?_⟩
      · simp only [hEw, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      · split at hEk
        · simpa using hEk
        · rename_i hne
          exact absurd ⟨by simp, by simpa [sig] using ht⟩ hne
      · split at hEk
        · rename_i hcond
          exact absurd hcond.2 (by simp [sig, ht])
        · simpa using hEk

end Data

/-! ## Carried words are in the SELECT alphabet -/

theorem flagSyms_sel (L : Bool) : ∀ (i : ℕ) (ms : List Mark),
    ∀ x ∈ flagSyms L none none i ms, x ∈ selAlphabetF
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by
      intro x hx
      simp only [flagSyms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · cases m <;> simp [selAlphabetF, alphabet]
      · exact flagSyms_sel L (i + 1) ms x hx

/-- Every symbol of the carried word SELECT reads (only `LIVE` marked) is in
the SELECT alphabet. -/
theorem rowF_sel (c : Content) (lv : ℕ × Fin 4) : ∀ x ∈ rowF c (selInMarks lv), x ∈ selAlphabetF := by
  have hseg : ∀ r, ∀ x ∈ segsOf c (some lv) none none r, x ∈ selAlphabetF := by
    intro r x hx
    simp only [segsOf, segSyms, List.mem_append, List.mem_cons] at hx
    rcases hx with (((h | h) | (h | h)) | (h | h)) | (h | h)
    all_goals first
      | (subst h; cases decide (some lv = some (r, _)) <;> simp [selAlphabetF, alphabet])
      | exact flagSyms_sel _ 0 _ x h
  have hcb : ∀ (i : ℕ) (cs : List (List (Bool × Bool))), ∀ x ∈ cbSyms none i cs, x ∈ selAlphabetF := by
    intro i cs
    induction cs generalizing i with
    | nil => simp [cbSyms]
    | cons c cs ih =>
        intro x hx
        have hd : decide ((none : Option ℕ) = some i) = false := by simp
        simp only [cbSyms, hd, List.mem_cons, List.mem_append, List.mem_map] at hx
        rcases hx with rfl | ⟨y, _, rfl⟩ | hx
        · simp [selAlphabetF, auxAlphabet]
        · cases y.1 <;> cases y.2 <;> simp [selAlphabetF, auxAlphabet]
        · exact ih (i + 1) x hx
  have hrec : ∀ (k r : ℕ), ∀ x ∈ recsFrom c (selInMarks lv) r k, x ∈ selAlphabetF := by
    intro k
    induction k with
    | zero => intro r x hx; simp [recsFrom] at hx
    | succ k ih =>
        intro r x hx
        simp only [recsFrom, recSyms, List.mem_append, List.mem_cons] at hx
        rcases hx with (rfl | hx) | hx
        · simp [selInMarks, selAlphabetF, alphabet]
        · exact hseg r x hx
        · exact ih (r + 1) x hx
  have hD : ∀ y, Sym.D y ∈ selAlphabetF := by intro y; cases y <;> simp [selAlphabetF, alphabet]
  intro x hx
  simp only [rowF, preSyms, selInMarks, List.mem_append, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false, or_assoc] at hx
  rcases hx with h | h | h | h | h | h | h | h | h
  all_goals first
    | exact hcb 0 _ x h
    | exact hrec _ _ x h
    | (obtain ⟨y, _, rfl⟩ := h; cases y <;> simp [selAlphabetF, auxAlphabet])
    | (subst h; first
        | exact hD _
        | simp [selAlphabetF, alphabet, auxAlphabet])
section SelectFast

open Tile.Checker.IndexTree
open Tile.Section4.U4.SelectTraceTable (Rec recTree TreeOK keyT keyT_eq)

/-! ## The SELECT checks with logarithmic lookups

The SELECT symbol and end checks with the table read from the record tree and the codes found by
binary search (`PassDriverBFFast`): a reduced certificate, sound by `Data.selStepCheckB_of_fast`
and `Data.selEndCheckB_eq_tree`. -/

/-- `Data.selRowB` with the table read from the record tree and the code found by binary
search. -/
def selRowF (t : T Rec) (cT : T ((Ph × (Bool × Bool × Bool × Bool)) × ℕ))
    (x : (Ph × (Bool × Bool × Bool × Bool)) × ℕ) : Bool :=
  selAlphabetF.all fun s => [Act.skip, Act.take].all fun a =>
    decide (phStep x.1.1 s = phBad) ||
    match selectStep (fun _ => a) (canon x.1.2) s with
    | none => true
    | some r => match codeLookup selKeyCode cT (phStep x.1.1 s, sig r.2) with
      | none => false
      | some c' => tableScanT t x.2 ((encF s).map fun b => (b, isTake a)) == (c', encF r.1)

/-- `Data.selEndCheckB` over the record tree. -/
def selEndCheckT (t : T Rec) (live : List ℕ) (ct : SelCode) (kAlign : ℕ) : Bool :=
  ct.all fun x => [false, true].all fun a =>
    (tableScanT t x.2 ((encF Sym.E).map fun b => (b, a))).2 == encF Sym.E &&
    (if decide (x.1.1 = phFin) && x.1.2.2.2.2 then
      keyT t (tableScanT t x.2 ((encF Sym.E).map fun b => (b, a))).1 == kAlign
    else !(live.contains (keyT t (tableScanT t x.2 ((encF Sym.E).map fun b => (b, a))).1)))

namespace Data

variable (D : Data) (hT : TreeOK D)
include hT

/-- **One row of the fast SELECT check gives the row of the SELECT check.** -/
theorem selRowB_of_fast {ct : SelCode} (hc : codesOK selKeyCode ct = true)
    (x : (Ph × (Bool × Bool × Bool × Bool)) × ℕ) (h : selRowF (recTree D) (codeTree ct) x = true) :
    D.selRowB ct x = true := by
  unfold selRowF at h
  unfold Data.selRowB
  rw [List.all_eq_true] at h ⊢
  intro s hs
  have h1 := List.all_eq_true.mp (h s hs)
  rw [List.all_eq_true]
  intro a ha
  have h2 := h1 a ha
  revert h2
  cases hp : decide (phStep x.1.1 s = phBad)
  · simp only [Bool.false_or]
    cases hst : selectStep (fun _ => a) (canon x.1.2) s with
    | none => intro _; rfl
    | some r =>
        dsimp only
        cases hl : codeLookup selKeyCode (codeTree ct) (phStep x.1.1 s, sig r.2) with
        | none => intro h2; exact absurd h2 (by simp)
        | some c' =>
            intro h2
            rw [lookupCode_of_codeLookup selKeyCode hc hl, ← Data.tableScan_eq_tree D hT]
            exact h2
  · intro _
    simp

/-- **The fast SELECT symbol check gives the SELECT symbol check.** -/
theorem selStepCheckB_of_fast {ct : SelCode} (hc : codesOK selKeyCode ct = true)
    (h : ct.all (selRowF (recTree D) (codeTree ct)) = true) : D.selStepCheckB ct = true := by
  unfold Data.selStepCheckB
  rw [List.all_eq_true] at h ⊢
  exact fun x hx => D.selRowB_of_fast hT hc x (h x hx)

/-- **The SELECT end check is its tree form.** -/
theorem selEndCheckB_eq_tree (ct : SelCode) (kAlign : ℕ) :
    selEndCheckT (recTree D) D.liveKeys ct kAlign = D.selEndCheckB ct kAlign := by
  have hk : keyT (recTree D) = D.keyOf := funext (keyT_eq D hT)
  unfold selEndCheckT
  rw [Data.tableScan_eq_tree D hT, hk]
  all_goals rfl

end Data

end SelectFast

/-! ## The table-generic SELECT structure -/

/-- **A certified SELECT table**: a certified BF table (`BFTable`) together
with a SELECT start state and a SELECT code table that passes the symbol, end
and header checks of the (side-independent) SELECT automaton `selectStep`
against the base table's data.  Every field beyond `base` is a closed kernel
fact about generated data (`gen_round5_bf_side_lean.py`'s `selCode`, checked
here against `PassDriverBFSelectTable`'s `Data.selStepCheckB` /
`selEndCheckB` / `selHeaderCheckB`). -/
structure BFSelectTable where
  /-- the certified BF table (ALIGN/PACE record; its `keyALIGN` is the SELECT
  reset key) -/
  base : BFTable
  /-- the SELECT start state -/
  selStart : ℕ
  /-- the generated SELECT code table -/
  selCode : SelCode
  sel_scan : base.data.selStepCheckB selCode = true
  sel_end : base.data.selEndCheckB selCode base.keyALIGN = true
  sel_header : base.data.selHeaderCheckB selCode selStart = true
  sel_start : selStart < base.data.n

namespace BFSelectTable

variable (T : BFSelectTable)

/-- The SELECT start state, as a station index. -/
def selS : Fin T.base.data.n := ⟨T.selStart, T.sel_start⟩

/-- The header step of the SELECT start state (the table-generic form of
`PassDriverBFSelect.BF.sel_header`). -/
theorem selHeaderRun (l : List (Bool × Bool)) :
    ∃ c0, lookupCode T.selCode (ph0, sig Data.q0) = some c0 ∧
      T.base.data.tableScan T.selStart ((true, false) :: l) =
        ((T.base.data.tableScan c0 l).1, true :: (T.base.data.tableScan c0 l).2) ∧
      Data.tableRun T.base.data T.selStart ((true, false) :: l) =
        Data.tableRun T.base.data c0 l := by
  have h3 := T.sel_header
  unfold Data.selHeaderCheckB at h3
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  obtain ⟨hwrite, hc0⟩ := h3
  refine ⟨_, hc0, ?_, rfl⟩
  simp only [Data.tableScan, hwrite]

/-- **The physical SELECT pass from any code** (any certified SELECT table).
From the table state `s0` coding `(p, sig q)`, on the act-carrying encoding of
`body · E` — `body` in the SELECT alphabet, accepted by the grammar from `p`
into its final phase — when `selectStep` succeeds with output `out` and has
taken something, in every temperature-one system containing the base table's
stock with foreign other tiles, from a pass cut: the stations write the
encoding of `out` and the pass places exactly its schedule and hands off
exactly the ALIGN head. -/
theorem select_code_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : T.base.data.stock ⊆ S.tileSet)
    (hfor : T.base.data.Foreign S) (acts : ℕ → Act) (p : Ph) (q : SState)
    (s0 : Fin T.base.data.n) (hc : lookupCode T.selCode (p, sig q) = some s0.val)
    (body : List Sym) (hb : ∀ s ∈ body, s ∈ selAlphabetF) (hph : PhRun p body)
    (hfin : body.foldl phStep p = phFin) (out : List Sym) (qf : SState)
    (hsel : scanO (selectStep acts) q (body ++ [Sym.E]) = some (out, qf))
    (htk : qf.taken.isSome = true) (σ : Bool × Bool) (w : List (Bool × Bool))
    (hw : actBitsF acts q (body ++ [Sym.E]) = σ :: w) (st : S.State)
    (hcut : T.base.data.driver.PassCut S st s0 σ w) :
    (T.base.data.tableScan s0 (σ :: w)).2 = out.flatMap encF ∧
      ∃ fin, DeclRun S st (T.base.data.driver.passSchedule s0 (σ :: w)) fin ∧
        ∃ fr : EnabledFrontier S fin, fr.moves = {(pos 31 2 0, T.base.keyHead Key.ALIGN)} := by
  obtain ⟨hwr, hka, -⟩ := Data.selFromCode T.sel_scan T.sel_end acts p q s0.val hc body hb
    hph hfin out qf hsel
  rw [hw] at hwr hka
  have hk : T.base.data.keyOK T.base.kid Key.ALIGN
      (T.base.data.keyOf (Data.tableRun T.base.data s0 (σ :: w))) = true := by
    simp [Data.keyOK, BFTable.kid, kidOf, hka htk]
  exact ⟨hwr, T.base.pass_of_keyOK S hS hτ hstock hfor s0 w Key.ALIGN T.base.keyALIGN rfl hk st
    hcut⟩

/-- **The physical SELECT pass from the start state** (any certified SELECT
table).  In every temperature-one system containing the base table's stock
whose other tiles are foreign, from a pass cut at the SELECT start state on
the header bit and the act-carrying encoding of `body · E` — `body` in the
SELECT alphabet, accepted by the wrapper grammar into its final phase — if
`selectPass` returns `ALIGN` with output `out`, the stations write the header
bit and the encoding of `out`, and the pass places exactly its schedule and
hands off exactly the ALIGN head. -/
theorem select_word_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : T.base.data.stock ⊆ S.tileSet)
    (hfor : T.base.data.Foreign S) (acts : ℕ → Act) (body : List Sym)
    (hb : ∀ s ∈ body, s ∈ selAlphabetF) (hph : PhRun ph0 body)
    (hfin : body.foldl phStep ph0 = phFin) (out : List Sym)
    (hsel : selectPass acts (body ++ [Sym.E]) = some (out, Key.ALIGN)) (st : S.State)
    (hcut : T.base.data.driver.PassCut S st T.selS (true, false)
      (actBitsF acts Data.q0 (body ++ [Sym.E]))) :
    (T.base.data.tableScan T.selStart
        ((true, false) :: actBitsF acts Data.q0 (body ++ [Sym.E]))).2 =
        true :: out.flatMap encF ∧
      ∃ fin, DeclRun S st (T.base.data.driver.passSchedule T.selS
          ((true, false) :: actBitsF acts Data.q0 (body ++ [Sym.E]))) fin ∧
        ∃ fr : EnabledFrontier S fin, fr.moves = {(pos 31 2 0, T.base.keyHead Key.ALIGN)} := by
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
      obtain ⟨c0, hc0, hscan, hrun⟩ := T.selHeaderRun (actBitsF acts Data.q0 (body ++ [Sym.E]))
      obtain ⟨hwr, hka, -⟩ := Data.selFromCode T.sel_scan T.sel_end acts ph0 Data.q0 c0 hc0
        body hb hph hfin o qf hs
      have hk : T.base.data.keyOK T.base.kid Key.ALIGN (T.base.data.keyOf (Data.tableRun
          T.base.data T.selS ((true, false) :: actBitsF acts Data.q0 (body ++ [Sym.E])))) =
          true := by
        show T.base.data.keyOK T.base.kid Key.ALIGN
          (T.base.data.keyOf (Data.tableRun T.base.data T.selStart _)) = true
        rw [hrun]; simp [Data.keyOK, BFTable.kid, kidOf, hka htk]
      refine ⟨?_, T.base.pass_of_keyOK S hS hτ hstock hfor T.selS _ Key.ALIGN T.base.keyALIGN
        rfl hk st hcut⟩
      rw [hscan, hwr]

/-- **A `HALT` SELECT exposes no handoff** (any certified SELECT table): the
last station of the physical pass is not live. -/
theorem select_word_halt (acts : ℕ → Act) (body : List Sym)
    (hb : ∀ s ∈ body, s ∈ selAlphabetF) (hph : PhRun ph0 body)
    (hfin : body.foldl phStep ph0 = phFin) (out : List Sym)
    (hsel : selectPass acts (body ++ [Sym.E]) = some (out, Key.HALT)) :
    T.base.data.driver.live (T.base.data.driver.lastStation T.selS (true, false)
        (actBitsF acts Data.q0 (body ++ [Sym.E]))).1
      (T.base.data.driver.lastStation T.selS (true, false)
        (actBitsF acts Data.q0 (body ++ [Sym.E]))).2 = false := by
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
      obtain ⟨c0, hc0, -, hrun⟩ := T.selHeaderRun (actBitsF acts Data.q0 (body ++ [Sym.E]))
      obtain ⟨-, -, hh⟩ := Data.selFromCode T.sel_scan T.sel_end acts ph0 Data.q0 c0 hc0
        body hb hph hfin o qf hs
      cases hl : T.base.data.driver.live (T.base.data.driver.lastStation T.selS (true, false)
          (actBitsF acts Data.q0 (body ++ [Sym.E]))).1
          (T.base.data.driver.lastStation T.selS (true, false)
            (actBitsF acts Data.q0 (body ++ [Sym.E]))).2
      · rfl
      · rw [Data.live_last_iff T.base.wf] at hl
        have : Data.tableRun T.base.data T.selS.val _ = _ := hrun
        rw [this] at hl
        exact absurd hl (hh htk)

/-- **SELECT on the whole carried word, physically, on any certified SELECT
table** (ROUND3 6.8; P9/P11 on R5).  For a framed content, a real record `p`,
segment `s`, and a schedule `acts` whose Figure-13 run on that segment's
marks selects ordinal `j`: from a pass cut at the SELECT start state on the
act-carrying encoding of `render c (selInMarks (p, s))`, the stations write
the header bit and the encoding of `render c (stage (p, s) j n 0)` — the
first word of the ALIGN/PACE phase — and the pass hands off exactly the ALIGN
head. -/
theorem select_stage_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : T.base.data.stock ⊆ S.tileSet)
    (hfor : T.base.data.Foreign S) (c : Content) (hc : Framed c) (p : ℕ) (hp1 : 1 ≤ p)
    (hpn : p ≤ c.n) (s : Fin 4) (acts : ℕ → Act) (j : ℕ)
    (hrun : selRun acts 0 none (c.tab p s) = some (some j)) (st : S.State)
    (hcut : T.base.data.driver.PassCut S st T.selS (true, false)
      (actBitsF acts Data.q0 (render c (selInMarks (p, s))))) :
    (T.base.data.tableScan T.selStart ((true, false) :: actBitsF acts Data.q0
        (render c (selInMarks (p, s))))).2 =
        true :: (render c (stage (p, s) j c.n 0)).flatMap encF ∧
      ∃ fin, DeclRun S st (T.base.data.driver.passSchedule T.selS
          ((true, false) :: actBitsF acts Data.q0 (render c (selInMarks (p, s))))) fin ∧
        ∃ fr : EnabledFrontier S fin, fr.moves = {(pos 31 2 0, T.base.keyHead Key.ALIGN)} := by
  have hsel := select_pass acts c p hp1 hpn s
  rw [hrun] at hsel
  simp only [Option.map_some, Option.isSome_some, if_true] at hsel
  rw [selOutMarks_some (p, s) j c.n, render_eq_rowF] at hsel
  rw [render_eq_rowF] at hcut ⊢
  obtain ⟨hph, hfin⟩ := render_phRun c hc (selInMarks (p, s)) rfl
  exact T.select_word_physical S hS hτ hstock hfor acts _ (rowF_sel c (p, s)) hph hfin _ hsel st
    hcut

end BFSelectTable

end Tile.Section4.Round3.PassDriverSelect

#print axioms Tile.Section4.Round3.PassDriverSelect.Data.selFromCode
#print axioms Tile.Section4.Round3.PassDriverSelect.BFSelectTable.select_code_physical
#print axioms Tile.Section4.Round3.PassDriverSelect.BFSelectTable.select_word_physical
#print axioms Tile.Section4.Round3.PassDriverSelect.BFSelectTable.select_word_halt
#print axioms Tile.Section4.Round3.PassDriverSelect.BFSelectTable.select_stage_physical
