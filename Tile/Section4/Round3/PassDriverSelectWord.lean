/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverSelect
public import Tile.Section4.Round3.CarriedWordSelection

@[expose] public section


/-!
# The physical SELECT pass computes `CarriedWord.selectPass` (ROUND3 6.8; P9)

The SELECT driver steps the effect-aware B2 bit machine one bit per station.
This module shows that, read symbol by symbol, the machine *is* the word-level
SELECT scan `CarriedWord.selectStep`: on the six-bit encoding of `b2.py`
(`enc`), with the act of each symbol supplied as the choice act of its bits,

* the bits the stations write are the encoding of the symbols `selectStep`
  writes, and
* the state at every symbol boundary is the ct (`selCode`, generated) of the
  signature `(B0 seen, in LIVE, next flag first, taken)` of the SELECT state,

and at the terminating `E` the reset key of the reached state is `ALIGN`
exactly when something was taken; otherwise it is not a live key.

`select_table_pass` is the resulting statement for a whole word `body ++ [E]`,
and `select_physical_key` feeds it into `finalExit_eq`: the handoff the
physical pass exposes is the ALIGN head exactly when `selectPass` returns
`ALIGN`, and the last station is not live when `selectPass` returns `HALT`.

## Scope

The machine's alphabet is `b2.py`'s: digits `D`, record headers `B`, segment
headers `SEG`, flags, and `E`, with the working marks that a SELECT input
carries cleared (`B` unstarred and undaggered, flags with EM and T clear).
`b2.py`'s word omits the counter pairs `cnt`, the separators `S` and the probe
bits `P` of a rendered carried word; `selectStep` copies them unchanged, but
the bit machine has no encoding for them, so the theorem is stated on
`b2Word`s (every body symbol in the alphabet).  The composition with the
paper's `SelectionAutomaton.run` (`CarriedWordSelection.select_pass_code`)
therefore goes through the word with those symbols removed; `selectPass_strip`
shows removing them changes neither the key nor the SELECT output on the
remaining symbols.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverSelect

open Tile.ATAM Tile.Geometry Tile.Section4.Round3.PassDriverChoice
open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Paper.SideEncoder (Mark)
open Tile.Section4.Paper.SelectionAutomaton (Act)

/-! ## The encoding -/

/-- The six-bit encoding of `b2.py` (lines 23-29): `p0` structural, `p1p2p3`
kind or flag bits, `p4` mark, `p5` the time-shared `B†`.  Symbols outside the
bit machine's alphabet (`cnt`, `S`, `P`) have no encoding (empty). -/
def enc : Sym → List Bool
  | Sym.D x => [false, true, false, true, x, false]
  | Sym.B star dag => [false, false, true, true, star, dag]
  | Sym.SEG l => [false, true, false, false, l, false]
  | Sym.flag m em t => [true, decide (m ≠ Mark.n), decide (m = Mark.f), em, t, false]
  | Sym.E => [false, false, true, false, false, false]
  | _ => []

/-- The body alphabet of the bit machine, with SELECT's input marks clear. -/
def inB2 : Sym → Bool
  | Sym.D _ => true
  | Sym.B false false => true
  | Sym.SEG _ => true
  | Sym.flag _ false false => true
  | _ => false

/-- The same alphabet as a list. -/
def alphabet : List Sym :=
  [Sym.D false, Sym.D true, Sym.B false false, Sym.SEG false, Sym.SEG true,
    Sym.flag Mark.n false false, Sym.flag Mark.y false false, Sym.flag Mark.f false false]

theorem mem_alphabet {s : Sym} (h : inB2 s = true) : s ∈ alphabet := by
  cases s with
  | D x => cases x <;> simp [alphabet]
  | B st dg => cases st <;> cases dg <;> simp_all [inB2, alphabet]
  | SEG l => cases l <;> simp [alphabet]
  | flag m e t => cases m <;> cases e <;> cases t <;> simp_all [inB2, alphabet]
  | _ => simp [inB2] at h

/-- The choice act of a symbol's bits. -/
def isTake : Act → Bool
  | Act.take => true
  | Act.skip => false

/-! ## Signatures -/

/-- What the bit machine remembers of a SELECT state: `B0` seen, in the LIVE
segment, the next flag is the segment's first, something taken. -/
def sig (q : SState) : Bool × Bool × Bool × Bool := (q.b0, q.live, q.first, q.taken.isSome)

/-- A representative SELECT state of a signature (ordinal `0`). -/
def canon (g : Bool × Bool × Bool × Bool) : SState :=
  ⟨g.1, g.2.1, g.2.2.1, 0, if g.2.2.2 then some 0 else none⟩

/-- **`selectStep` sees a state only through its signature and the current
act**, up to the signature of the result. -/
theorem sig_step (acts : ℕ → Act) (q : SState) (s : Sym) :
    (selectStep acts q s).map (fun r => (r.1, sig r.2)) =
      (selectStep (fun _ => acts q.ord) (canon (sig q)) s).map (fun r => (r.1, sig r.2)) := by
  obtain ⟨b0, live, first, ord, taken⟩ := q
  cases s with
  | flag m e t =>
      cases live
      · cases taken <;> simp [selectStep, sig, canon]
      · cases taken <;> cases m <;> cases h : acts ord <;> simp [selectStep, selMark, sig, canon, h]
  | _ => cases taken <;> simp [selectStep, sig, canon]

/-! ## The table scan with written bits -/

namespace Data

variable (D : Data)

/-- The table run with the written bits. -/
def tableScan : ℕ → List (Bool × Bool) → ℕ × List Bool
  | s, [] => (s, [])
  | s, σ :: w => ((tableScan (D.pick s σ.1 σ.2).2 w).1,
      (D.pick s σ.1 σ.2).1 :: (tableScan (D.pick s σ.1 σ.2).2 w).2)

theorem tableScan_fst : ∀ (s : ℕ) (w : List (Bool × Bool)), (D.tableScan s w).1 = tableRun D s w
  | _, [] => rfl
  | s, σ :: w => tableScan_fst (D.pick s σ.1 σ.2).2 w

theorem tableScan_append : ∀ (s : ℕ) (l1 l2 : List (Bool × Bool)),
    D.tableScan s (l1 ++ l2) =
      ((D.tableScan (D.tableScan s l1).1 l2).1, (D.tableScan s l1).2 ++ (D.tableScan (D.tableScan s l1).1 l2).2)
  | _, [], _ => rfl
  | s, σ :: l1, l2 => by
      simp only [List.cons_append, tableScan]
      rw [tableScan_append]

end Data

/-- A code table: the table state at a symbol boundary, by the signature of the
SELECT state (generated as `selCode`). -/
abbrev CodeTable := List ((Bool × Bool × Bool × Bool) × ℕ)

/-- The ct of a signature. -/
def codeOf (ct : CodeTable) (g : Bool × Bool × Bool × Bool) : Option ℕ :=
  (ct.find? fun x => x.1 == g).map Prod.snd

theorem mem_of_codeOf {ct : CodeTable} {g : Bool × Bool × Bool × Bool} {c : ℕ}
    (h : codeOf ct g = some c) : (g, c) ∈ ct := by
  unfold codeOf at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmem := List.mem_of_find?_eq_some hx
  have heq := List.find?_some hx
  simp only [beq_iff_eq] at heq
  rw [← heq]
  exact hmem

namespace Data

variable (D : Data)

/-- **The symbol check**: from the ct of every signature, every alphabet
symbol under every act that `selectStep` accepts is scanned by the table to the
ct of the next signature, writing the encoding of `selectStep`'s output. -/
def stepCheckB (ct : CodeTable) : Bool :=
  ct.all fun x => alphabet.all fun s => [Act.skip, Act.take].all fun a =>
    match selectStep (fun _ => a) (canon x.1) s with
    | none => true
    | some r => match codeOf ct (sig r.2) with
      | none => false
      | some c' => D.tableScan x.2 ((enc s).map fun b => (b, isTake a)) == (c', enc r.1)

/-- **The end check**: at `E`, under either act, the table writes `E` and
reaches a state whose reset key is ALIGN if something was taken and not live
otherwise. -/
def endCheckB (ct : CodeTable) (kAlign : ℕ) : Bool :=
  ct.all fun x => [false, true].all fun a =>
    (D.tableScan x.2 ((enc Sym.E).map fun b => (b, a))).2 == enc Sym.E &&
    (if x.1.2.2.2 then D.keyOf (D.tableScan x.2 ((enc Sym.E).map fun b => (b, a))).1 == kAlign
      else !(D.liveKeys.contains (D.keyOf (D.tableScan x.2 ((enc Sym.E).map fun b => (b, a))).1)))

/-- **The header check**: the SELECT start state reads the header bit `1`,
writes it, and reaches the ct of the initial SELECT state. -/
def headerCheckB (ct : CodeTable) (start : ℕ) : Bool :=
  (D.pick start true false).1 &&
    codeOf ct (sig ⟨false, false, false, 0, none⟩) == some (D.pick start true false).2

theorem stepCheck_sound {ct : CodeTable} (h : D.stepCheckB ct = true)
    {g : Bool × Bool × Bool × Bool} {c : ℕ} (hc : codeOf ct g = some c) {s : Sym} (hs : inB2 s = true) (a : Act) {s' : Sym}
    {q' : SState} (hstep : selectStep (fun _ => a) (canon g) s = some (s', q')) :
    ∃ c', codeOf ct (sig q') = some c' ∧
      D.tableScan c ((enc s).map fun b => (b, isTake a)) = (c', enc s') := by
  have h1 := List.all_eq_true.mp h _ (mem_of_codeOf hc)
  have h2 := List.all_eq_true.mp h1 s (mem_alphabet hs)
  have h3 := List.all_eq_true.mp h2 a (by cases a <;> simp)
  simp only [hstep] at h3
  cases hq : codeOf ct (sig q') with
  | none => rw [hq] at h3; simp at h3
  | some c' =>
      rw [hq] at h3
      exact ⟨c', rfl, by simpa using h3⟩

end Data

/-! ## The word-level simulation -/

/-- The `(bit, act)` symbols of a word read from the SELECT state `q`: the
encoding of each symbol, all of its bits carrying the act scheduled for the
current ordinal. -/
def actBits (acts : ℕ → Act) : SState → List Sym → List (Bool × Bool)
  | _, [] => []
  | q, s :: w => (enc s).map (fun b => (b, isTake (acts q.ord))) ++
      match selectStep acts q s with
      | some r => actBits acts r.2 w
      | none => []

/-- A body word of the bit machine's alphabet. -/
def b2Word (w : List Sym) : Prop := ∀ s ∈ w, inB2 s = true

namespace Data

variable {D : Data}

/-- **The table scans a body word as `selectStep` does** (symbol by symbol,
from any SELECT state whose signature has a ct). -/
theorem table_body {ct : CodeTable} (h : D.stepCheckB ct = true) (acts : ℕ → Act) :
    ∀ (w : List Sym) (q : SState) (c : ℕ) (out : List Sym) (qf : SState), b2Word w →
      codeOf ct (sig q) = some c → scanO (selectStep acts) q w = some (out, qf) →
      ∃ cf, codeOf ct (sig qf) = some cf ∧
        D.tableScan c (actBits acts q w) = (cf, out.flatMap enc) := by
  intro w
  induction w with
  | nil =>
      intro q c out qf _ hc hscan
      simp only [scanO, Option.some.injEq, Prod.mk.injEq] at hscan
      obtain ⟨rfl, rfl⟩ := hscan
      exact ⟨c, hc, rfl⟩
  | cons s w ih =>
      intro q c out qf hw hc hscan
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
                stepCheck_sound D h hc (hw s (by simp)) (acts q.ord) hr'
              rw [hq''] at hc1
              obtain ⟨cf, hcf, hscanf⟩ := ih q1 c1 o qf'
                (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hc1 hrest
              refine ⟨cf, hcf, ?_⟩
              simp only [actBits, hs]
              rw [D.tableScan_append, hscan1]
              simp only [hscanf, List.flatMap_cons]


/-- `actBits` of a concatenation, once the first part has been scanned. -/
theorem actBits_append (acts : ℕ → Act) :
    ∀ (body : List Sym) (q : SState) (outb : List Sym) (qf : SState),
      scanO (selectStep acts) q body = some (outb, qf) → ∀ l : List Sym,
        actBits acts q (body ++ l) = actBits acts q body ++ actBits acts qf l := by
  intro body
  induction body with
  | nil =>
      intro q outb qf h l
      simp only [scanO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp [actBits]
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
              simp only [List.cons_append, actBits, hs, List.append_assoc]
              rw [ih r.2 t.1 t.2 hr l]

theorem endCheck_sound {ct : CodeTable} {kAlign : ℕ} (h : D.endCheckB ct kAlign = true)
    {g : Bool × Bool × Bool × Bool} {c : ℕ} (hc : codeOf ct g = some c) (a : Bool) :
    (D.tableScan c ((enc Sym.E).map fun b => (b, a))).2 = enc Sym.E ∧
      (g.2.2.2 = true → D.keyOf (D.tableScan c ((enc Sym.E).map fun b => (b, a))).1 = kAlign) ∧
      (g.2.2.2 = false →
        D.keyOf (D.tableScan c ((enc Sym.E).map fun b => (b, a))).1 ∉ D.liveKeys) := by
  have h1 := List.all_eq_true.mp h _ (mem_of_codeOf hc)
  have h2 := List.all_eq_true.mp h1 a (by cases a <;> simp)
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  obtain ⟨hw, hk⟩ := h2
  refine ⟨hw, fun ht => ?_, fun ht => ?_⟩
  · simp only [ht] at hk
    simpa using hk
  · simp only [ht] at hk
    simpa using hk

/-- The initial SELECT state. -/
def q0 : SState := ⟨false, false, false, 0, none⟩

/-- **The table computes the SELECT pass** on a body word followed by `E`:
reading the header bit and the act-carrying encoding of the word from the
start state, the table writes the header bit and the encoding of `selectPass`'s
output, and ends in a state whose reset key is the ALIGN key when
`selectPass` returns `ALIGN`, and not live when it returns `HALT`. -/
theorem select_table_pass {ct : CodeTable} {kAlign start : ℕ}
    (h1 : D.stepCheckB ct = true) (h2 : D.endCheckB ct kAlign = true)
    (h3 : D.headerCheckB ct start = true) (acts : ℕ → Act) (body : List Sym) (hb : b2Word body)
    (out : List Sym) (key : Key) (hsel : selectPass acts (body ++ [Sym.E]) = some (out, key)) :
    (D.tableScan start ((true, false) :: actBits acts q0 (body ++ [Sym.E]))).2 =
        true :: out.flatMap enc ∧
      (key = Key.ALIGN →
        D.keyOf (tableRun D start ((true, false) :: actBits acts q0 (body ++ [Sym.E]))) = kAlign) ∧
      (key = Key.HALT →
        D.keyOf (tableRun D start ((true, false) :: actBits acts q0 (body ++ [Sym.E]))) ∉
          D.liveKeys) := by
  unfold headerCheckB at h3
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  obtain ⟨hwrite, hc0⟩ := h3
  unfold selectPass at hsel
  rw [scanO_append] at hsel
  cases hbody : scanO (selectStep acts) q0 body with
  | none =>
      have hb0 : scanO (selectStep acts) ⟨false, false, false, 0, none⟩ body = none := hbody
      simp [hb0] at hsel
  | some rb =>
      obtain ⟨outb, qf⟩ := rb
      have hbody' : scanO (selectStep acts) ⟨false, false, false, 0, none⟩ body =
          some (outb, qf) := hbody
      rw [hbody'] at hsel
      have hE : scanO (selectStep acts) qf [Sym.E] = some ([Sym.E], qf) := rfl
      simp only [Option.bind_some, hE, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨cf, hcf, hscan⟩ := table_body h1 acts body q0 _ outb qf hb hc0 hbody
      have hbits : actBits acts q0 (body ++ [Sym.E]) =
          actBits acts q0 body ++ (enc Sym.E).map fun b => (b, isTake (acts qf.ord)) := by
        rw [actBits_append acts body q0 outb qf hbody]
        simp [actBits, selectStep]
      obtain ⟨hEw, hEa, hEh⟩ := endCheck_sound h2 hcf (isTake (acts qf.ord))
      have hrun : ∀ l, tableRun D start ((true, false) :: l) =
          (D.tableScan (D.pick start true false).2 l).1 := by
        intro l; rw [D.tableScan_fst]; rfl
      refine ⟨?_, ?_, ?_⟩
      · simp only [tableScan, hwrite, List.cons.injEq, true_and]
        rw [hbits, D.tableScan_append]
        simp only [hscan]
        rw [hEw]
        simp
      · intro hk
        rw [hrun, hbits, D.tableScan_append]
        simp only [hscan]
        apply hEa
        unfold selectKey at hk
        simp only [sig]
        cases htk : qf.taken.isSome
        · simp [htk] at hk
        · rfl
      · intro hk
        rw [hrun, hbits, D.tableScan_append]
        simp only [hscan]
        apply hEh
        unfold selectKey at hk
        simp only [sig]
        cases htk : qf.taken.isSome
        · rfl
        · simp [htk] at hk

end Data

#print axioms Data.select_table_pass

/-! ## The generated machine -/

namespace Generated

/-- The driver symbols of a SELECT word: the header bit, then the act-carrying
encoding of the word. -/
def selWord (acts : ℕ → Act) (body : List Sym) : List (Bool × Bool) :=
  actBits acts Data.q0 (body ++ [Sym.E])

end Generated

end Tile.Section4.Round3.PassDriverSelect
