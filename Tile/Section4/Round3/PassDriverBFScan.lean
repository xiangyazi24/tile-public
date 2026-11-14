/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverSelectWord

@[expose] public section


/-!
# Scans of the whole carried word by the CB/P-wrapped bit machine (R5 §1.1a)

The CB/P adapter (`design-round5/cbp/cbp_driver_table.json`, built from
`design-round5/strip_grammar.py`) is a bit machine that reads the **whole**
carried word `render c mk` — digits, the counter block `CB`, the records, the
probe block `P` — in its physical encoding `encF`, one station per bit.  It
wraps each B2 pass (ALIGN, PACE, …) in a grammar automaton over the
auxiliary symbols: the pass acts only between the separator that ends `CB` and
the separator that starts `P`, and its key at `E` is live only if the grammar
reached its final phase.

This module is the machine-independent part:

* `encF` — the physical encoding: `b2.py` six-bit words for the record symbols,
  `trv.py` `BIT`/`S` words for the counter pairs, separators and probe bits;
* `phStep` — the grammar of `strip_grammar.step` as a phase automaton on
  `Ph = ℕ × ℕ × Bool` (tag, field, seen): `0` the digits, `1` before `CB`, `2`
  inside counter field `f` (`seen` = some bit pair read), `3` the body, `4` the
  probe block (`seen` = some probe bit read), `5` final; `phBad` is the error
  sink;
* `gstep step` — a B2 scan run in parallel with the grammar (the scan copies
  every symbol it does not act on, so the product's output is the scan's);
* `Data.table_pass` — the generic simulation: finitely many kernel checks on a
  code table (table state at each symbol boundary, per product state) give the
  bits the table writes and the reset key it reaches on any admissible word;
* `render_phRun` — **every carried word of the R5 layout is accepted by the
  grammar**: fifteen nonempty counter fields, a nonempty probe block, no `S*`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverSelect

open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Paper.SideEncoder (Mark)

/-! ## The physical encoding of the whole word -/

/-- **The physical encoding of one word symbol** (R5 §1.1a): a counter pair
`cnt b a` is `BIT b · BIT a`, a separator is `S(m)`, a probe bit is `BIT x`
(`trv.py` `BIT(v) = 0000v0`, `S(m) = 0001m0`); the record symbols and `E` keep
their `b2.py` six-bit words `enc`. -/
def encF : Sym → List Bool
  | Sym.cnt b a => [false, false, false, false, b, false, false, false, false, false, a, false]
  | Sym.S st => [false, false, false, true, st, false]
  | Sym.P x => [false, false, false, false, x, false]
  | s => enc s

/-- The driver symbols of one word symbol: its encoding, every bit with act
`false` (the wrapped passes make no choices). -/
def symBitsF (s : Sym) : List (Bool × Bool) := (encF s).map fun b => (b, false)

/-- The driver symbols of a word. -/
def bitsF (w : List Sym) : List (Bool × Bool) := w.flatMap symBitsF

@[simp] theorem bitsF_nil : bitsF [] = [] := rfl

theorem bitsF_cons (s : Sym) (l : List Sym) : bitsF (s :: l) = symBitsF s ++ bitsF l := by
  simp [bitsF]

theorem bitsF_append (l1 l2 : List Sym) : bitsF (l1 ++ l2) = bitsF l1 ++ bitsF l2 := by
  simp [bitsF, List.flatMap_append]

/-- Lookup in a code table. -/
def lookupCode {α : Type} [DecidableEq α] (ct : List (α × ℕ)) (g : α) : Option ℕ :=
  (ct.find? fun x => decide (x.1 = g)).map Prod.snd

theorem mem_of_lookupCode {α : Type} [DecidableEq α] {ct : List (α × ℕ)} {g : α} {c : ℕ}
    (h : lookupCode ct g = some c) : (g, c) ∈ ct := by
  unfold lookupCode at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmem := List.mem_of_find?_eq_some hx
  have heq := List.find?_some hx
  simp only [decide_eq_true_eq] at heq
  rw [← heq]
  exact hmem

/-- Every step of the scan of a word is admissible. -/
def AdmRun {σ : Type} (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool) : σ → List Sym → Prop
  | _, [] => True
  | q, s :: w => adm q s = true ∧ AdmRun step adm (step q s).2 w

/-- A boolean `all` over a list follows from `all` over consecutive chunks of
length `k` (used to split large kernel certificates). -/
theorem all_of_chunks {α : Type} (p : α → Bool) (k : ℕ) :
    ∀ (n : ℕ) (l : List α), l.length ≤ n * k →
      (∀ i < n, ((l.drop (i * k)).take k).all p = true) → l.all p = true := by
  intro n
  induction n with
  | zero =>
      intro l hl _
      have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      subst this; rfl
  | succ n ih =>
      intro l hl h
      rw [← List.take_append_drop k l, List.all_append, Bool.and_eq_true]
      refine ⟨by simpa using h 0 (by omega), ih _ ?_ fun i hi => ?_⟩
      · simp only [List.length_drop]
        have : (n + 1) * k = n * k + k := Nat.succ_mul n k
        omega
      · have := h (i + 1) (by omega)
        rwa [List.drop_drop, show k + i * k = (i + 1) * k by rw [Nat.succ_mul]; omega]

/-! ## The grammar of the wrapper -/

/-- A phase of the wrapper grammar: `(tag, field, seen)`. -/
abbrev Ph := ℕ × ℕ × Bool

/-- The error sink of the grammar. -/
def phBad : Ph := (6, 0, false)

/-- **The wrapper grammar** (`strip_grammar.step`, phases `D`, `CB_SEP`, `CB`,
`BODY`, `TAIL`, `FINAL`): two digits; then `S`; then fifteen counter fields,
each a nonempty run of counter pairs closed by an unmarked `S` (the fifteenth
`S` opens the body); the body (digits, headers, segment headers, flags) up to
the next `S`; a nonempty run of probe bits; `S`; then only `E`.  `E` never
changes the phase; everything else is the error sink. -/
def phStep (p : Ph) : Sym → Ph
  | Sym.E => p
  | Sym.D _ =>
      if p.1 = 0 then (if p.2.1 = 0 then (0, 1, false) else (1, 0, false))
      else if p.1 = 3 then p else phBad
  | Sym.S true => phBad
  | Sym.S false =>
      if p.1 = 1 then (2, 1, false)
      else if p.1 = 2 ∧ p.2.2 = true then
        (if p.2.1 < 15 then (2, p.2.1 + 1, false) else (3, 0, false))
      else if p.1 = 3 then (4, 0, false)
      else if p.1 = 4 ∧ p.2.2 = true then (5, 0, false) else phBad
  | Sym.cnt _ _ => if p.1 = 2 then (2, p.2.1, true) else phBad
  | Sym.P _ => if p.1 = 4 then (4, 0, true) else phBad
  | Sym.B _ _ => if p.1 = 3 then p else phBad
  | Sym.SEG _ => if p.1 = 3 then p else phBad
  | Sym.flag _ _ _ => if p.1 = 3 then p else phBad

/-- The initial phase. -/
def ph0 : Ph := (0, 0, false)

/-- The final phase. -/
def phFin : Ph := (5, 0, false)

/-- The grammar accepts every step of a word (never enters the sink). -/
def PhRun : Ph → List Sym → Prop
  | _, [] => True
  | p, s :: w => phStep p s ≠ phBad ∧ PhRun (phStep p s) w

theorem phRun_append : ∀ (p : Ph) (u v : List Sym),
    PhRun p u → PhRun (u.foldl phStep p) v → PhRun p (u ++ v)
  | _, [], _, _, h => h
  | p, s :: u, v, h1, h2 => ⟨h1.1, phRun_append _ u v h1.2 h2⟩

/-- A B2 scan run in parallel with the wrapper grammar. -/
def gstep {σ : Type} (step : σ → Sym → Sym × σ) (g : Ph × σ) (s : Sym) : Sym × (Ph × σ) :=
  ((step g.2 s).1, (phStep g.1 s, (step g.2 s).2))

/-- A product step is admissible when the grammar accepts it and the scan does. -/
def admG {σ : Type} (adm : σ → Sym → Bool) (g : Ph × σ) (s : Sym) : Bool :=
  !(decide (phStep g.1 s = phBad)) && adm g.2 s

/-- The key of the product at `E`: the scan's key in the final phase, no key
otherwise. -/
def keyG {σ : Type} (key : σ → Key) (g : Ph × σ) : Key :=
  if g.1 = phFin then key g.2 else Key.dormant

theorem scan_gstep {σ : Type} (step : σ → Sym → Sym × σ) :
    ∀ (w : List Sym) (p : Ph) (q : σ),
      scan (gstep step) (p, q) w = ((scan step q w).1, (w.foldl phStep p, (scan step q w).2))
  | [], _, _ => rfl
  | s :: w, p, q => by
      have ih := scan_gstep step w (phStep p s) (step q s).2
      simp only [scan, List.foldl_cons]
      show ((step q s).1 :: (scan (gstep step) (phStep p s, (step q s).2) w).1,
          (scan (gstep step) (phStep p s, (step q s).2) w).2) = _
      rw [ih]

theorem admRun_gstep {σ : Type} (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool) :
    ∀ (w : List Sym) (p : Ph) (q : σ), PhRun p w → AdmRun step adm q w →
      AdmRun (gstep step) (admG adm) (p, q) w
  | [], _, _, _, _ => trivial
  | s :: w, p, q, h1, h2 => by
      refine ⟨?_, admRun_gstep step adm w _ _ h1.2 h2.2⟩
      simp [admG, h1.1, h2.1]

/-! ## The generic simulation of a wrapped scan by the table -/

namespace Data

variable (D : Data)

section Generic

variable {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
  (alpha : List Sym)

/-- The symbol check at one code: every admissible symbol of the alphabet is
scanned to the code of the next state, writing the encoding of the output. -/
def rowCheckB (ct : List (σ × ℕ)) (x : σ × ℕ) : Bool :=
  alpha.all fun s => !adm x.1 s ||
    match lookupCode ct (step x.1 s).2 with
    | none => false
    | some c' => D.tableScan x.2 (symBitsF s) == (c', encF (step x.1 s).1)

/-- **The symbol check** at every code of the table. -/
def scanCheckB (ct : List (σ × ℕ)) : Bool := ct.all (D.rowCheckB step adm alpha ct)

/-- The reset-key id `i` matches the word-level key `k`: the id `kid k` if it
has one, otherwise no live key. -/
def keyOK (kid : Key → Option ℕ) (k : Key) (i : ℕ) : Bool :=
  match kid k with
  | some j => i == j
  | none => !(D.liveKeys.contains i)

/-- **The end check**: from every code, `E` is copied and the reached state's
reset key matches the key the scan names. -/
def endScanCheckB (key : σ → Key) (kid : Key → Option ℕ) (ct : List (σ × ℕ)) : Bool :=
  ct.all fun x => (D.tableScan x.2 (symBitsF Sym.E)).2 == encF Sym.E &&
    D.keyOK kid (key x.1) (D.keyOf (D.tableScan x.2 (symBitsF Sym.E)).1)

/-- **The header check**: the start state reads the header bit `1`, writes it,
and reaches the code of the initial scan state. -/
def headerScanCheckB (ct : List (σ × ℕ)) (start : ℕ) (q0 : σ) : Bool :=
  (D.pick start true false).1 && lookupCode ct q0 == some (D.pick start true false).2

theorem scanCheck_sound {ct : List (σ × ℕ)} (h : D.scanCheckB step adm alpha ct = true)
    {q : σ} {c : ℕ} (hc : lookupCode ct q = some c) {s : Sym} (hs : s ∈ alpha)
    (ha : adm q s = true) :
    ∃ c', lookupCode ct (step q s).2 = some c' ∧
      D.tableScan c (symBitsF s) = (c', encF (step q s).1) := by
  have h1 := List.all_eq_true.mp h _ (mem_of_lookupCode hc)
  have h2 := List.all_eq_true.mp h1 s hs
  simp only [ha, Bool.not_true, Bool.false_or] at h2
  cases hq : lookupCode ct (step q s).2 with
  | none => rw [hq] at h2; simp at h2
  | some c' =>
      rw [hq] at h2
      exact ⟨c', rfl, by simpa using h2⟩

/-- **The table scans an admissible word as the scan does**, from the code of
any state. -/
theorem table_scan {ct : List (σ × ℕ)} (h : D.scanCheckB step adm alpha ct = true) :
    ∀ (w : List Sym) (q : σ) (c : ℕ), (∀ s ∈ w, s ∈ alpha) → AdmRun step adm q w →
      lookupCode ct q = some c →
      ∃ cf, lookupCode ct (scan step q w).2 = some cf ∧
        D.tableScan c (bitsF w) = (cf, (scan step q w).1.flatMap encF) := by
  intro w
  induction w with
  | nil =>
      intro q c _ _ hc
      exact ⟨c, hc, rfl⟩
  | cons s w ih =>
      intro q c hw hadm hc
      obtain ⟨c1, hc1, hs⟩ := D.scanCheck_sound step adm alpha h hc (hw s (by simp)) hadm.1
      obtain ⟨cf, hcf, hrest⟩ :=
        ih (step q s).2 c1 (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hadm.2 hc1
      refine ⟨cf, hcf, ?_⟩
      show D.tableScan c (bitsF (s :: w)) =
        (cf, ((step q s).1 :: (scan step (step q s).2 w).1).flatMap encF)
      rw [bitsF_cons, D.tableScan_append, hs]
      simp only [hrest, List.flatMap_cons]

/-- **The table computes a whole pass**: reading the header bit and the
encoding of an admissible word followed by `E` from the start state, the table
writes the header bit and the encoding of the scan's output, and ends in a
state whose reset key matches the key of the scan's final state. -/
theorem table_pass {ct : List (σ × ℕ)} {key : σ → Key} {kid : Key → Option ℕ} {start : ℕ}
    {q0 : σ} (h1 : D.scanCheckB step adm alpha ct = true)
    (h2 : D.endScanCheckB key kid ct = true) (h3 : D.headerScanCheckB ct start q0 = true)
    (hE : ∀ q, step q Sym.E = (Sym.E, q))
    (body : List Sym) (hb : ∀ s ∈ body, s ∈ alpha) (hadm : AdmRun step adm q0 body) :
    (D.tableScan start ((true, false) :: bitsF (body ++ [Sym.E]))).2 =
        true :: (scan step q0 (body ++ [Sym.E])).1.flatMap encF ∧
      D.keyOK kid (key (scan step q0 (body ++ [Sym.E])).2)
        (D.keyOf (tableRun D start ((true, false) :: bitsF (body ++ [Sym.E])))) = true := by
  unfold headerScanCheckB at h3
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  obtain ⟨hwrite, hc0⟩ := h3
  obtain ⟨cf, hcf, hscan⟩ := D.table_scan step adm alpha h1 body q0 _ hb hadm hc0
  have hscanE : scan step q0 (body ++ [Sym.E]) =
      ((scan step q0 body).1 ++ [Sym.E], (scan step q0 body).2) :=
    scan_append_eq step (q1 := (scan step q0 body).2) rfl (by simp [scan, hE])
  have hend := List.all_eq_true.mp h2 _ (mem_of_lookupCode hcf)
  simp only [Bool.and_eq_true, beq_iff_eq] at hend
  obtain ⟨hEw, hEk⟩ := hend
  have hrun : ∀ l, tableRun D start ((true, false) :: l) =
      (D.tableScan (D.pick start true false).2 l).1 := by
    intro l; rw [D.tableScan_fst]; rfl
  have hbits : bitsF (body ++ [Sym.E]) = bitsF body ++ symBitsF Sym.E := by
    rw [bitsF_append]; simp [bitsF]
  rw [hscanE, hbits]
  refine ⟨?_, ?_⟩
  · simp only [tableScan, hwrite, List.cons.injEq, true_and]
    rw [D.tableScan_append, hscan]
    simp only [hEw, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  · rw [hrun, D.tableScan_append, hscan]
    exact hEk

end Generic

/-- **The table computes a wrapped pass.**  For a B2 scan `step` (which copies
`E`), with the checks made on a code table of the product `gstep step`: on a
word the grammar accepts from `ph0` and reaches the final phase with, whose
symbols are in the alphabet and on which the scan is admissible, the table
writes the header bit and the encoding of the scan's output, and ends in a
state whose reset key matches the scan's own key. -/
theorem wrapped_pass {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ)
    (adm : σ → Sym → Bool) (alpha : List Sym) {ct : List ((Ph × σ) × ℕ)} {key : σ → Key}
    {kid : Key → Option ℕ} {start : ℕ} {q0 : σ}
    (h1 : D.scanCheckB (gstep step) (admG adm) alpha ct = true)
    (h2 : D.endScanCheckB (keyG key) kid ct = true)
    (h3 : D.headerScanCheckB ct start (ph0, q0) = true)
    (hE : ∀ q, step q Sym.E = (Sym.E, q))
    (body : List Sym) (hb : ∀ s ∈ body, s ∈ alpha) (hph : PhRun ph0 body)
    (hfin : body.foldl phStep ph0 = phFin) (hadm : AdmRun step adm q0 body) :
    (D.tableScan start ((true, false) :: bitsF (body ++ [Sym.E]))).2 =
        true :: (scan step q0 (body ++ [Sym.E])).1.flatMap encF ∧
      D.keyOK kid (key (scan step q0 (body ++ [Sym.E])).2)
        (D.keyOf (tableRun D start ((true, false) :: bitsF (body ++ [Sym.E])))) = true := by
  have hE' : ∀ g, gstep step g Sym.E = (Sym.E, g) := by
    intro g; simp [gstep, hE, phStep]
  obtain ⟨hw, hk⟩ := D.table_pass (gstep step) (admG adm) alpha h1 h2 h3 hE' body hb
    (admRun_gstep step adm body ph0 q0 hph hadm)
  rw [scan_gstep] at hw hk
  refine ⟨hw, ?_⟩
  have : (body ++ [Sym.E]).foldl phStep ph0 = phFin := by
    rw [List.foldl_append, hfin]; rfl
  simpa [keyG, this] using hk

/-- **The table computes a wrapped pass from any code**: from the table state
coding a product state `(p, q)`, on a word the grammar accepts from `p` into
its final phase, whose symbols are in the alphabet and on which the scan is
admissible from `q`, followed by `E`, the table writes the encoding of the
scan's output and ends in a state whose reset key matches the scan's key.
(`wrapped_pass` is the case of the initial code after the header bit.) -/
theorem wrapped_from {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ)
    (adm : σ → Sym → Bool) (alpha : List Sym) {ct : List ((Ph × σ) × ℕ)} {key : σ → Key}
    {kid : Key → Option ℕ}
    (h1 : D.scanCheckB (gstep step) (admG adm) alpha ct = true)
    (h2 : D.endScanCheckB (keyG key) kid ct = true)
    (hE : ∀ q, step q Sym.E = (Sym.E, q)) (p : Ph) (q : σ) (c : ℕ)
    (hc : lookupCode ct (p, q) = some c)
    (body : List Sym) (hb : ∀ s ∈ body, s ∈ alpha) (hph : PhRun p body)
    (hfin : body.foldl phStep p = phFin) (hadm : AdmRun step adm q body) :
    (D.tableScan c (bitsF (body ++ [Sym.E]))).2 = (scan step q (body ++ [Sym.E])).1.flatMap encF ∧
      D.keyOK kid (key (scan step q (body ++ [Sym.E])).2)
        (D.keyOf (tableRun D c (bitsF (body ++ [Sym.E])))) = true := by
  obtain ⟨cf, hcf, hscan⟩ := D.table_scan (gstep step) (admG adm) alpha h1 body (p, q) c hb
    (admRun_gstep step adm body p q hph hadm) hc
  rw [scan_gstep, hfin] at hcf hscan
  have hend := List.all_eq_true.mp h2 _ (mem_of_lookupCode hcf)
  simp only [Bool.and_eq_true, beq_iff_eq, keyG, if_pos rfl] at hend
  obtain ⟨hEw, hEk⟩ := hend
  have hscanE : scan step q (body ++ [Sym.E]) =
      ((scan step q body).1 ++ [Sym.E], (scan step q body).2) :=
    scan_append_eq step (q1 := (scan step q body).2) rfl (by simp [scan, hE])
  have hbits : bitsF (body ++ [Sym.E]) = bitsF body ++ symBitsF Sym.E := by
    rw [bitsF_append]; simp [bitsF]
  rw [hscanE, hbits, ← D.tableScan_fst, D.tableScan_append, hscan]
  refine ⟨?_, hEk⟩
  simp only [hEw, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

end Data

/-! ## Every carried word of the R5 layout is accepted by the grammar -/

/-- **The R5 layout of the content**: fifteen counter fields, each nonempty,
and a nonempty probe block (`strip_grammar.step`: the fifteenth `S` of `CB`
opens the body; a field and the probe block must each carry a bit). -/
def Framed (c : Content) : Prop :=
  c.cb.length = 15 ∧ (∀ x ∈ c.cb, x ≠ []) ∧ c.probe ≠ []

/-- The carried word without its final `E`. -/
def rowF (c : Content) (mk : Marks) : List Sym :=
  preSyms c mk ++
    (Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0)) :: recsFrom c mk 1 c.n) ++
      (Sym.S false :: (c.probe.map Sym.P ++ [Sym.S false]))

theorem render_eq_rowF (c : Content) (mk : Marks) : render c mk = rowF c mk ++ [Sym.E] := by
  simp [render, rowF, postSyms]

/-- The phase before counter field `i + 1`. -/
def phI (i : ℕ) : Ph := if i = 0 then (1, 0, false) else (2, i, true)

theorem phRun_const (p : Ph) : ∀ (l : List Sym), (∀ x ∈ l, phStep p x = p) → p ≠ phBad →
    PhRun p l ∧ l.foldl phStep p = p
  | [], _, _ => ⟨trivial, rfl⟩
  | s :: l, h, hp => by
      have hs := h s (by simp)
      have ih := phRun_const p l (fun x hx => h x (List.mem_cons_of_mem _ hx)) hp
      simp only [PhRun, List.foldl_cons, hs]
      exact ⟨⟨hp, ih.1⟩, ih.2⟩

theorem phRun_cnts (f : ℕ) : ∀ (l : List (Bool × Bool)) (seen : Bool), l ≠ [] →
    PhRun (2, f, seen) (l.map fun x => Sym.cnt x.1 x.2) ∧
      (l.map fun x => Sym.cnt x.1 x.2).foldl phStep (2, f, seen) = (2, f, true)
  | [], _, h => absurd rfl h
  | x :: l, seen, _ => by
      have hc := phRun_const (2, f, true) (l.map fun x => Sym.cnt x.1 x.2)
        (fun y hy => by
          obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
          simp [phStep]) (by simp [phBad])
      simp only [List.map_cons, PhRun, List.foldl_cons]
      have : phStep (2, f, seen) (Sym.cnt x.1 x.2) = (2, f, true) := by simp [phStep]
      rw [this]
      exact ⟨⟨by simp [phBad], hc.1⟩, hc.2⟩

theorem phRun_cbSyms : ∀ (cs : List (List (Bool × Bool))) (i : ℕ), (∀ x ∈ cs, x ≠ []) →
    i + cs.length ≤ 15 →
    PhRun (phI i) (cbSyms none i cs) ∧ (cbSyms none i cs).foldl phStep (phI i) = phI (i + cs.length)
  | [], i, _, _ => ⟨trivial, by simp [cbSyms]⟩
  | c :: cs, i, hne, hlen => by
      simp only [List.length_cons] at hlen
      have hS : phStep (phI i) (Sym.S false) = (2, i + 1, false) := by
        unfold phI
        split_ifs with h0
        · subst h0; rfl
        · have : i < 15 := by omega
          simp [phStep, this]
      have h1 := phRun_cnts (i + 1) c false (hne c (by simp))
      have h2 := phRun_cbSyms cs (i + 1) (fun x hx => hne x (List.mem_cons_of_mem _ hx))
        (by omega)
      have hI : phI (i + 1) = (2, i + 1, true) := by simp [phI]
      rw [hI] at h2
      have hd : decide ((none : Option ℕ) = some i) = false := by simp
      simp only [cbSyms, hd, List.cons_append]
      refine ⟨⟨by rw [hS]; simp [phBad], ?_⟩, ?_⟩
      · rw [hS]
        exact phRun_append _ _ _ h1.1 (by rw [h1.2]; exact h2.1)
      · simp only [List.foldl_cons, hS, List.foldl_append, h1.2, h2.2, List.length_cons]
        rw [show i + 1 + cs.length = i + (cs.length + 1) by omega]

/-- Every symbol of the records is a header or a segment symbol. -/
theorem phStep_body_rec (c : Content) (mk : Marks) :
    ∀ x ∈ (Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0)) ::
      recsFrom c mk 1 c.n), phStep (3, 0, false) x = (3, 0, false) := by
  have hrec : ∀ (k r : ℕ), ∀ x ∈ recsFrom c mk r k, phStep (3, 0, false) x = (3, 0, false) := by
    intro k
    induction k with
    | zero => intro r x hx; simp [recsFrom] at hx
    | succ k ih =>
        intro r x hx
        simp only [recsFrom, recSyms, List.mem_append, List.mem_cons] at hx
        rcases hx with (rfl | hx) | hx
        · simp [phStep]
        · have := inSeg_segsOf c _ _ _ r x hx
          cases x <;> simp_all [InSeg, phStep]
        · exact ih (r + 1) x hx
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · simp [phStep]
  · exact hrec _ _ x hx

/-- **Every carried word of the R5 layout is accepted by the wrapper grammar**
and ends in the final phase (for marks without `S*`). -/
theorem render_phRun (c : Content) (hc : Framed c) (mk : Marks) (hs : mk.sstar = none) :
    PhRun ph0 (rowF c mk) ∧ (rowF c mk).foldl phStep ph0 = phFin := by
  obtain ⟨hlen, hne, hpr⟩ := hc
  -- the prefix `D D · CB · S`
  have hD : ∀ a b : Bool, PhRun ph0 [Sym.D a, Sym.D b] ∧
      [Sym.D a, Sym.D b].foldl phStep ph0 = phI 0 := by
    intro a b; refine ⟨⟨by simp [ph0, phStep, phBad], by simp [ph0, phStep, phBad], trivial⟩, ?_⟩
    simp [ph0, phStep, phI]
  have hcb := phRun_cbSyms c.cb 0 hne (by omega)
  rw [hlen, Nat.zero_add] at hcb
  have hS15 : phStep (phI 15) (Sym.S false) = (3, 0, false) := by simp [phI, phStep]
  have hpre : PhRun ph0 (preSyms c mk) ∧ (preSyms c mk).foldl phStep ph0 = (3, 0, false) := by
    simp only [preSyms, hs]
    obtain ⟨h1, h2⟩ := hD c.dig.1 c.dig.2
    refine ⟨phRun_append _ _ _ (phRun_append _ _ _ h1 (by rw [h2]; exact hcb.1)) ?_, ?_⟩
    · rw [List.foldl_append, h2, hcb.2]
      exact ⟨by rw [hS15]; simp [phBad], trivial⟩
    · rw [List.foldl_append, List.foldl_append, h2, hcb.2]
      simpa using hS15
  -- the records
  have hbody := phRun_const (3, 0, false) _ (phStep_body_rec c mk) (by simp [phBad])
  -- the tail `S · P · S`
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hpr
  have hP := phRun_const (4, 0, true) (xs.map Sym.P) (fun y hy => by
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy; simp [phStep]) (by simp [phBad])
  have htail : PhRun (3, 0, false) (Sym.S false :: (c.probe.map Sym.P ++ [Sym.S false])) ∧
      (Sym.S false :: (c.probe.map Sym.P ++ [Sym.S false])).foldl phStep (3, 0, false) =
        phFin := by
    rw [hx]
    have e1 : phStep (3, 0, false) (Sym.S false) = (4, 0, false) := by simp [phStep]
    have e2 : phStep (4, 0, false) (Sym.P x) = (4, 0, true) := by simp [phStep]
    have e3 : phStep (4, 0, true) (Sym.S false) = phFin := by simp [phStep, phFin]
    refine ⟨?_, ?_⟩
    · show PhRun (3, 0, false) (Sym.S false :: (Sym.P x :: (xs.map Sym.P ++ [Sym.S false])))
      refine ⟨by rw [e1]; simp [phBad], ?_⟩
      rw [e1]
      refine ⟨by rw [e2]; simp [phBad], ?_⟩
      rw [e2]
      exact phRun_append _ _ _ hP.1
        (by rw [hP.2]; exact ⟨by rw [e3]; simp [phFin, phBad], trivial⟩)
    · show List.foldl phStep (3, 0, false)
        (Sym.S false :: (Sym.P x :: (xs.map Sym.P ++ [Sym.S false]))) = phFin
      rw [List.foldl_cons, e1, List.foldl_cons, e2, List.foldl_append, hP.2]
      simpa using e3
  unfold rowF
  refine ⟨phRun_append _ _ _ (phRun_append _ _ _ hpre.1 (by rw [hpre.2]; exact hbody.1))
    (by rw [List.foldl_append, hpre.2, hbody.2]; exact htail.1), ?_⟩
  rw [List.foldl_append, List.foldl_append, hpre.2, hbody.2, htail.2]

/-! ## Alphabets -/

/-- The auxiliary symbols the wrapper reads: the four counter pairs, the
unmarked separator and the two probe bits. -/
def auxAlphabet : List Sym :=
  [Sym.cnt false false, Sym.cnt false true, Sym.cnt true false, Sym.cnt true true, Sym.S false,
    Sym.P false, Sym.P true]

/-- All twelve flags. -/
def flagAlphabet : List Sym :=
  [Mark.n, Mark.y, Mark.f].flatMap fun m =>
    [Sym.flag m false false, Sym.flag m false true, Sym.flag m true false, Sym.flag m true true]

theorem flag_mem (m : Mark) (e t : Bool) :
    Sym.flag m e t ∈ flagAlphabet := by
  cases m <;> cases e <;> cases t <;> simp [flagAlphabet]

/-- Membership of every symbol of `rowF` in an alphabet, from membership of the
digits, the auxiliary symbols, the headers the marks draw, and the segment
symbols. -/
theorem rowF_mem (alpha : List Sym) (c : Content) (mk : Marks) (hs : mk.sstar = none)
    (hD : ∀ x, Sym.D x ∈ alpha) (haux : ∀ x ∈ auxAlphabet, x ∈ alpha)
    (hB : ∀ st r, Sym.B st (decide (mk.bdag = some r)) ∈ alpha)
    (hseg : ∀ x, InSeg x → x ∈ alpha) : ∀ x ∈ rowF c mk, x ∈ alpha := by
  have hcb : ∀ (i : ℕ) (cs : List (List (Bool × Bool))), ∀ x ∈ cbSyms none i cs, x ∈ alpha := by
    intro i cs
    induction cs generalizing i with
    | nil => simp [cbSyms]
    | cons c cs ih =>
        intro x hx
        have hd : decide ((none : Option ℕ) = some i) = false := by simp
        simp only [cbSyms, hd, List.mem_cons, List.mem_append, List.mem_map] at hx
        rcases hx with rfl | ⟨y, _, rfl⟩ | hx
        · exact haux _ (by simp [auxAlphabet])
        · exact haux _ (by cases y.1 <;> cases y.2 <;> simp [auxAlphabet])
        · exact ih (i + 1) x hx
  have hrec : ∀ (k r : ℕ), ∀ x ∈ recsFrom c mk r k, x ∈ alpha := by
    intro k
    induction k with
    | zero => intro r x hx; simp [recsFrom] at hx
    | succ k ih =>
        intro r x hx
        simp only [recsFrom, recSyms, List.mem_append, List.mem_cons] at hx
        rcases hx with (rfl | hx) | hx
        · exact hB _ r
        · exact hseg x (inSeg_segsOf c _ _ _ r x hx)
        · exact ih (r + 1) x hx
  intro x hx
  simp only [rowF, preSyms, hs, List.mem_append, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false, or_assoc] at hx
  rcases hx with h | h | h | h | h | h | h | h | h
  all_goals first
    | exact hcb 0 _ x h
    | exact hrec _ _ x h
    | (obtain ⟨y, _, rfl⟩ := h; exact haux _ (by cases y <;> simp [auxAlphabet]))
    | (subst h; first | exact hD _ | exact hB _ 0 | exact haux _ (by simp [auxAlphabet]))

end Tile.Section4.Round3.PassDriverSelect
