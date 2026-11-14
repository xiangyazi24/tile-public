/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Paper.SelectionAutomaton

@[expose] public section


/-!
# Word semantics of the carried-word protocol (ROUND3 §1.6, §6.3, §6.8–6.10; R4 §6.10–6.11)

**Status (design round 4, 2026-09-24).**  `.tilecc/rebuild/R4.md` is the design of record and
supersedes ROUND3 修订 4; the word ABI of ROUND3 §1.6 (修订 4, pre-counter `S*`) is carried over
unchanged.  Two R4 rulings bear on this file:

* **X-5** (R4-4, §6.10, §6.11): OUT_k no longer places `S*`.  Its word action is `LIVE`/`SEG`,
  clearing every working mark (including any `S*`), and the `LIFT`/`HALT` key.  The star on the
  first `S` of `CB_k` and the first DEC/TERM mode are the work of the marking pass `LIFT_1`
  (`lift1Pass`, §7a; reference `tables/design-round4/B/lift.py` `make_step_lift1`).
* **X-2**: "restore is identity" (R4 annex A.4.2) is withdrawn.  The delivered word's working
  counter digits are spent by TRAVEL, DROP (= `TDN_12`, R4-1) copies the word, and the
  restoration `a := b` on all 15 counters is PFX's (= `Q6SER`, R4-2) job (`pfx_pass`).

Round 3 of the design carries one word `R` from block to block and lets every
pass of the R1 station mechanism rewrite it symbol by symbol, left to right.
This file is the **word level** of that protocol (ROUND3.md §10.2 item 1): the
symbols of `R`, the canonical layout of a well-formed word, each pass as a
left-to-right Mealy scan over the symbols, and the arbitrary-`n` theorems about
what the passes do.  Nothing here is geometric: which tiles realise a pass is
the station layer's business.

## The word (ROUND3 §1.6)

```
R = D D · CB · S · B0 · (B ρ_1)…(B ρ_n) · S · P · S · E
```

* `D D` — two digits of the relative turn `k` (`Sym.D`);
* `CB` — the stage counters, each its own `S` followed by a list of
  interleaved `(b, a)` bit pairs (`b` pristine, `a` working; `Sym.cnt`),
  `CB_k = (S c_{k,1})…(S c_{k,5})`; the `S` *before* the current stage's
  counter is `S*` (`Sym.S true`).  This is the pre-counter ABI of ROUND3
  修订 4 (§1.6, §6.12; `TRAVEL/trv.py` `full_word`); before 修订 4 the `S`
  followed its counter;
* `B0` — the dummy record header, then `n` records; the header of record
  `r` carries the marks `B*` and `B†` (`Sym.B star dag`); record `r ≥ 1` is
  tile `r - 1` and consists of four segments `SEG f…f` in the order N, E, S, W;
* a flag is a Figure-13 mark `n`/`y`/`f` (`SideEncoder.Mark`) with the
  working marks EM and T (`Sym.flag m em t`); "takeable" is `m ≠ n`,
  "forced" is `m = f`;
* `P` — the probe counter's pristine bits; `E` — end of word.

The reference model is `.tilecc/rebuild/tables/design-round3/B/b2.py`
(`machine_steps`, lines 41–146), which works on the six-bit encoding of these
symbols (`kind`, lines 28–37).  Correspondence:

| here            | `b2.py`                                   |
|-----------------|-------------------------------------------|
| `selectStep`    | `sel` (41–66), choice = the `acts` schedule |
| `alignStep`     | `al` (68–101)                             |
| `paceStep`      | `pace` (103–124)                          |
| `outStep`       | `out` (126–146); no `S*` (R4 X-5)         |
| `lift1Step`     | `design-round4/B/lift.py` `make_step_lift1` |
| `render`        | `word` (406–415), plus `CB`, `S`, `P`     |
| `stage`         | `invariant` (444–464)                     |

`b2.py` also has error sinks (`"bad"`) for malformed words; the passes here
have none, and every theorem is stated on words of the form `render c mk`.
`b2.py`'s word omits `CB`, the three `S` and `P`; the passes copy those
symbols except OUT (clears `S*`), LIFT_1 (sets `S*`) and PFX (`a := b`, clears
`S*`).  `make_step_lift1` has error sinks too (a second `D`, `k = 2`, an `S*`
already present, a missing `S`); `lift1Step` has none.

## Main results

* `select_pass` — SELECT on a delivered working row is the Figure-13
  selection run `selRun` of the LIVE segment, pushed through the layout;
* `align_one_pass_nonfound`, `align_one_pass_found`, `align_iterate` — the
  ALIGN induction of `the source analysis.md` §1 / `the Round-3 design note` §1,
  for every `n`, every LIVE position `(p, s)` and every `j`;
* `pace_one_pass`, `cursor_invariant`, `exactly_n_succ_passes` — the
  cursor invariant `I(m)` through ALIGN^(j+1) PACE^(n-j), and the pass count
  `n + 1` independent of `j`;
* `out_pass`, `out_exactly_one_live`, `out_halt_iff_all_n` — OUT_k (no `S*`);
* `lift1_pass`, `lift1_count_star` — LIFT_1: `S*` on the first `S` of `CB_k`,
  the first DEC/TERM mode, exactly one `S*`;
* `pfx_pass`, `drop_pass`;
* `carried_word_protocol` — SELECT, then `n + 1` passes, then OUT_k, then
  LIFT_1, composed.

The connection to the paper's selection automaton and side encoder is in
`Tile.Section4.Round3.CarriedWordSelection`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.CarriedWord

open Tile.Section4.Paper
open Tile.Section4.Paper.SideEncoder (Mark)
open Tile.Section4.Paper.SelectionAutomaton (Act)

/-! ## 1. Symbols, keys, layout -/

/-- One symbol of the carried word `R` (ROUND3 §1.6).  The six-bit encoding
of `b2.py` (`p0` structural, `p1p2p3` kind or flag bits, `p4` mark, `p5` the
time-shared `B†`) is layout; here each kind is a constructor. -/
inductive Sym
  /-- a digit of the relative turn `k` -/
  | D (x : Bool)
  /-- one interleaved counter bit pair: `b` pristine, `a` working -/
  | cnt (b a : Bool)
  /-- a separator; `star` is the mark `S*` -/
  | S (star : Bool)
  /-- a record header; `star` is `B*`, `dag` is `B†` -/
  | B (star dag : Bool)
  /-- a segment header; `live` is the mark `LIVE` -/
  | SEG (live : Bool)
  /-- a flag: Figure-13 mark `m`, working marks EM and T -/
  | flag (m : Mark) (em t : Bool)
  /-- a pristine probe-counter bit -/
  | P (x : Bool)
  /-- end of the word -/
  | E
  deriving DecidableEq, Repr

/-- The key a pass exposes at `E`, i.e. the start state of the next pass
(`δ(E) = END(…)` in ROUND3).  `dormant` has no receiver. -/
inductive Key
  | ALIGN
  | PACE
  | OUT
  | LIFT
  | HALT
  | dormant
  deriving DecidableEq, Repr

/-- The static content of a carried word: everything except the working marks.
`tab r s` is the flag list of segment `s` (N, E, S, W = 0, 1, 2, 3) of record
`r`; only `1 ≤ r ≤ n` is ever laid out. -/
structure Content where
  /-- the number of target tiles -/
  n : ℕ
  /-- the two relative-turn digits -/
  dig : Bool × Bool
  /-- the stage counters of `CB`, in word order, as `(b, a)` bit pairs -/
  cb : List (List (Bool × Bool))
  /-- the Figure-13 marks of each segment of each record -/
  tab : ℕ → Fin 4 → List Mark
  /-- the probe counter `P` -/
  probe : List Bool

/-- The working marks of a carried word, by position.  `sstar` counts the
`S` symbols of `CB`; `bstar`, `bdag` are record indices (`0` = `B0`);
`live` is `(record, segment)`; `em`, `t` are ordinals inside the LIVE
segment. -/
structure Marks where
  sstar : Option ℕ
  bstar : Option ℕ
  bdag : Option ℕ
  live : Option (ℕ × Fin 4)
  em : Option ℕ
  t : Option ℕ

/-- The value `k = 2·d₀ + d₁` of the two relative-turn digits. -/
def digVal (dig : Bool × Bool) : ℕ :=
  2 * (if dig.1 then 1 else 0) + (if dig.2 then 1 else 0)

/-- The `CB` block (ROUND3 §1.6, 修订 4, pre-counter ABI):
`CB = (S c_1)(S c_2)…`: counter `i` is its own `S` followed by its bit pairs;
that `S` is starred (`S*`, selecting counter `i`) iff `sstar = some i`.  This
is `trv.py` `full_word` (`.tilecc/rebuild/tables/design-round3/TRAVEL/trv.py`
~401–418: `[S(1 if idx in marks else 0)] + counter_syms(v, v, w)`). -/
def cbSyms (ss : Option ℕ) : ℕ → List (List (Bool × Bool)) → List Sym
  | _, [] => []
  | i, c :: cs =>
      Sym.S (decide (ss = some i)) :: (c.map (fun x => Sym.cnt x.1 x.2) ++ cbSyms ss (i + 1) cs)

/-- The flags of one segment, ordinals starting at `i`; EM and T are drawn
only inside a LIVE segment (`L = true`). -/
def flagSyms (L : Bool) (em t : Option ℕ) : ℕ → List Mark → List Sym
  | _, [] => []
  | i, m :: ms =>
      Sym.flag m (L && decide (em = some i)) (L && decide (t = some i)) ::
        flagSyms L em t (i + 1) ms

/-- One segment `SEG f…f` of record `r`. -/
def segSyms (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ)
    (s : Fin 4) : List Sym :=
  Sym.SEG (decide (live = some (r, s))) ::
    flagSyms (decide (live = some (r, s))) em t 0 (c.tab r s)

/-- The four segments of record `r`, in the order N, E, S, W. -/
def segsOf (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ) :
    List Sym :=
  segSyms c live em t r 0 ++ segSyms c live em t r 1 ++ segSyms c live em t r 2 ++
    segSyms c live em t r 3

/-- Record `r ≥ 1`: its header, then its four segments. -/
def recSyms (c : Content) (mk : Marks) (r : ℕ) : List Sym :=
  Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r)) ::
    segsOf c mk.live mk.em mk.t r

/-- Records `r, r+1, …, r+k-1`. -/
def recsFrom (c : Content) (mk : Marks) : ℕ → ℕ → List Sym
  | _, 0 => []
  | r, k + 1 => recSyms c mk r ++ recsFrom c mk (r + 1) k

/-- The part of the word before `B0`: `D D · CB · S`. -/
def preSyms (c : Content) (mk : Marks) : List Sym :=
  [Sym.D c.dig.1, Sym.D c.dig.2] ++ cbSyms mk.sstar 0 c.cb ++ [Sym.S false]

/-- The part of the word after the last record: `S · P · S · E`. -/
def postSyms (c : Content) : List Sym :=
  Sym.S false :: (c.probe.map Sym.P ++ [Sym.S false, Sym.E])

/-- **The canonical layout of a carried word** (ROUND3 §1.6):
`D D · CB · S · B0 · (B ρ_1)…(B ρ_n) · S · P · S · E`. -/
def render (c : Content) (mk : Marks) : List Sym :=
  preSyms c mk ++
    (Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0)) :: recsFrom c mk 1 c.n) ++
      postSyms c

/-- The well-formedness of the content used by the pass theorems: every
segment of every real record lists all `n` tiles (ROUND3 §1.6, `f_{r,d,1..n}`). -/
def Content.WF (c : Content) : Prop :=
  ∀ r s, 1 ≤ r → r ≤ c.n → (c.tab r s).length = c.n

/-! ## 2. Passes as left-to-right scans -/

/-- A deterministic pass: a Mealy machine read over the word left to right. -/
def scan {σ : Type} (f : σ → Sym → Sym × σ) : σ → List Sym → List Sym × σ
  | q, [] => ([], q)
  | q, s :: l => ((f q s).1 :: (scan f (f q s).2 l).1, (scan f (f q s).2 l).2)

section Scan

variable {σ : Type} (f : σ → Sym → Sym × σ)

@[simp] theorem scan_nil (q : σ) : scan f q [] = ([], q) := rfl

theorem scan_cons_eq {q q1 q2 : σ} {s s' : Sym} {l o : List Sym}
    (h1 : f q s = (s', q1)) (h2 : scan f q1 l = (o, q2)) :
    scan f q (s :: l) = (s' :: o, q2) := by
  simp [scan, h1, h2]

theorem scan_append_eq {q q1 q2 : σ} {l1 l2 o1 o2 : List Sym}
    (h1 : scan f q l1 = (o1, q1)) (h2 : scan f q1 l2 = (o2, q2)) :
    scan f q (l1 ++ l2) = (o1 ++ o2, q2) := by
  induction l1 generalizing q o1 with
  | nil =>
      simp only [scan_nil, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simpa using h2
  | cons s l ih =>
      simp only [scan, Prod.mk.injEq] at h1
      obtain ⟨rfl, h1b⟩ := h1
      have := ih (q := (f q s).2) (o1 := (scan f (f q s).2 l).1)
        (Prod.ext rfl h1b)
      simp [scan, this]

/-- A scan that copies every symbol and keeps its state is the identity. -/
theorem scan_id {q : σ} {l : List Sym} (h : ∀ s ∈ l, f q s = (s, q)) :
    scan f q l = (l, q) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      exact scan_cons_eq f (h s (by simp)) (ih fun x hx => h x (by simp [hx]))

end Scan

/-- Symbols that no pass except OUT, LIFT_1 and PFX ever rewrites. -/
def Plain : Sym → Prop
  | Sym.D _ | Sym.cnt _ _ | Sym.S _ | Sym.P _ | Sym.E => True
  | _ => False

theorem plain_cbSyms (ss : Option ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
    ∀ x ∈ cbSyms ss i cb, Plain x
  | _, [] => by simp [cbSyms]
  | i, c :: cs => by
      intro x hx
      simp only [cbSyms, List.mem_append, List.mem_map, List.mem_cons] at hx
      rcases hx with rfl | ⟨y, _, rfl⟩ | hx
      · trivial
      · trivial
      · exact plain_cbSyms ss (i + 1) cs x hx

theorem plain_preSyms (c : Content) (mk : Marks) : ∀ x ∈ preSyms c mk, Plain x := by
  intro x hx
  simp only [preSyms, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with ((rfl | rfl) | hx) | rfl
  · trivial
  · trivial
  · exact plain_cbSyms _ _ _ x hx
  · trivial

theorem plain_postSyms (c : Content) : ∀ x ∈ postSyms c, Plain x := by
  intro x hx
  simp only [postSyms, List.mem_cons, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false] at hx
  rcases hx with rfl | ⟨y, _, rfl⟩ | rfl | rfl <;> trivial

/-- Symbols inside a record after its header: segment headers and flags. -/
def InSeg : Sym → Prop
  | Sym.SEG _ | Sym.flag _ _ _ => True
  | _ => False

theorem inSeg_flagSyms (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    ∀ x ∈ flagSyms L em t i ms, InSeg x
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by
      intro x hx
      simp only [flagSyms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · trivial
      · exact inSeg_flagSyms L em t (i + 1) ms x hx

theorem inSeg_segsOf (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ) :
    ∀ x ∈ segsOf c live em t r, InSeg x := by
  intro x hx
  simp only [segsOf, segSyms, List.mem_append, List.mem_cons] at hx
  rcases hx with (((rfl | hx) | (rfl | hx)) | (rfl | hx)) | (rfl | hx) <;>
    first | trivial | exact inSeg_flagSyms _ _ _ _ _ x hx

/-! ## 3. The marks along the ALIGN/PACE phase

`cursorMarks lv j bstar bdag em` is a word after SELECT has put T on ordinal
`j` of the LIVE segment `lv`: `S*` is absent (PFX cleared it), and only the
cursors `B*`, `B†`, EM vary. -/

/-- The marks of the ALIGN/PACE phase: LIVE at `lv`, T at ordinal `j`, and the
given cursors. -/
def cursorMarks (lv : ℕ × Fin 4) (j : ℕ) (bstar bdag em : Option ℕ) : Marks :=
  ⟨none, bstar, bdag, some lv, em, some j⟩

/-! ## 4. ALIGN (ROUND3 6.9; `b2.py` `al`)

The pass carries two independent cursors.  At a `B`: a starred header loses
`B*` and the *next* header gains it — unconditionally.  At a flag of the LIVE
segment: the EM flag loses EM; if it is the T flag the pass records FOUND,
otherwise the next flag gains EM.  The key at `E` reads both cursors.
`bst`: 0 seeking `B*`, 1 pending, 2 moved.  `em`: 0 seeking EM, 1 pending,
2 FOUND, 3 moved. -/

/-- The state of an ALIGN pass. -/
structure AState where
  bst : ℕ
  em : ℕ
  live : Bool

/-- One symbol of an ALIGN pass (`b2.py:68-101`, without its error sink). -/
def alignStep (q : AState) : Sym → Sym × AState
  | Sym.B star dag =>
      if star then (Sym.B false dag, ⟨1, q.em, false⟩)
      else if q.bst = 1 then (Sym.B true dag, ⟨2, q.em, false⟩)
      else (Sym.B false dag, ⟨q.bst, q.em, false⟩)
  | Sym.SEG l => (Sym.SEG l, ⟨q.bst, q.em, l⟩)
  | Sym.flag m e t =>
      if q.live then
        if e then (Sym.flag m false t, ⟨q.bst, if t then 2 else 1, q.live⟩)
        else if q.em = 1 then (Sym.flag m true t, ⟨q.bst, 3, q.live⟩)
        else (Sym.flag m e t, q)
      else (Sym.flag m e t, q)
  | s => (s, q)

/-- The key of an ALIGN pass at `E` (`b2.py:94-100`): both cursors moved →
`ALIGN`; `B*` moved and FOUND → `PACE`. -/
def alignKey (q : AState) : Key :=
  if q.bst = 2 ∧ q.em = 2 then Key.PACE
  else if q.bst = 2 ∧ q.em = 3 then Key.ALIGN else Key.dormant

/-- One ALIGN pass: the rewritten word and the key it exposes. -/
def alignPass (w : List Sym) : List Sym × Key :=
  ((scan alignStep ⟨0, 0, false⟩ w).1, alignKey (scan alignStep ⟨0, 0, false⟩ w).2)

theorem alignStep_plain (q : AState) (s : Sym) (hs : Plain s) : alignStep q s = (s, q) := by
  cases s <;> simp_all [Plain, alignStep]

/-- The `B*` phase before record `r` when `B*` starts on record `m`. -/
def bph (m r : ℕ) : ℕ := if r ≤ m then 0 else if r = m + 1 then 1 else 2

/-- The EM phase before ordinal `i` of the LIVE segment when EM starts on
ordinal `m` and T is on ordinal `j`. -/
def emph (m j i : ℕ) : ℕ := if i ≤ m then 0 else if m = j then 2 else if i = m + 1 then 1 else 3

/-- Where EM goes: the next ordinal, or nowhere on FOUND. -/
def emNext (m j : ℕ) : Option ℕ := if m < j then some (m + 1) else none

theorem align_B (m r e : ℕ) (l dag : Bool) :
    alignStep ⟨bph m r, e, l⟩ (Sym.B (decide (some m = some r)) dag) =
      (Sym.B (decide (some (m + 1) = some r)) dag, ⟨bph m (r + 1), e, false⟩) := by
  simp only [alignStep, Option.some.injEq]
  unfold bph
  by_cases h4 : r ≤ m
  · by_cases h1 : m = r
    · subst h1; simp
    · simp [h1, h4, show ¬ m + 1 = r by omega, show r + 1 ≤ m by omega]
  · by_cases h2 : r = m + 1
    · subst h2; simp; omega
    · simp [show ¬ m = r by omega, show ¬ m + 1 = r by omega, h4, h2,
        show ¬ r + 1 ≤ m by omega, show ¬ r = m by omega]

theorem align_flags_live (b m j : ℕ) (hmj : m ≤ j) : ∀ (i : ℕ) (ms : List Mark),
    scan alignStep ⟨b, emph m j i, true⟩ (flagSyms true (some m) (some j) i ms) =
      (flagSyms true (emNext m j) (some j) i ms, ⟨b, emph m j (i + ms.length), true⟩)
  | i, [] => by simp [flagSyms]
  | i, x :: ms => by
      have ih := align_flags_live b m j hmj (i + 1) ms
      simp only [flagSyms]
      refine scan_cons_eq alignStep (q1 := ⟨b, emph m j (i + 1), true⟩) ?_ ?_
      · simp only [alignStep, Bool.true_and, Option.some.injEq, if_true]
        unfold emph emNext
        rcases lt_trichotomy i m with h | h | h
        · simp [show ¬ m = i by omega, show ¬ j = i by omega, show i ≤ m by omega] <;> omega
        · subst h
          by_cases hj : i = j
          · subst hj; simp <;> omega
          · simp [hj, show i < j by omega, Ne.symm hj] <;> omega
        · by_cases hi : i = m + 1
          · subst hi
            by_cases hj : m = j
            · subst hj; simp <;> omega
            · simp [hj, show m < j by omega] <;> omega
          · simp [show ¬ m = i by omega, show ¬ i ≤ m by omega, show ¬ i + 1 ≤ m by omega, hi]
            by_cases hj : m = j <;> simp [hj] <;> omega
      · rw [ih, show i + 1 + ms.length = i + (x :: ms).length by simp; omega]

theorem align_flags_dead (q : AState) (hq : q.live = false) (em t em' t' : Option ℕ) :
    ∀ (i : ℕ) (ms : List Mark),
      scan alignStep q (flagSyms false em t i ms) = (flagSyms false em' t' i ms, q)
  | i, [] => by simp [flagSyms]
  | i, x :: ms => by
      simp only [flagSyms]
      refine scan_cons_eq alignStep (q1 := q) ?_ (align_flags_dead q hq em t em' t' (i + 1) ms)
      simp [alignStep, hq]

theorem align_seg_dead (c : Content) (live : Option (ℕ × Fin 4)) (em t em' t' : Option ℕ)
    (r : ℕ) (s : Fin 4) (b e : ℕ) (l : Bool) (h : live ≠ some (r, s)) :
    scan alignStep ⟨b, e, l⟩ (segSyms c live em t r s) =
      (segSyms c live em' t' r s, ⟨b, e, false⟩) := by
  have hd : decide (live = some (r, s)) = false := by simp [h]
  simp only [segSyms, hd]
  exact scan_cons_eq alignStep (q1 := ⟨b, e, false⟩) (by simp [alignStep])
    (align_flags_dead _ rfl _ _ _ _ 0 _)

theorem align_seg_live (c : Content) (r : ℕ) (s : Fin 4) (m j : ℕ) (hmj : m ≤ j) (b : ℕ)
    (l : Bool) :
    scan alignStep ⟨b, 0, l⟩ (segSyms c (some (r, s)) (some m) (some j) r s) =
      (segSyms c (some (r, s)) (emNext m j) (some j) r s,
        ⟨b, emph m j (c.tab r s).length, true⟩) := by
  simp only [segSyms, decide_true]
  refine scan_cons_eq alignStep (q1 := ⟨b, emph m j 0, true⟩) ?_ ?_
  · simp [alignStep, emph]
  · rw [align_flags_live b m j hmj 0, Nat.zero_add]

theorem align_segs_dead (c : Content) (live : Option (ℕ × Fin 4)) (em t em' t' : Option ℕ)
    (r : ℕ) (b e : ℕ) (l : Bool) (h : ∀ s, live ≠ some (r, s)) :
    scan alignStep ⟨b, e, l⟩ (segsOf c live em t r) =
      (segsOf c live em' t' r, ⟨b, e, false⟩) := by
  unfold segsOf
  have H := fun (s' : Fin 4) (l : Bool) => align_seg_dead c live em t em' t' r s' b e l (h s')
  exact scan_append_eq _ (scan_append_eq _ (scan_append_eq _ (H 0 l) (H 1 false)) (H 2 false))
    (H 3 false)

theorem align_segs_live (c : Content) (r : ℕ) (s : Fin 4) (m j : ℕ) (hmj : m ≤ j) (b : ℕ)
    (l : Bool) : ∃ l' : Bool,
    scan alignStep ⟨b, 0, l⟩ (segsOf c (some (r, s)) (some m) (some j) r) =
      (segsOf c (some (r, s)) (emNext m j) (some j) r,
        ⟨b, emph m j (c.tab r s).length, l'⟩) := by
  unfold segsOf
  have hne : ∀ s' : Fin 4, s' ≠ s → (some (r, s) : Option (ℕ × Fin 4)) ≠ some (r, s') := by
    intro s' h1 h2
    exact h1 (by simp at h2; exact h2.symm)
  have D := fun (s' : Fin 4) (hs : s' ≠ s) (e : ℕ) (l : Bool) =>
    align_seg_dead c (some (r, s)) (some m) (some j) (emNext m j) (some j) r s' b e l (hne s' hs)
  have L := align_seg_live c r s m j hmj b
  fin_cases s
  · exact ⟨false, scan_append_eq _ (scan_append_eq _ (scan_append_eq _ (L l)
      (D 1 (by decide) _ _)) (D 2 (by decide) _ _)) (D 3 (by decide) _ _)⟩
  · exact ⟨false, scan_append_eq _ (scan_append_eq _ (scan_append_eq _
      (D 0 (by decide) _ _) (L false)) (D 2 (by decide) _ _)) (D 3 (by decide) _ _)⟩
  · exact ⟨false, scan_append_eq _ (scan_append_eq _ (scan_append_eq _
      (D 0 (by decide) _ _) (D 1 (by decide) _ _)) (L false)) (D 3 (by decide) _ _)⟩
  · exact ⟨true, scan_append_eq _ (scan_append_eq _ (scan_append_eq _
      (D 0 (by decide) _ _) (D 1 (by decide) _ _)) (D 2 (by decide) _ _)) (L false)⟩

/-- The EM phase before record `r`: nothing seen before the LIVE record `p`,
the end-of-segment phase after it. -/
def emR (p len m j r : ℕ) : ℕ := if r ≤ p then 0 else emph m j len

theorem align_rec (c : Content) (p : ℕ) (s : Fin 4) (m j : ℕ) (hmj : m ≤ j) (r : ℕ)
    (l : Bool) : ∃ l' : Bool,
    scan alignStep ⟨bph m r, emR p (c.tab p s).length m j r, l⟩
        (recSyms c (cursorMarks (p, s) j (some m) none (some m)) r) =
      (recSyms c (cursorMarks (p, s) j (some (m + 1)) none (emNext m j)) r,
        ⟨bph m (r + 1), emR p (c.tab p s).length m j (r + 1), l'⟩) := by
  simp only [recSyms, cursorMarks]
  by_cases hr : r = p
  · subst hr
    have h0 : emR r (c.tab r s).length m j r = 0 := by simp [emR]
    have h1 : emR r (c.tab r s).length m j (r + 1) = emph m j (c.tab r s).length := by
      simp [emR]
    rw [h0, h1]
    obtain ⟨l', hl'⟩ := align_segs_live c r s m j hmj (bph m (r + 1)) false
    exact ⟨l', scan_cons_eq alignStep (align_B m r 0 l _) hl'⟩
  · have he : emR p (c.tab p s).length m j (r + 1) = emR p (c.tab p s).length m j r := by
      unfold emR
      by_cases h : r < p
      · simp [show r + 1 ≤ p by omega, show r ≤ p by omega]
      · simp [show ¬ r + 1 ≤ p by omega, show ¬ r ≤ p by omega]
    rw [he]
    refine ⟨false, scan_cons_eq alignStep (align_B m r _ l _) ?_⟩
    refine align_segs_dead c _ _ _ _ _ r _ _ false ?_
    intro s' h
    simp at h
    exact hr h.1.symm

theorem align_recs (c : Content) (p : ℕ) (s : Fin 4) (m j : ℕ) (hmj : m ≤ j) :
    ∀ (k r : ℕ) (l : Bool), ∃ l' : Bool,
    scan alignStep ⟨bph m r, emR p (c.tab p s).length m j r, l⟩
        (recsFrom c (cursorMarks (p, s) j (some m) none (some m)) r k) =
      (recsFrom c (cursorMarks (p, s) j (some (m + 1)) none (emNext m j)) r k,
        ⟨bph m (r + k), emR p (c.tab p s).length m j (r + k), l'⟩)
  | 0, r, l => ⟨l, by simp [recsFrom]⟩
  | k + 1, r, l => by
      obtain ⟨l1, h1⟩ := align_rec c p s m j hmj r l
      obtain ⟨l2, h2⟩ := align_recs c p s m j hmj k (r + 1) l1
      refine ⟨l2, ?_⟩
      simp only [recsFrom]
      rw [show r + (k + 1) = r + 1 + k by omega]
      exact scan_append_eq _ h1 h2

/-- **One ALIGN pass, both cases.**  On a word with LIVE at `(p, s)`, T on
ordinal `j`, and both cursors on `m ≤ j` (`B*` on record `m`, EM on ordinal
`m`), one ALIGN pass moves `B*` to record `m + 1` and either moves EM to
ordinal `m + 1` (key `ALIGN`, `m < j`) or clears it on FOUND (key `PACE`,
`m = j`).  Nothing else in the word changes.  The position of the LIVE record
`p` relative to record `m + 1` does not enter: the two cursors are updated at
disjoint symbol kinds and only the key reads both. -/
theorem align_one_pass (c : Content) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ c.n)
    (s : Fin 4) (m j : ℕ) (hmj : m ≤ j) (hj : j < c.n) :
    alignPass (render c (cursorMarks (p, s) j (some m) none (some m))) =
      (render c (cursorMarks (p, s) j (some (m + 1)) none (emNext m j)),
        if m < j then Key.ALIGN else Key.PACE) := by
  have hlen : (c.tab p s).length = c.n := hwf p s hp1 hpn
  have hpre := scan_id alignStep (q := ⟨bph m 0, emR p (c.tab p s).length m j 0, false⟩)
    (l := preSyms c (cursorMarks (p, s) j (some m) none (some m)))
    (fun x hx => alignStep_plain _ x (plain_preSyms _ _ x hx))
  have hB0 := align_B m 0 (emR p (c.tab p s).length m j 0) false
    (decide ((none : Option ℕ) = some 0))
  obtain ⟨l', hrecs⟩ := align_recs c p s m j hmj c.n 1 false
  have he1 : emR p (c.tab p s).length m j 1 = emR p (c.tab p s).length m j 0 := by
    simp [emR, hp1]
  rw [he1] at hrecs
  simp only [Nat.zero_add] at hB0
  have hpost := scan_id alignStep
    (q := ⟨bph m (1 + c.n), emR p (c.tab p s).length m j (1 + c.n), l'⟩)
    (l := postSyms c) (fun x hx => alignStep_plain _ x (plain_postSyms _ x hx))
  have hall := scan_append_eq _ (scan_append_eq _ hpre (scan_cons_eq _ hB0 hrecs)) hpost
  have hq0 : (⟨bph m 0, emR p (c.tab p s).length m j 0, false⟩ : AState) = ⟨0, 0, false⟩ := by
    simp [bph, emR]
  rw [hq0] at hall
  have hall' : scan alignStep ⟨0, 0, false⟩ (render c (cursorMarks (p, s) j (some m) none (some m))) =
      (render c (cursorMarks (p, s) j (some (m + 1)) none (emNext m j)),
        ⟨bph m (1 + c.n), emR p (c.tab p s).length m j (1 + c.n), l'⟩) := hall
  simp only [alignPass, hall', Prod.mk.injEq, true_and]
  unfold alignKey bph emR emph
  rw [hlen]
  by_cases h : m < j
  · simp [show ¬ 1 + c.n ≤ m by omega, show ¬ 1 + c.n = m + 1 by omega,
      show ¬ 1 + c.n ≤ p by omega, show ¬ c.n ≤ m by omega, show ¬ m = j by omega,
      show ¬ c.n = m + 1 by omega, h]
  · have : m = j := by omega
    subst this
    simp [show ¬ 1 + c.n ≤ m by omega, show ¬ 1 + c.n = m + 1 by omega,
      show ¬ 1 + c.n ≤ p by omega, show ¬ c.n ≤ m by omega]

/-- `align_one_pass`, case `m < j`: both cursors advance and the key is
`ALIGN` (`the source analysis.md`, "align_one_pass_nonfound"). -/
theorem align_one_pass_nonfound (c : Content) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p)
    (hpn : p ≤ c.n) (s : Fin 4) (m j : ℕ) (hmj : m < j) (hj : j < c.n) :
    alignPass (render c (cursorMarks (p, s) j (some m) none (some m))) =
      (render c (cursorMarks (p, s) j (some (m + 1)) none (some (m + 1))), Key.ALIGN) := by
  rw [align_one_pass c hwf p hp1 hpn s m j hmj.le hj]
  simp [emNext, hmj]

/-- `align_one_pass`, case `m = j` (FOUND): `B*` lands on record `j + 1`, the
record of tile `j`; EM is gone; the key is `PACE`
(`the source analysis.md`, "align_one_pass_found"; `PACE` replaces v0's `OUT` after the
B† revision, ROUND3 6.9). -/
theorem align_one_pass_found (c : Content) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p)
    (hpn : p ≤ c.n) (s : Fin 4) (j : ℕ) (hj : j < c.n) :
    alignPass (render c (cursorMarks (p, s) j (some j) none (some j))) =
      (render c (cursorMarks (p, s) j (some (j + 1)) none none), Key.PACE) := by
  rw [align_one_pass c hwf p hp1 hpn s j j le_rfl hj]
  simp [emNext]

/-- The word produced by an ALIGN pass. -/
def alignW (w : List Sym) : List Sym := (alignPass w).1

/-- **ALIGN iterated** (`the source analysis.md`, "align_iterate"; induction on `m`).
Starting from SELECT's output — `B*` on `B0`, EM on ordinal 0, T on ordinal
`j` — after `m ≤ j` ALIGN passes both cursors sit on `m` and each of those
passes exposed `ALIGN`; the `(j+1)`-st pass is FOUND: `B*` on record `j + 1`,
no EM, key `PACE`.  So there are exactly `j + 1` ALIGN passes, for every
`n`, every LIVE position and every `j < n`. -/
theorem align_iterate (c : Content) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ c.n)
    (s : Fin 4) (j : ℕ) (hj : j < c.n) :
    (∀ m, m ≤ j → alignW^[m] (render c (cursorMarks (p, s) j (some 0) none (some 0))) =
        render c (cursorMarks (p, s) j (some m) none (some m))) ∧
    (∀ m, m < j → (alignPass (render c (cursorMarks (p, s) j (some m) none (some m)))).2 =
        Key.ALIGN) ∧
    alignPass (alignW^[j] (render c (cursorMarks (p, s) j (some 0) none (some 0)))) =
      (render c (cursorMarks (p, s) j (some (j + 1)) none none), Key.PACE) := by
  have hit : ∀ m, m ≤ j → alignW^[m] (render c (cursorMarks (p, s) j (some 0) none (some 0))) =
      render c (cursorMarks (p, s) j (some m) none (some m)) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
        intro hm
        rw [Function.iterate_succ_apply', ih (by omega), alignW,
          align_one_pass_nonfound c hwf p hp1 hpn s m j (by omega) hj]
  refine ⟨hit, fun m hm => ?_, ?_⟩
  · rw [align_one_pass_nonfound c hwf p hp1 hpn s m j hm hj]
  · rw [hit j le_rfl, align_one_pass_found c hwf p hp1 hpn s j hj]

/-! ## 5. PACE (ROUND3 6.9; `b2.py` `pace`)

After FOUND the walker `B*` keeps moving one record per pass.  The first PACE
pass turns the header it leaves (record `j + 1`) into the permanent mark `B†`;
later passes see that `B†` earlier in the row and leave the header they
leave unmarked.  A pass whose walker finds no next `B` before `E` exposes
`OUT`.  `ds`: a `B†` has been seen (or just written); `wk`: 0 seeking `B*`,
1 pending, 2 placed. -/

/-- The state of a PACE pass. -/
structure PState where
  ds : Bool
  wk : ℕ

/-- One symbol of a PACE pass (`b2.py:103-124`, without its error sink). -/
def paceStep (q : PState) : Sym → Sym × PState
  | Sym.B star dag =>
      if star then (Sym.B false (if q.ds then dag else true), ⟨true, 1⟩)
      else if q.wk = 1 then (Sym.B true dag, ⟨q.ds || dag, 2⟩)
      else (Sym.B false dag, ⟨q.ds || dag, q.wk⟩)
  | s => (s, q)

/-- The key of a PACE pass: walker still pending at `E` ("no next `B`") →
`OUT`; walker placed → `PACE`. -/
def paceKey (q : PState) : Key :=
  if q.wk = 1 then Key.OUT else if q.wk = 2 then Key.PACE else Key.dormant

/-- One PACE pass. -/
def pacePass (w : List Sym) : List Sym × Key :=
  ((scan paceStep ⟨false, 0⟩ w).1, paceKey (scan paceStep ⟨false, 0⟩ w).2)

theorem paceStep_plain (q : PState) (s : Sym) (hs : Plain s) : paceStep q s = (s, q) := by
  cases s <;> simp_all [Plain, paceStep]

theorem paceStep_inSeg (q : PState) (s : Sym) (hs : InSeg s) : paceStep q s = (s, q) := by
  cases s <;> simp_all [InSeg, paceStep]

theorem pace_B (a w r : ℕ) (haw : a ≤ w) :
    paceStep ⟨decide (a < r), bph w r⟩
        (Sym.B (decide (some w = some r)) (decide ((if w = a then none else some a) = some r))) =
      (Sym.B (decide (some (w + 1) = some r)) (decide (some a = some r)),
        ⟨decide (a < r + 1), bph w (r + 1)⟩) := by
  simp only [paceStep, Option.some.injEq]
  unfold bph
  by_cases hwa : w = a
  · subst hwa
    rcases lt_trichotomy r w with h | h | h
    · simp [show ¬ w = r by omega, show r ≤ w by omega, show ¬ w < r by omega,
        show r + 1 ≤ w by omega, show ¬ w + 1 = r by omega, show ¬ w = r by omega]
    · subst h; simp
    · by_cases h2 : r = w + 1
      · subst h2; simp <;> omega
      · simp [show ¬ w = r by omega, show ¬ r ≤ w by omega, h2, show w < r by omega,
          show ¬ w + 1 = r by omega, show ¬ r + 1 ≤ w by omega, show ¬ r + 1 = w + 1 by omega] <;> omega
  · have hlt : a < w := by omega
    rcases lt_trichotomy r w with h | h | h
    · simp [hwa, show ¬ w = r by omega, show r ≤ w by omega, show r + 1 ≤ w by omega,
        show ¬ w + 1 = r by omega]
      by_cases har : a = r
      · subst har; simp
      · simp [har]; omega
    · subst h; simp [hwa, hlt, show ¬ a = r by omega] <;> omega
    · by_cases h2 : r = w + 1
      · subst h2; simp [hwa, show ¬ a = w + 1 by omega, show a < w + 1 by omega] <;> omega
      · simp [hwa, show ¬ w = r by omega, show ¬ r ≤ w by omega, h2, show a < r by omega,
          show ¬ a = r by omega, show ¬ w + 1 = r by omega, show ¬ r + 1 ≤ w by omega,
          show ¬ r + 1 = w + 1 by omega] <;> omega

theorem pace_rec (c : Content) (lv : ℕ × Fin 4) (j a w : ℕ) (haw : a ≤ w) (r : ℕ) :
    scan paceStep ⟨decide (a < r), bph w r⟩
        (recSyms c (cursorMarks lv j (some w) (if w = a then none else some a) none) r) =
      (recSyms c (cursorMarks lv j (some (w + 1)) (some a) none) r,
        ⟨decide (a < r + 1), bph w (r + 1)⟩) := by
  simp only [recSyms, cursorMarks]
  exact scan_cons_eq paceStep (pace_B a w r haw)
    (scan_id paceStep fun x hx => paceStep_inSeg _ x (inSeg_segsOf _ _ _ _ _ x hx))

theorem pace_recs (c : Content) (lv : ℕ × Fin 4) (j a w : ℕ) (haw : a ≤ w) :
    ∀ (k r : ℕ),
    scan paceStep ⟨decide (a < r), bph w r⟩
        (recsFrom c (cursorMarks lv j (some w) (if w = a then none else some a) none) r k) =
      (recsFrom c (cursorMarks lv j (some (w + 1)) (some a) none) r k,
        ⟨decide (a < r + k), bph w (r + k)⟩)
  | 0, r => by simp [recsFrom]
  | k + 1, r => by
      simp only [recsFrom]
      rw [show r + (k + 1) = r + 1 + k by omega]
      exact scan_append_eq _ (pace_rec c lv j a w haw r) (pace_recs c lv j a w haw k (r + 1))

/-- A `B*` beyond the last record is no mark at all: the layout draws headers
`0 … n` only. -/
theorem recsFrom_bstar_beyond (c : Content) (mk : Marks) (b b' : Option ℕ)
    (h : ∀ r, r ≤ c.n → (b = some r ↔ b' = some r)) :
    ∀ (k r : ℕ), r + k ≤ c.n + 1 →
      recsFrom c { mk with bstar := b } r k = recsFrom c { mk with bstar := b' } r k
  | 0, r, _ => rfl
  | k + 1, r, hk => by
      simp only [recsFrom, recSyms]
      rw [recsFrom_bstar_beyond c mk b b' h k (r + 1) (by omega)]
      simp [h r (by omega)]

theorem render_bstar_beyond (c : Content) (mk : Marks) (b b' : Option ℕ)
    (h : ∀ r, r ≤ c.n → (b = some r ↔ b' = some r)) :
    render c { mk with bstar := b } = render c { mk with bstar := b' } := by
  simp only [render, preSyms]
  rw [recsFrom_bstar_beyond c mk b b' h c.n 1 (by omega)]
  simp [h 0 (by omega)]

/-- **One PACE pass.**  With `B†` due at record `a ≥ 1` (already there unless
this is the first PACE pass, `w = a`) and the walker `B*` on record
`w ≥ a`, one PACE pass leaves `B†` on record `a` exactly, moves `B*` to record
`w + 1` if there is one (key `PACE`), and otherwise removes it (key `OUT`,
the "no next `B`" test).  Flags, LIVE and T are copied. -/
theorem pace_one_pass (c : Content) (lv : ℕ × Fin 4) (j a w : ℕ) (haw : a ≤ w)
    (hw : w ≤ c.n) :
    pacePass (render c (cursorMarks lv j (some w) (if w = a then none else some a) none)) =
      (render c (cursorMarks lv j (if w < c.n then some (w + 1) else none) (some a) none),
        if w < c.n then Key.PACE else Key.OUT) := by
  have hpre := scan_id paceStep (q := ⟨decide (a < 0), bph w 0⟩)
    (l := preSyms c (cursorMarks lv j (some w) (if w = a then none else some a) none))
    (fun x hx => paceStep_plain _ x (plain_preSyms _ _ x hx))
  have hB0 := pace_B a w 0 haw
  have hrecs := pace_recs c lv j a w haw c.n 1
  simp only [Nat.zero_add] at hB0
  have hpost := scan_id paceStep (q := ⟨decide (a < 1 + c.n), bph w (1 + c.n)⟩)
    (l := postSyms c) (fun x hx => paceStep_plain _ x (plain_postSyms _ x hx))
  have hall := scan_append_eq _ (scan_append_eq _ hpre (scan_cons_eq _ hB0 hrecs)) hpost
  have hq0 : (⟨decide (a < 0), bph w 0⟩ : PState) = ⟨false, 0⟩ := by simp [bph]
  rw [hq0] at hall
  have hall' : scan paceStep ⟨false, 0⟩
      (render c (cursorMarks lv j (some w) (if w = a then none else some a) none)) =
      (render c (cursorMarks lv j (some (w + 1)) (some a) none),
        ⟨decide (a < 1 + c.n), bph w (1 + c.n)⟩) := hall
  simp only [pacePass, hall', Prod.mk.injEq]
  constructor
  · by_cases hwn : w < c.n
    · simp [hwn]
    · rw [if_neg hwn]
      exact render_bstar_beyond c (cursorMarks lv j none (some a) none) (some (w + 1)) none
        (fun r hr => by simp; omega)
  · unfold paceKey bph
    by_cases hwn : w < c.n
    · simp [hwn, show ¬ 1 + c.n ≤ w by omega, show ¬ 1 + c.n = w + 1 by omega]
    · simp [hwn, show ¬ 1 + c.n ≤ w by omega, show 1 + c.n = w + 1 by omega]

/-! ## 6. ALIGN^(j+1) · PACE^(n−j): the cursor invariant and the pass count -/

/-- The marks after SELECT and `i` further passes (`b2.py` `invariant`,
`the Round-3 design note` §1 `I(m)` extended through PACE):
for `i ≤ j` both cursors on `i`; for `i = j + 1 + q` the `B†` on record
`j + 1` (from the first PACE pass on, i.e. `q ≥ 1`) and the walker on record
`i` while `i ≤ n`. -/
def stage (lv : ℕ × Fin 4) (j n i : ℕ) : Marks :=
  if i ≤ j then cursorMarks lv j (some i) none (some i)
  else cursorMarks lv j (if i ≤ n then some i else none)
    (if i = j + 1 then none else some (j + 1)) none

/-- The key exposed after SELECT and `i` further passes. -/
def stageKey (j n i : ℕ) : Key :=
  if i ≤ j then Key.ALIGN else if i ≤ n then Key.PACE else Key.OUT

/-- The control after SELECT: run the pass the key names; `OUT` and every other
key stop this phase. -/
def postSelectStep : List Sym × Key → List Sym × Key
  | (w, Key.ALIGN) => alignPass w
  | (w, Key.PACE) => pacePass w
  | x => x

/-- **The cursor invariant `I(i)`** for every `i ≤ n + 1`: after SELECT (which
leaves `stage 0` and key `ALIGN`) and `i` post-SELECT passes, the word is
`render c (stage … i)` with key `stageKey … i`.  For every `n ≥ 1`, every
LIVE segment `(p, s)` of a real record and every selected ordinal `j < n`. -/
theorem cursor_invariant (c : Content) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ c.n)
    (s : Fin 4) (j : ℕ) (hj : j < c.n) :
    ∀ i, i ≤ c.n + 1 →
      postSelectStep^[i] (render c (stage (p, s) j c.n 0), Key.ALIGN) =
        (render c (stage (p, s) j c.n i), stageKey j c.n i) := by
  intro i
  induction i with
  | zero => intro _; simp [stageKey]
  | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega)]
      rcases lt_trichotomy i j with h | h | h
      · simp only [stage, stageKey, if_pos h.le, postSelectStep]
        rw [align_one_pass_nonfound c hwf p hp1 hpn s i j h hj]
        simp [show i + 1 ≤ j by omega]
      · subst h
        simp only [stage, stageKey, le_refl, if_true, postSelectStep]
        rw [align_one_pass_found c hwf p hp1 hpn s i hj]
        simp [show i + 1 ≤ c.n by omega]
      · have hin : i ≤ c.n := by omega
        simp only [stage, stageKey, if_neg (show ¬ i ≤ j by omega), if_pos hin,
          postSelectStep]
        rw [pace_one_pass c (p, s) j (j + 1) i (by omega) hin]
        simp only [if_neg (show ¬ i + 1 ≤ j by omega), if_neg (show ¬ i + 1 = j + 1 by omega)]
        by_cases hn : i < c.n
        · simp [hn, show i + 1 ≤ c.n by omega]
        · simp [hn, show ¬ i + 1 ≤ c.n by omega]

/-- **Exactly `n + 1` passes after SELECT, for every `j`** (ROUND3 D-b, D-c):
the first `j + 1` post-SELECT keys are `ALIGN`, the next `n − j` are `PACE`,
none of the first `n + 1` is `OUT`, and the `(n+1)`-st pass exposes `OUT` on
the word with `B†` on record `j + 1` (tile `j`), no `B*`, no EM, T still on
ordinal `j`. -/
theorem exactly_n_succ_passes (c : Content) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p)
    (hpn : p ≤ c.n) (s : Fin 4) (j : ℕ) (hj : j < c.n) :
    (∀ i, i ≤ c.n →
      ((postSelectStep^[i] (render c (stage (p, s) j c.n 0), Key.ALIGN)).2 = Key.ALIGN ↔
        i ≤ j) ∧
      (postSelectStep^[i] (render c (stage (p, s) j c.n 0), Key.ALIGN)).2 ≠ Key.OUT) ∧
    postSelectStep^[c.n + 1] (render c (stage (p, s) j c.n 0), Key.ALIGN) =
      (render c (cursorMarks (p, s) j none (some (j + 1)) none), Key.OUT) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [cursor_invariant c hwf p hp1 hpn s j hj i (by omega)]
    simp only [stageKey]
    by_cases h : i ≤ j <;> simp [h, hi]
  · rw [cursor_invariant c hwf p hp1 hpn s j hj (c.n + 1) le_rfl]
    simp [stage, stageKey, show ¬ c.n + 1 ≤ j by omega, show ¬ c.n + 1 = j + 1 by omega,
      show ¬ c.n = j by omega]

/-! ## 7. OUT_k (ROUND3 6.10 as amended by R4 X-5; `b2.py` `out`)

OUT reads the two `D` digits (the relative turn `k`), clears every working
mark (`S*` included), writes `LIVE` on segment `turnSeg d k` of the `B†` record
and `SEG` everywhere else, and exposes `LIFT` if that segment has a takeable
flag and `HALT` otherwise.  It does **not** place `S*` (R4 X-5, R4-4, §6.10:
"OUT_k as ROUND3 6.10 minus the `S*` placement"): the star on the first `S` of
`CB_k` and the first DEC/TERM mode are written by the next pass, `LIFT_1`
(§7a).  The driver is fixed per winner side `d`; `turnSeg d k = (k - d) mod 4`
is `b2.py:135` (which names the relative turn `r` and the winner side `k`).
Which absolute side that index denotes (`ρ_d(k)` of ROUND3 §0.3) is the business
of the side map (§10.2 item 5), not of this pass. -/

/-- The chain index of relative turn `k`: `CB = CB_0 CB_1 CB_3`. -/
def chainIdx : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | _ => 2

/-- Stage counters per chain (ROUND3 §1.6: `c_{k,1..5}`). -/
def stagesPerChain : ℕ := 5

/-- The ordinal, among the `S` of `CB`, of the first `S` of `CB_k`: under the
pre-counter ABI the `S` before `c_{k,1}` (`make_step_lift1`'s `target`, which
counts from 1: `5·idx(k) + 1`). -/
def sTarget (k : ℕ) : ℕ := stagesPerChain * chainIdx k

/-- The segment index written `LIVE` by the driver for winner side `d` on a
copy carrying relative turn `k` (`b2.py:135`). -/
def turnSeg (d : Fin 4) (k : ℕ) : ℕ := (k + (4 - d.val)) % 4

/-- `turnSeg` as a segment. -/
def outSide (d : Fin 4) (k : ℕ) : Fin 4 := ⟨turnSeg d k, Nat.mod_lt _ (by norm_num)⟩

/-- The state of an OUT pass: digit value read, inside the `B†` record,
segment counter, inside the target segment, a takeable flag seen there. -/
structure OState where
  dig : ℕ
  insel : Bool
  seg : ℕ
  tgt : Bool
  ok : Bool

/-- One symbol of an OUT pass for winner side `d` (`b2.py:126-146`); every `S`
is written unstarred (R4 X-5). -/
def outStep (d : Fin 4) (q : OState) : Sym → Sym × OState
  | Sym.D x => (Sym.D x, ⟨2 * q.dig + (if x then 1 else 0), q.insel, q.seg, q.tgt, q.ok⟩)
  | Sym.S _ => (Sym.S false, q)
  | Sym.B _ dag => (Sym.B false false, ⟨q.dig, dag, 0, false, q.ok⟩)
  | Sym.SEG _ => (Sym.SEG (q.insel && decide (q.seg = turnSeg d q.dig)),
      ⟨q.dig, q.insel, q.seg + 1, q.insel && decide (q.seg = turnSeg d q.dig), q.ok⟩)
  | Sym.flag m _ _ => (Sym.flag m false false,
      ⟨q.dig, q.insel, q.seg, q.tgt, q.ok || (q.tgt && decide (m ≠ Mark.n))⟩)
  | s => (s, q)

/-- The key of OUT: `LIFT` when the new LIVE segment has a takeable flag,
`HALT` (no receiver; the chain is dead) otherwise. -/
def outKey (q : OState) : Key := if q.ok then Key.LIFT else Key.HALT

/-- One OUT pass of the driver for winner side `d`. -/
def outPass (d : Fin 4) (w : List Sym) : List Sym × Key :=
  ((scan (outStep d) ⟨0, false, 0, false, false⟩ w).1,
    outKey (scan (outStep d) ⟨0, false, 0, false, false⟩ w).2)

/-- The marks OUT writes: `LIVE` on segment `turnSeg d k` of record `a`,
nothing else (in particular no `S*`, R4 X-5). -/
def outMarks (d : Fin 4) (c : Content) (a : ℕ) : Marks :=
  ⟨none, none, none, some (a, outSide d (digVal c.dig)), none, none⟩

theorem out_cnts (d : Fin 4) (q : OState) (l : List (Bool × Bool)) :
    scan (outStep d) q (l.map fun x => Sym.cnt x.1 x.2) = (l.map fun x => Sym.cnt x.1 x.2, q) :=
  scan_id _ fun x hx => by
    simp only [List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    rfl

/-- OUT on `CB`: every counter copied, every `S` unstarred, state unchanged. -/
theorem out_cb (d : Fin 4) (q : OState) (ss : Option ℕ) :
    ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
      scan (outStep d) q (cbSyms ss i cb) = (cbSyms none i cb, q)
  | i, [] => by simp [cbSyms]
  | i, x :: cs => by
      simp only [cbSyms]
      exact scan_cons_eq _ (q1 := q) (by simp [outStep])
        (scan_append_eq _ (out_cnts d _ x) (out_cb d q ss (i + 1) cs))

theorem out_flags (d : Fin 4) (K : ℕ) (ins : Bool) (sg : ℕ) (tg : Bool) (L L' : Bool)
    (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark) (ok : Bool),
      scan (outStep d) ⟨K, ins, sg, tg, ok⟩ (flagSyms L em t i ms) =
        (flagSyms L' none none i ms,
          ⟨K, ins, sg, tg, ok || (tg && ms.any fun x => decide (x ≠ Mark.n))⟩)
  | i, [], ok => by simp [flagSyms]
  | i, x :: ms, ok => by
      simp only [flagSyms]
      have h1 : outStep d ⟨K, ins, sg, tg, ok⟩
          (Sym.flag x (L && decide (em = some i)) (L && decide (t = some i))) =
          (Sym.flag x (L' && decide ((none : Option ℕ) = some i))
            (L' && decide ((none : Option ℕ) = some i)),
            ⟨K, ins, sg, tg, ok || (tg && decide (x ≠ Mark.n))⟩) := by
        simp [outStep]
      rw [scan_cons_eq _ h1 (out_flags d K ins sg tg L L' em t (i + 1) ms _)]
      simp only [List.any_cons, Prod.mk.injEq, OState.mk.injEq, true_and]
      cases ok <;> cases tg <;> simp

/-- OUT's marks with the digit value `K` left general. -/
def outMarksK (d : Fin 4) (K a : ℕ) : Marks :=
  ⟨none, none, none, some (a, outSide d K), none, none⟩

theorem outMarks_eq (d : Fin 4) (c : Content) (a : ℕ) :
    outMarks d c a = outMarksK d (digVal c.dig) a := rfl

theorem out_seg (c : Content) (d : Fin 4) (K a r : ℕ) (live : Option (ℕ × Fin 4))
    (em t : Option ℕ) (s : Fin 4) (i : ℕ) (hi : i = s.val) (tg ok : Bool) :
    scan (outStep d) ⟨K, decide (a = r), i, tg, ok⟩ (segSyms c live em t r s) =
      (segSyms c (some (a, outSide d K)) none none r s,
        ⟨K, decide (a = r), i + 1, decide (some (a, outSide d K) = some (r, s)),
          ok || (decide (some (a, outSide d K) = some (r, s)) &&
            (c.tab r s).any fun x => decide (x ≠ Mark.n))⟩) := by
  have hT : (decide (a = r) && decide (i = turnSeg d K)) =
      decide (some (a, outSide d K) = some (r, s)) := by
    subst hi
    simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, outSide]
    by_cases h1 : a = r <;> by_cases h2 : s.val = turnSeg d K <;> simp [h1, h2, eq_comm]
  simp only [segSyms]
  refine scan_cons_eq _ ?_ (out_flags d K (decide (a = r)) (i + 1)
    (decide (some (a, outSide d K) = some (r, s))) (decide (live = some (r, s)))
    (decide (some (a, outSide d K) = some (r, s))) em t 0 (c.tab r s) ok)
  simp [outStep, hT]

theorem out_rec (c : Content) (d : Fin 4) (K a r : ℕ) (mk : Marks) (hdag : mk.bdag = some a)
    (ins : Bool) (sg : ℕ) (tg ok : Bool) :
    ∃ q' : OState,
      scan (outStep d) ⟨K, ins, sg, tg, ok⟩ (recSyms c mk r) =
        (recSyms c (outMarksK d K a) r, q') ∧ q'.dig = K ∧
        q'.ok = (ok || (decide (a = r) && (c.tab a (outSide d K)).any fun x => decide (x ≠ Mark.n))) := by
  have hB : outStep d ⟨K, ins, sg, tg, ok⟩
      (Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r))) =
      (Sym.B (decide ((none : Option ℕ) = some r)) (decide ((none : Option ℕ) = some r)),
        ⟨K, decide (a = r), 0, false, ok⟩) := by
    simp [outStep, hdag]
  have S0 := out_seg c d K a r mk.live mk.em mk.t 0 0 rfl false ok
  refine ⟨_, scan_cons_eq _ hB (scan_append_eq _ (scan_append_eq _ (scan_append_eq _ S0
    (out_seg c d K a r mk.live mk.em mk.t 1 (0 + 1) rfl _ _))
    (out_seg c d K a r mk.live mk.em mk.t 2 (0 + 1 + 1) rfl _ _))
    (out_seg c d K a r mk.live mk.em mk.t 3 (0 + 1 + 1 + 1) rfl _ _)),
    rfl, ?_⟩
  simp only
  generalize outSide d K = sd
  by_cases har : a = r
  · subst har
    fin_cases sd <;> cases ok <;> simp
  · simp [har]

theorem out_recs (c : Content) (d : Fin 4) (K a : ℕ) (mk : Marks) (hdag : mk.bdag = some a) :
    ∀ (k r : ℕ) (ins : Bool) (sg : ℕ) (tg ok : Bool), ∃ q' : OState,
      scan (outStep d) ⟨K, ins, sg, tg, ok⟩ (recsFrom c mk r k) =
        (recsFrom c (outMarksK d K a) r k, q') ∧ q'.dig = K ∧
        q'.ok = (ok || (decide (r ≤ a ∧ a < r + k) &&
          (c.tab a (outSide d K)).any fun x => decide (x ≠ Mark.n)))
  | 0, r, ins, sg, tg, ok => by
      refine ⟨⟨K, ins, sg, tg, ok⟩, by simp [recsFrom], rfl, ?_⟩
      rw [decide_eq_false (show ¬ (r ≤ a ∧ a < r + 0) by omega)]
      simp
  | k + 1, r, ins, sg, tg, ok => by
      obtain ⟨q1, h1, hd1, ho1⟩ := out_rec c d K a r mk hdag ins sg tg ok
      obtain ⟨q2, h2, hd2, ho2⟩ := out_recs c d K a mk hdag k (r + 1) q1.insel q1.seg
        q1.tgt q1.ok
      refine ⟨q2, ?_, hd2, ?_⟩
      · have hq1 : q1 = ⟨K, q1.insel, q1.seg, q1.tgt, q1.ok⟩ := by
          cases q1; simp_all
        rw [hq1] at h1
        simp only [recsFrom]
        exact scan_append_eq _ h1 h2
      · rw [ho2, ho1]
        by_cases h1 : a = r
        · subst h1; simp
        · by_cases h2 : r + 1 ≤ a ∧ a < r + 1 + k
          · simp [h1, h2.1, h2.2, show r ≤ a ∧ a < r + (k + 1) from ⟨by omega, by omega⟩]
          · simp only [h1, decide_false, Bool.false_and, Bool.or_false]
            have h3 : ¬ (r ≤ a ∧ a < r + (k + 1)) := by omega
            simp [h2, h3]

/-- **One OUT_k pass** (ROUND3 6.10 as amended by R4 X-5; `b2.py` `out`).  On
any word whose `B†` is on record `a` (`1 ≤ a ≤ n`), whatever its other marks,
the OUT pass of the driver for winner side `d` produces the word with `LIVE` on
segment `turnSeg d k` of record `a`, `SEG` on every other segment, and no
`S*`, `B*`, `B†`, EM or T; it exposes `LIFT` exactly when that segment has a
takeable flag and `HALT` otherwise.  The star of `CB_k` is placed afterwards by
`LIFT_1` (`lift1_pass`). -/
theorem out_pass (c : Content) (d : Fin 4) (mk : Marks) (a : ℕ) (ha1 : 1 ≤ a) (han : a ≤ c.n)
    (hdag : mk.bdag = some a) :
    outPass d (render c mk) =
      (render c (outMarks d c a),
        if (c.tab a (outSide d (digVal c.dig))).any (fun x => decide (x ≠ Mark.n))
        then Key.LIFT else Key.HALT) := by
  set K := digVal c.dig with hK
  set A := (c.tab a (outSide d K)).any (fun x => decide (x ≠ Mark.n)) with hA
  have hD : scan (outStep d) ⟨0, false, 0, false, false⟩ [Sym.D c.dig.1, Sym.D c.dig.2] =
      ([Sym.D c.dig.1, Sym.D c.dig.2], ⟨K, false, 0, false, false⟩) := by
    simp [scan, outStep, hK, digVal]
  have hcbS := out_cb d ⟨K, false, 0, false, false⟩ mk.sstar 0 c.cb
  have hS1 : scan (outStep d) ⟨K, false, 0, false, false⟩ [Sym.S false] =
      ([Sym.S false], ⟨K, false, 0, false, false⟩) := by
    simp [scan, outStep]
  have hB0 : outStep d ⟨K, false, 0, false, false⟩
      (Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0))) =
      (Sym.B (decide ((none : Option ℕ) = some 0)) (decide ((none : Option ℕ) = some 0)),
        ⟨K, false, 0, false, false⟩) := by
    simp [outStep, hdag, show a ≠ 0 by omega]
  obtain ⟨q', hrecs, hd', ho'⟩ := out_recs c d K a mk hdag c.n 1 false 0 false false
  have hq' : q' = ⟨K, q'.insel, q'.seg, q'.tgt, A⟩ := by
    cases q'
    simp only at hd' ho'
    simp [hd', ho', hA, show 1 ≤ a ∧ a < 1 + c.n from ⟨ha1, by omega⟩]
  rw [hq'] at hrecs
  have hpost : scan (outStep d) ⟨K, q'.insel, q'.seg, q'.tgt, A⟩ (postSyms c) =
      (postSyms c, ⟨K, q'.insel, q'.seg, q'.tgt, A⟩) :=
    scan_id _ fun x hx => by
      simp only [postSyms, List.mem_cons, List.mem_append, List.mem_map,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | ⟨y, _, rfl⟩ | rfl | rfl <;> rfl
  have hall := scan_append_eq _ (scan_append_eq _ (scan_append_eq _ (scan_append_eq _ hD hcbS) hS1)
    (scan_cons_eq _ hB0 hrecs)) hpost
  have hall' : scan (outStep d) ⟨0, false, 0, false, false⟩ (render c mk) =
      (render c (outMarks d c a), ⟨K, q'.insel, q'.seg, q'.tgt, A⟩) := hall
  simp only [outPass, hall', outKey]

theorem count_live_flagSyms (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    (flagSyms L em t i ms).count (Sym.SEG true) = 0
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by simp [flagSyms, count_live_flagSyms L em t (i + 1) ms]

theorem count_live_segSyms (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ)
    (s : Fin 4) :
    (segSyms c live em t r s).count (Sym.SEG true) = if live = some (r, s) then 1 else 0 := by
  simp only [segSyms, List.count_cons, count_live_flagSyms]
  by_cases h : live = some (r, s) <;> simp [h]

theorem count_live_segsOf (c : Content) (a : ℕ) (sd : Fin 4) (em t : Option ℕ) (r : ℕ) :
    (segsOf c (some (a, sd)) em t r).count (Sym.SEG true) = if a = r then 1 else 0 := by
  simp only [segsOf, List.count_append, count_live_segSyms, Option.some.injEq, Prod.mk.injEq]
  by_cases h : a = r
  · subst h; fin_cases sd <;> simp
  · simp [h]

theorem count_live_recsFrom (c : Content) (mk : Marks) (a : ℕ) (sd : Fin 4)
    (hlive : mk.live = some (a, sd)) : ∀ (k r : ℕ),
    (recsFrom c mk r k).count (Sym.SEG true) = if r ≤ a ∧ a < r + k then 1 else 0
  | 0, r => by simp [recsFrom]
  | k + 1, r => by
      simp only [recsFrom, recSyms, List.count_append, List.count_cons, hlive,
        count_live_segsOf, count_live_recsFrom c mk a sd hlive k (r + 1)]
      by_cases h1 : a = r
      · subst h1; simp
      · by_cases h2 : r + 1 ≤ a ∧ a < r + 1 + k
        · simp [h1, h2.1, h2.2, show r ≤ a ∧ a < r + (k + 1) from ⟨by omega, by omega⟩]
        · simp [h1, h2, show ¬ (r ≤ a ∧ a < r + (k + 1)) by omega]

theorem count_live_plain (l : List Sym) (h : ∀ x ∈ l, Plain x) : l.count (Sym.SEG true) = 0 :=
  List.count_eq_zero.mpr fun hx => by simpa [Plain] using h _ hx

/-- **Exactly one `LIVE`** in any laid-out word whose LIVE mark is on a real
record (ROUND3 D-l). -/
theorem render_count_live (c : Content) (mk : Marks) (a : ℕ) (sd : Fin 4)
    (hlive : mk.live = some (a, sd)) (ha1 : 1 ≤ a) (han : a ≤ c.n) :
    (render c mk).count (Sym.SEG true) = 1 := by
  simp only [render, List.count_append, List.count_cons,
    count_live_plain _ (plain_preSyms c mk), count_live_plain _ (plain_postSyms c),
    count_live_recsFrom c mk a sd hlive c.n 1]
  simp [show 1 ≤ a ∧ a < 1 + c.n from ⟨ha1, by omega⟩]

/-- **Exactly one `LIVE` after OUT** (ROUND3 6.10, D-l). -/
theorem out_exactly_one_live (c : Content) (d : Fin 4) (mk : Marks) (a : ℕ) (ha1 : 1 ≤ a)
    (han : a ≤ c.n) (hdag : mk.bdag = some a) :
    (outPass d (render c mk)).1.count (Sym.SEG true) = 1 := by
  rw [out_pass c d mk a ha1 han hdag]
  exact render_count_live c _ a _ rfl ha1 han

/-- **HALT iff no takeable flag; in particular all-`n` ⇒ HALT** (ROUND3 6.10,
all-n suppression): OUT exposes `HALT` exactly when every flag of the new
LIVE segment is `n`. -/
theorem out_halt_iff_all_n (c : Content) (d : Fin 4) (mk : Marks) (a : ℕ) (ha1 : 1 ≤ a)
    (han : a ≤ c.n) (hdag : mk.bdag = some a) :
    (outPass d (render c mk)).2 = Key.HALT ↔
      ∀ x ∈ c.tab a (outSide d (digVal c.dig)), x = Mark.n := by
  rw [out_pass c d mk a ha1 han hdag]
  by_cases h : (c.tab a (outSide d (digVal c.dig))).any (fun x => decide (x ≠ Mark.n))
  · simp only [h, if_true]
    simp only [List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨x, hx, hxn⟩ := h
    simp only [reduceCtorEq, false_iff, not_forall]
    exact ⟨x, hx, hxn⟩
  · simp only [h, Bool.false_eq_true, if_false, true_iff]
    simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and, not_not] at h
    exact h

/-! ## 7a. LIFT_1, the marking pass (R4 §6.11, X-5; `design-round4/B/lift.py`)

`LIFT_1` is the first of the twelve sheared `+7` LIFT passes and the only one
that rewrites the word (`LIFT_2..12` copy it and carry the mode in their
labels).  It reads the two `D` digits (the relative turn `k`), copies the word,
writes `S*` on the first `S` of `CB_k` (the `S` before `c_{k,1}` under the
pre-counter ABI), scans the working digits of `c_{k,1}`, and publishes the
first TRAVEL mode in its key: `LFT1D` (DEC) iff some working digit of
`c_{k,1}` is `1`, `LFT1T` (TERM) otherwise.  This is the mode that
`MarkedCounter.V2.modeOf` calls for (TERM iff the working copy is all zero),
so LIFT_1's output with that mode is a `V2.Cfg` with the star on stage 0 of the
chain.  The pass runs on the word OUT_k leaves when OUT exposes `LIFT`.

Error sinks of the reference transducer are not modelled (see the module
docstring); the theorems are stated on laid-out words. -/

/-- The state of the LIFT_1 pass: digit value read, `S` count, inside the
counter whose `S` was just starred, a nonzero working digit seen there. -/
structure LState where
  dig : ℕ
  sc : ℕ
  inc : Bool
  nz : Bool

/-- One symbol of the LIFT_1 pass (`make_step_lift1`): read `D`; at every `S`
write `S*` exactly on the `S` with ordinal `sTarget k` (so any other `S` is
written unstarred) and enter that counter; inside it, record a working digit
`1`. -/
def lift1Step (q : LState) : Sym → Sym × LState
  | Sym.D x => (Sym.D x, ⟨2 * q.dig + (if x then 1 else 0), q.sc, q.inc, q.nz⟩)
  | Sym.S _ => (Sym.S (decide (q.sc = sTarget q.dig)),
      ⟨q.dig, q.sc + 1, decide (q.sc = sTarget q.dig), q.nz⟩)
  | Sym.cnt b a => (Sym.cnt b a, ⟨q.dig, q.sc, q.inc, q.nz || (q.inc && a)⟩)
  | s => (s, q)

/-- One LIFT_1 pass: the rewritten word and the published mode, `true` = DEC
(key `LFT1D`), `false` = TERM (key `LFT1T`). -/
def lift1Pass (w : List Sym) : List Sym × Bool :=
  ((scan lift1Step ⟨0, 0, false, false⟩ w).1, (scan lift1Step ⟨0, 0, false, false⟩ w).2.nz)

/-- Whether counter number `t` of the counters `i, i+1, …` has a working digit `1`. -/
def cbNz (t : ℕ) : ℕ → List (List (Bool × Bool)) → Bool
  | _, [] => false
  | i, c :: cs => (decide (i = t) && c.any Prod.snd) || cbNz t (i + 1) cs

theorem cbNz_succ (t : ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
    cbNz (t + 1) (i + 1) cb = cbNz t i cb
  | _, [] => rfl
  | i, c :: cs => by
      have h1 : cbNz (t + 1) (i + 1) (c :: cs) =
          ((decide (i + 1 = t + 1) && c.any Prod.snd) || cbNz (t + 1) (i + 1 + 1) cs) := rfl
      have h2 : cbNz t i (c :: cs) = ((decide (i = t) && c.any Prod.snd) || cbNz t (i + 1) cs) :=
        rfl
      rw [h1, h2, cbNz_succ t (i + 1) cs]
      simp

theorem cbNz_of_lt (t : ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool))), t < i → cbNz t i cb = false
  | _, [], _ => rfl
  | i, c :: cs, h => by
      have h1 : cbNz t i (c :: cs) = ((decide (i = t) && c.any Prod.snd) || cbNz t (i + 1) cs) :=
        rfl
      rw [h1, cbNz_of_lt t (i + 1) cs (by omega)]
      simp [show i ≠ t by omega]

/-- `cbNz t 0 cb`: counter `t` of `cb` has a working digit `1`. -/
theorem cbNz_zero : ∀ (t : ℕ) (cb : List (List (Bool × Bool))),
    cbNz t 0 cb = (cb.getD t []).any Prod.snd
  | _, [] => by simp [cbNz]
  | 0, c :: cs => by
      have h1 : cbNz 0 0 (c :: cs) = ((decide (0 = 0) && c.any Prod.snd) || cbNz 0 (0 + 1) cs) :=
        rfl
      rw [h1, cbNz_of_lt 0 (0 + 1) cs (by omega)]
      simp
  | t + 1, c :: cs => by
      have h1 : cbNz (t + 1) 0 (c :: cs) =
          ((decide (0 = t + 1) && c.any Prod.snd) || cbNz (t + 1) (0 + 1) cs) := rfl
      rw [h1, cbNz_succ, cbNz_zero t cs]
      simp

theorem lift1_cnts (K s : ℕ) (inc : Bool) : ∀ (l : List (Bool × Bool)) (nz : Bool),
    scan lift1Step ⟨K, s, inc, nz⟩ (l.map fun x => Sym.cnt x.1 x.2) =
      (l.map fun x => Sym.cnt x.1 x.2, ⟨K, s, inc, nz || (inc && l.any Prod.snd)⟩)
  | [], nz => by simp
  | x :: l, nz => by
      obtain ⟨b, a⟩ := x
      have h := scan_cons_eq lift1Step (q := ⟨K, s, inc, nz⟩) (s := Sym.cnt b a)
        (s' := Sym.cnt b a) (q1 := ⟨K, s, inc, nz || (inc && a)⟩) rfl (lift1_cnts K s inc l _)
      simp only [List.map_cons]
      rw [h]
      cases nz <;> cases inc <;> cases a <;> simp

/-- LIFT_1 on `CB`: the star lands on ordinal `sTarget K`, every counter is
copied, and the mode flag records counter `sTarget K`'s working digits. -/
theorem lift1_cb (K : ℕ) (ss : Option ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool)))
    (inc nz : Bool), ∃ q' : LState,
      scan lift1Step ⟨K, i, inc, nz⟩ (cbSyms ss i cb) = (cbSyms (some (sTarget K)) i cb, q') ∧
        q'.dig = K ∧ q'.sc = i + cb.length ∧ q'.nz = (nz || cbNz (sTarget K) i cb)
  | i, [], inc, nz => ⟨⟨K, i, inc, nz⟩, by simp [cbSyms], rfl, by simp, by simp [cbNz]⟩
  | i, x :: cs, inc, nz => by
      obtain ⟨q', h, hd, hs, hn⟩ := lift1_cb K ss (i + 1) cs (decide (i = sTarget K))
        (nz || (decide (i = sTarget K) && x.any Prod.snd))
      refine ⟨q', ?_, hd, by rw [hs, List.length_cons]; omega, ?_⟩
      · simp only [cbSyms]
        refine scan_cons_eq _ (q1 := ⟨K, i + 1, decide (i = sTarget K), nz⟩) ?_
          (scan_append_eq _ (lift1_cnts K (i + 1) _ x nz) h)
        simp [lift1Step, eq_comm]
      · have h2 : cbNz (sTarget K) i (x :: cs) =
            ((decide (i = sTarget K) && x.any Prod.snd) || cbNz (sTarget K) (i + 1) cs) := rfl
        rw [hn, h2]
        cases nz <;> simp [Bool.or_assoc]

/-- LIFT_1 copies every record. -/
theorem lift1_recs (q : LState) (c : Content) (mk : Marks) : ∀ (k r : ℕ),
    scan lift1Step q (recsFrom c mk r k) = (recsFrom c mk r k, q)
  | 0, _ => by simp [recsFrom]
  | k + 1, r => by
      simp only [recsFrom, recSyms]
      refine scan_append_eq _ (scan_cons_eq _ ?_ (scan_id _ ?_)) (lift1_recs q c mk k (r + 1))
      · rfl
      intro x hx
      have hx' := inSeg_segsOf c mk.live mk.em mk.t r x hx
      cases x <;> first | rfl | exact (hx' : False).elim

/-- The records do not read `sstar`. -/
theorem recsFrom_sstar (c : Content) (mk : Marks) (s : Option ℕ) : ∀ (k r : ℕ),
    recsFrom c { mk with sstar := s } r k = recsFrom c mk r k
  | 0, _ => rfl
  | k + 1, r => by
      simp only [recsFrom]
      rw [recsFrom_sstar c mk s k (r + 1)]
      rfl

/-- **One LIFT_1 pass** (R4 §6.11, X-5; `make_step_lift1`).  On any laid-out
word whose `CB` has the `S` that `S*` is written on (`CB` has `3·5 = 15`),
LIFT_1 writes `S*` on the first `S` of `CB_k` (ordinal `sTarget k`), clears any
other `S*`, leaves every other symbol unchanged, and publishes the mode DEC
exactly when the working copy of `c_{k,1}` (counter `sTarget k` of `CB`) has a
digit `1`.  On OUT's output (`outMarks`, no `S*`) the only change is the new
star. -/
theorem lift1_pass (c : Content) (mk : Marks) (hcb : sTarget (digVal c.dig) < c.cb.length) :
    lift1Pass (render c mk) =
      (render c { mk with sstar := some (sTarget (digVal c.dig)) },
        (c.cb.getD (sTarget (digVal c.dig)) []).any Prod.snd) := by
  set K := digVal c.dig with hK
  set N := (c.cb.getD (sTarget K) []).any Prod.snd with hN
  have hD : scan lift1Step ⟨0, 0, false, false⟩ [Sym.D c.dig.1, Sym.D c.dig.2] =
      ([Sym.D c.dig.1, Sym.D c.dig.2], ⟨K, 0, false, false⟩) := by
    simp [scan, lift1Step, hK, digVal]
  obtain ⟨q1, hcbS, hd1, hs1, hn1⟩ := lift1_cb K mk.sstar 0 c.cb false false
  have hq1 : q1 = ⟨K, c.cb.length, q1.inc, N⟩ := by
    cases q1
    simp only at hd1 hs1 hn1
    simp [hd1, hs1, hn1, hN, cbNz_zero]
  rw [hq1] at hcbS
  have hS1 : scan lift1Step ⟨K, c.cb.length, q1.inc, N⟩ [Sym.S false] =
      ([Sym.S false], ⟨K, c.cb.length + 1, false, N⟩) := by
    simp [scan, lift1Step, show c.cb.length ≠ sTarget K by omega]
  have hB0 : lift1Step ⟨K, c.cb.length + 1, false, N⟩
      (Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0))) =
      (Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0)),
        ⟨K, c.cb.length + 1, false, N⟩) := rfl
  have hrecs := lift1_recs ⟨K, c.cb.length + 1, false, N⟩ c mk c.n 1
  have hpost : scan lift1Step ⟨K, c.cb.length + 1, false, N⟩ (postSyms c) =
      (postSyms c, ⟨K, c.cb.length + 1 + 1 + 1, false, N⟩) := by
    simp only [postSyms]
    refine scan_cons_eq _ (q1 := ⟨K, c.cb.length + 1 + 1, false, N⟩) ?_
      (scan_append_eq _ (scan_id _ ?_) ?_)
    · simp [lift1Step, show c.cb.length + 1 ≠ sTarget K by omega]
    · intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      rfl
    · simp [scan, lift1Step, show c.cb.length + 1 + 1 ≠ sTarget K by omega]
  have hall := scan_append_eq _ (scan_append_eq _ (scan_append_eq _ (scan_append_eq _ hD hcbS) hS1)
    (scan_cons_eq _ hB0 hrecs)) hpost
  have hall' : scan lift1Step ⟨0, 0, false, false⟩ (render c mk) =
      (render c { mk with sstar := some (sTarget K) }, ⟨K, c.cb.length + 1 + 1 + 1, false, N⟩) := by
    unfold render preSyms
    rw [recsFrom_sstar c mk (some (sTarget K))]
    exact hall
  simp only [lift1Pass, hall']

theorem count_star_cnts (l : List (Bool × Bool)) :
    (l.map fun x => Sym.cnt x.1 x.2).count (Sym.S true) = 0 := by
  simp [List.count_eq_zero]

/-- The number of `S*` in `CB` with the star on ordinal `t`. -/
theorem count_star_cbSyms (t : ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
    (cbSyms (some t) i cb).count (Sym.S true) = if i ≤ t ∧ t < i + cb.length then 1 else 0
  | i, [] => by
      simp only [cbSyms, List.count_nil, List.length_nil]
      split_ifs <;> omega
  | i, c :: cs => by
      simp only [cbSyms, List.count_cons, List.count_append, count_star_cnts,
        count_star_cbSyms t (i + 1) cs, List.length_cons, beq_iff_eq, Sym.S.injEq,
        decide_eq_true_eq, Option.some.injEq]
      split_ifs <;> omega

theorem not_S_recsFrom (c : Content) (mk : Marks) (b : Bool) : ∀ (k r : ℕ),
    Sym.S b ∉ recsFrom c mk r k
  | 0, _ => by simp [recsFrom]
  | k + 1, r => by
      intro h
      simp only [recsFrom, recSyms, List.mem_append, List.mem_cons, reduceCtorEq,
        false_or] at h
      rcases h with h | h
      · exact inSeg_segsOf c mk.live mk.em mk.t r _ h
      · exact not_S_recsFrom c mk b k (r + 1) h

/-- **Exactly one `S*` after LIFT_1** (R4 §6.11): the word LIFT_1 hands to
`LIFT_2` carries exactly one `S*`, on the first `S` of `CB_k`; this is the
star `MarkedCounter.V2`'s TRAVEL passes then move. -/
theorem lift1_count_star (c : Content) (mk : Marks)
    (hcb : sTarget (digVal c.dig) < c.cb.length) :
    (lift1Pass (render c mk)).1.count (Sym.S true) = 1 := by
  rw [lift1_pass c mk hcb]
  have hr : (recsFrom c mk 1 c.n).count (Sym.S true) = 0 :=
    List.count_eq_zero.mpr (not_S_recsFrom c mk true c.n 1)
  have hp : (c.probe.map Sym.P).count (Sym.S true) = 0 := by
    simp [List.count_eq_zero]
  simp only [render, preSyms, postSyms, recsFrom_sstar]
  simp [List.count_append, count_star_cbSyms, hr, hp, hcb]

/-! ## 8. PFX and DROP (ROUND3 6.2, 6.3; R4-1, R4-2, X-2)

R4 renames the passes but not their word actions: DROP is the last `−7`
transfer pass `TDN_12` (R4-1) and copies the word; PFX is the single pass
`Q6SER` (R4-2), whose working row performs `a := b` on all 15 counters.  The
word DROP delivers is **not** pristine (TRAVEL has spent the working digits of
`CB_k`), so the restoration is PFX's; R4 X-2 withdraws the claim that restore
is the identity. -/

/-- PFX's rewrite of one symbol of the working row: `a := b` in every counter,
`S*`, `B*`, `B†`, EM, T cleared; `LIVE` and `D` kept. -/
def pfxSym : Sym → Sym
  | Sym.cnt b _ => Sym.cnt b b
  | Sym.S _ => Sym.S false
  | Sym.B _ _ => Sym.B false false
  | Sym.flag m _ _ => Sym.flag m false false
  | s => s

/-- The working row PFX (`Q6SER`, R4-2) writes (ROUND3 6.3 (a)); the probe
word it also writes is not part of `R`. -/
def pfxPass (w : List Sym) : List Sym := w.map pfxSym

/-- The content after `a := b` on every counter: the working copies are reset
to the pristine ones (R4 X-2: this is a real rewrite, not the identity, since
TRAVEL has decremented the working digits). -/
def Content.restore (c : Content) : Content :=
  { c with cb := c.cb.map (List.map fun x => (x.1, x.1)) }

/-- The marks PFX leaves: only `LIVE`. -/
def pfxMarks (mk : Marks) : Marks := ⟨none, none, none, mk.live, none, none⟩

theorem pfx_cb (ss : Option ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
    (cbSyms ss i cb).map pfxSym = cbSyms none i (cb.map (List.map fun x => (x.1, x.1)))
  | _, [] => rfl
  | i, c :: cs => by
      simp [cbSyms, pfx_cb ss (i + 1) cs, pfxSym, Function.comp_def]

theorem pfx_flags (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    (flagSyms L em t i ms).map pfxSym = flagSyms L none none i ms
  | _, [] => rfl
  | i, m :: ms => by simp [flagSyms, pfx_flags L em t (i + 1) ms, pfxSym]

theorem pfx_recs (c : Content) (mk : Marks) : ∀ (k r : ℕ),
    (recsFrom c mk r k).map pfxSym = recsFrom c.restore (pfxMarks mk) r k
  | 0, _ => rfl
  | k + 1, r => by
      simp only [recsFrom, List.map_append, List.map_cons, recSyms, segsOf, segSyms, pfx_flags,
        pfxSym, pfx_recs c mk k (r + 1)]
      rfl

/-- **PFX** (ROUND3 6.3 (a)): the working row is the delivered word with
`a := b` in every counter and every mark except `LIVE` cleared. -/
theorem pfx_pass (c : Content) (mk : Marks) :
    pfxPass (render c mk) = render c.restore (pfxMarks mk) := by
  simp [pfxPass, render, preSyms, postSyms, pfx_cb, pfx_recs, pfxSym, pfxMarks,
    Content.restore, Function.comp_def]

/-- DROP is the final transfer pass itself (`TDN_12`, R4-1) and copies the
word (ROUND3 6.2, "Data: `R` unchanged"); it does not restore the counters. -/
def dropPass (w : List Sym) : List Sym := w

/-- **DROP** is the identity on the word: it hands on the spent word as
TRAVEL left it (the counters are reset only by PFX, `pfx_pass`, R4 X-2); in
particular it keeps exactly one `LIVE` (D-l is inherited from OUT). -/
theorem drop_pass (c : Content) (mk : Marks) : dropPass (render c mk) = render c mk := rfl

/-! ## 9. SELECT (ROUND3 6.8; `b2.py` `sel`)

SELECT is the one nondeterministic pass.  Its choices are given as a schedule
`acts : ℕ → Act` indexed by the ordinal of the flag inside the LIVE segment,
exactly as `SelectionAutomaton.run` indexes its schedule by inventory index;
the pass is partial (`none`) on a schedule that is illegal at some flag.  At
the LIVE segment's flags, while nothing is taken: a `y` may be taken or
skipped, an `f` must be taken, an `n` must be skipped; after a take, only
skips.  SELECT also sets `B*` on `B0` and EM on the first LIVE flag, and exposes
`ALIGN` if something was taken, `HALT` otherwise. -/

/-- A pass that may reject its input (SELECT with an illegal schedule). -/
def scanO {σ : Type} (f : σ → Sym → Option (Sym × σ)) : σ → List Sym → Option (List Sym × σ)
  | q, [] => some ([], q)
  | q, s :: l => (f q s).bind fun r => (scanO f r.2 l).map fun t => (r.1 :: t.1, t.2)

section ScanO

variable {σ : Type} (f : σ → Sym → Option (Sym × σ))

theorem scanO_append (q : σ) (l1 l2 : List Sym) :
    scanO f q (l1 ++ l2) =
      (scanO f q l1).bind fun a => (scanO f a.2 l2).map fun b => (a.1 ++ b.1, b.2) := by
  induction l1 generalizing q with
  | nil =>
      simp only [List.nil_append, scanO, Option.bind_some, List.nil_append]
      cases scanO f q l2 <;> rfl
  | cons s l ih =>
      simp only [List.cons_append, scanO]
      cases f q s with
      | none => rfl
      | some r =>
          simp only [Option.bind_some, ih]
          cases scanO f r.2 l with
          | none => rfl
          | some t =>
              simp only [Option.map_some, Option.bind_some]
              cases scanO f t.2 l2 <;> rfl

theorem scanO_id {q : σ} {l : List Sym} (h : ∀ s ∈ l, f q s = some (s, q)) :
    scanO f q l = some (l, q) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      simp only [scanO, h s (by simp), Option.bind_some, ih fun x hx => h x (by simp [hx]),
        Option.map_some]

theorem scanO_some_some {q q1 q2 : σ} {l1 l2 o1 o2 : List Sym}
    (h1 : scanO f q l1 = some (o1, q1)) (h2 : scanO f q1 l2 = some (o2, q2)) :
    scanO f q (l1 ++ l2) = some (o1 ++ o2, q2) := by
  rw [scanO_append, h1]
  simp [h2]

theorem scanO_some_map {α : Type} {q q1 : σ} {l1 l2 o1 : List Sym} {X : Option α}
    {o2 : α → List Sym} {g : α → σ}
    (h1 : scanO f q l1 = some (o1, q1)) (h2 : scanO f q1 l2 = X.map fun r => (o2 r, g r)) :
    scanO f q (l1 ++ l2) = X.map fun r => (o1 ++ o2 r, g r) := by
  rw [scanO_append, h1]
  cases X <;> simp_all

theorem scanO_map_some {α : Type} {q : σ} {l1 l2 : List Sym} {X : Option α}
    {o1 o2 : α → List Sym} {g g2 : α → σ}
    (h1 : scanO f q l1 = X.map fun r => (o1 r, g r))
    (h2 : ∀ r, scanO f (g r) l2 = some (o2 r, g2 r)) :
    scanO f q (l1 ++ l2) = X.map fun r => (o1 r ++ o2 r, g2 r) := by
  rw [scanO_append, h1]
  cases X <;> simp_all

theorem scanO_cons_some {q q1 q2 : σ} {s s' : Sym} {l o : List Sym}
    (h1 : f q s = some (s', q1)) (h2 : scanO f q1 l = some (o, q2)) :
    scanO f q (s :: l) = some (s' :: o, q2) := by
  simp [scanO, h1, h2]

theorem scanO_cons_map {α : Type} {q q1 : σ} {s s' : Sym} {l : List Sym} {X : Option α}
    {o : α → List Sym} {g : α → σ}
    (h1 : f q s = some (s', q1)) (h2 : scanO f q1 l = X.map fun r => (o r, g r)) :
    scanO f q (s :: l) = X.map fun r => (s' :: o r, g r) := by
  simp only [scanO, h1, Option.bind_some, h2]
  cases X <;> rfl

end ScanO

/-- The state of a SELECT pass: `B0` seen, in the LIVE segment, next flag is the
segment's first, ordinal of the next LIVE flag, what has been taken. -/
structure SState where
  b0 : Bool
  live : Bool
  first : Bool
  ord : ℕ
  taken : Option ℕ

/-- SELECT at one LIVE flag of mark `m` and ordinal `i`, under the scheduled act:
the new `taken` and the T bit written, or `none` if the act is illegal.  This is
`SelectionAutomaton.stepMark` on ordinals (compare `selMark_eq_stepMark` in
`CarriedWordSelection`). -/
def selMark : Option ℕ → ℕ → Mark → Act → Option (Option ℕ × Bool)
  | some k, _, _, Act.skip => some (some k, false)
  | some _, _, _, Act.take => none
  | none, _, Mark.y, Act.skip => some (none, false)
  | none, i, Mark.y, Act.take => some (some i, true)
  | none, _, Mark.f, Act.skip => none
  | none, i, Mark.f, Act.take => some (some i, true)
  | none, _, Mark.n, Act.skip => some (none, false)
  | none, _, Mark.n, Act.take => none

/-- One symbol of a SELECT pass (`b2.py:41-66`, the choice resolved by `acts`). -/
def selectStep (acts : ℕ → Act) (q : SState) : Sym → Option (Sym × SState)
  | Sym.B star dag =>
      some (Sym.B (if q.b0 then star else true) dag, ⟨true, false, false, q.ord, q.taken⟩)
  | Sym.SEG l => some (Sym.SEG l, ⟨q.b0, l, l, 0, q.taken⟩)
  | Sym.flag m e t =>
      if q.live then
        (selMark q.taken q.ord m (acts q.ord)).map fun r =>
          (Sym.flag m q.first r.2, ⟨q.b0, q.live, false, q.ord + 1, r.1⟩)
      else some (Sym.flag m e t, q)
  | s => some (s, q)

/-- SELECT's key: `ALIGN` if something was taken, else `HALT`. -/
def selectKey (q : SState) : Key := if q.taken.isSome then Key.ALIGN else Key.HALT

/-- One SELECT pass under the schedule `acts`. -/
def selectPass (acts : ℕ → Act) (w : List Sym) : Option (List Sym × Key) :=
  (scanO (selectStep acts) ⟨false, false, false, 0, none⟩ w).map fun r => (r.1, selectKey r.2)

/-- The Figure-13 selection run over a list of marks, ordinals from `i`: the
selected ordinal (or `none`), or `none` overall if the schedule is illegal. -/
def selRun (acts : ℕ → Act) : ℕ → Option ℕ → List Mark → Option (Option ℕ)
  | _, tk, [] => some tk
  | i, tk, m :: ms => (selMark tk i m (acts i)).bind fun r => selRun acts (i + 1) r.1 ms

/-- The working row SELECT reads: only `LIVE` (PFX's output marks). -/
def selInMarks (lv : ℕ × Fin 4) : Marks := ⟨none, none, none, some lv, none, none⟩

/-- SELECT's output marks: `B*` on `B0`, EM on ordinal 0, T on the taken
ordinal. -/
def selOutMarks (lv : ℕ × Fin 4) (r : Option ℕ) : Marks :=
  ⟨none, some 0, none, some lv, some 0, r⟩

theorem selOutMarks_some (lv : ℕ × Fin 4) (j n : ℕ) :
    selOutMarks lv (some j) = stage lv j n 0 := by
  simp [selOutMarks, stage, cursorMarks]

theorem selMark_spec {tk : Option ℕ} {i : ℕ} {m : Mark} {a : Act} {tk' : Option ℕ} {tb : Bool}
    (h : selMark tk i m a = some (tk', tb)) :
    (tb = true → tk' = some i) ∧ (tb = false → tk' = tk) := by
  cases tk <;> cases m <;> cases a <;> simp [selMark] at h <;> simp [← h.1, ← h.2]

theorem selRun_some_taken (acts : ℕ → Act) (x : ℕ) : ∀ (i : ℕ) (ms : List Mark) (r : Option ℕ),
    selRun acts i (some x) ms = some r → r = some x
  | _, [], r, h => by simpa [selRun] using h.symm
  | i, m :: ms, r, h => by
      cases ha : acts i <;> simp [selRun, selMark, ha] at h
      exact selRun_some_taken acts x (i + 1) ms r h

theorem selRun_range (acts : ℕ → Act) : ∀ (i : ℕ) (tk : Option ℕ) (ms : List Mark) (r : Option ℕ),
    selRun acts i tk ms = some r → r = tk ∨ ∃ y, r = some y ∧ i ≤ y
  | _, tk, [], r, h => by simp [selRun] at h; exact Or.inl h.symm
  | i, tk, m :: ms, r, h => by
      simp only [selRun] at h
      cases hs : selMark tk i m (acts i) with
      | none => simp [hs] at h
      | some v =>
          obtain ⟨tk', tb⟩ := v
          simp only [hs, Option.bind_some] at h
          have hsp := selMark_spec hs
          rcases selRun_range acts (i + 1) tk' ms r h with h1 | ⟨y, hy, hy'⟩
          · cases tb
            · exact Or.inl (h1.trans (hsp.2 rfl))
            · exact Or.inr ⟨i, h1.trans (hsp.1 rfl), le_rfl⟩
          · exact Or.inr ⟨y, hy, by omega⟩

theorem sel_flags_live (acts : ℕ → Act) (b0 : Bool) : ∀ (i : ℕ) (tk : Option ℕ) (ms : List Mark),
    (∀ x, tk = some x → x < i) →
    scanO (selectStep acts) ⟨b0, true, decide (i = 0), i, tk⟩ (flagSyms true none none i ms) =
      (selRun acts i tk ms).map fun r =>
        (flagSyms true (some 0) r i ms, ⟨b0, true, decide (i + ms.length = 0), i + ms.length, r⟩)
  | i, tk, [], _ => by simp [flagSyms, selRun, scanO]
  | i, tk, m :: ms, htk => by
      simp only [flagSyms, selRun, scanO, selectStep, if_true]
      cases hs : selMark tk i m (acts i) with
      | none => simp
      | some v =>
          obtain ⟨tk', tb⟩ := v
          have hsp := selMark_spec hs
          have htk' : ∀ x, tk' = some x → x < i + 1 := by
            intro x hx
            cases tb
            · have := htk x (by rw [← hsp.2 rfl]; exact hx); omega
            · rw [hsp.1 rfl] at hx; cases hx; omega
          have ih := sel_flags_live acts b0 (i + 1) tk' ms htk'
          simp only [show decide (i + 1 = 0) = false by simp] at ih
          simp only [Option.map_some, Option.bind_some, ih, Option.map_map]
          cases hr : selRun acts (i + 1) tk' ms with
          | none => rfl
          | some r =>
              simp only [Option.map_some, Function.comp_apply, Option.some.injEq, Prod.mk.injEq,
                List.cons.injEq]
              have htb : tb = decide (r = some i) := by
                cases tb
                · have hne : r ≠ some i := by
                    rcases selRun_range acts (i + 1) tk' ms r hr with h1 | ⟨y, hy, hy'⟩
                    · rw [h1, hsp.2 rfl]; intro h; have := htk i h; omega
                    · rw [hy]; intro h; cases h; omega
                  simp [hne]
                · have := selRun_some_taken acts i (i + 1) ms r (by rw [← hsp.1 rfl]; exact hr)
                  simp [this]
              refine ⟨⟨?_, trivial⟩, ?_⟩
              · rw [htb]; simp [eq_comm]
              · simp only [List.length_cons, show i + 1 + ms.length = i + (ms.length + 1) by omega]

theorem sel_flags_dead (acts : ℕ → Act) (q : SState) (hq : q.live = false) (em t em' t' : Option ℕ) :
    ∀ (i : ℕ) (ms : List Mark),
      scanO (selectStep acts) q (flagSyms false em t i ms) = some (flagSyms false em' t' i ms, q)
  | _, [] => rfl
  | i, m :: ms => by
      simp only [flagSyms]
      exact scanO_cons_some _ (by simp [selectStep, hq]) (sel_flags_dead acts q hq em t em' t' (i + 1) ms)

theorem sel_seg_dead (acts : ℕ → Act) (c : Content) (live : Option (ℕ × Fin 4))
    (em t em' t' : Option ℕ) (r : ℕ) (s : Fin 4) (q : SState) (h : live ≠ some (r, s)) :
    scanO (selectStep acts) q (segSyms c live em t r s) =
      some (segSyms c live em' t' r s, ⟨q.b0, false, false, 0, q.taken⟩) := by
  have hd : decide (live = some (r, s)) = false := by simp [h]
  simp only [segSyms, hd]
  exact scanO_cons_some _ (q1 := ⟨q.b0, false, false, 0, q.taken⟩) (by simp [selectStep])
    (sel_flags_dead acts _ rfl _ _ _ _ 0 _)

theorem sel_seg_live (acts : ℕ → Act) (c : Content) (r : ℕ) (s : Fin 4) (q : SState)
    (hq : q.taken = none) :
    scanO (selectStep acts) q (segSyms c (some (r, s)) none none r s) =
      (selRun acts 0 none (c.tab r s)).map fun x =>
        (segSyms c (some (r, s)) (some 0) x r s,
          ⟨q.b0, true, decide (0 + (c.tab r s).length = 0), 0 + (c.tab r s).length, x⟩) := by
  simp only [segSyms, decide_true]
  refine scanO_cons_map _ (q1 := ⟨q.b0, true, decide (0 = 0), 0, none⟩) ?_ ?_
  · simp [selectStep, hq]
  · exact sel_flags_live acts q.b0 0 none _ (by simp)

theorem selectStep_plain (acts : ℕ → Act) (q : SState) (s : Sym) (hs : Plain s) :
    selectStep acts q s = some (s, q) := by
  cases s <;> simp_all [Plain, selectStep]

theorem sel_B (acts : ℕ → Act) (q : SState) (hb : q.b0 = true) (r : ℕ) (hr : r ≠ 0) :
    selectStep acts q (Sym.B (decide ((none : Option ℕ) = some r)) (decide ((none : Option ℕ) = some r))) =
      some (Sym.B (decide (some 0 = some r)) (decide ((none : Option ℕ) = some r)),
        ⟨true, false, false, q.ord, q.taken⟩) := by
  simp [selectStep, hb, Ne.symm hr]

theorem sel_rec_dead (acts : ℕ → Act) (c : Content) (lv : ℕ × Fin 4) (x : Option ℕ) (r : ℕ)
    (hr : 1 ≤ r) (hne : lv.1 ≠ r) (q : SState) (hb : q.b0 = true) :
    scanO (selectStep acts) q (recSyms c (selInMarks lv) r) =
      some (recSyms c (selOutMarks lv x) r, ⟨true, false, false, 0, q.taken⟩) := by
  have hd : ∀ s' : Fin 4, some lv ≠ some (r, s') := by
    intro s' h
    simp only [Option.some.injEq] at h
    exact hne (by rw [h])
  have D := fun (s' : Fin 4) (q' : SState) =>
    sel_seg_dead acts c (some lv) none none (some 0) x r s' q' (hd s')
  simp only [recSyms, selInMarks, selOutMarks, segsOf]
  exact scanO_cons_some _ (sel_B acts q hb r (by omega))
    (scanO_some_some _ (scanO_some_some _ (scanO_some_some _ (D 0 _) (D 1 _)) (D 2 _)) (D 3 _))

theorem flagSyms_false (em t em' t' : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    flagSyms false em t i ms = flagSyms false em' t' i ms
  | _, [] => rfl
  | i, m :: ms => by simp [flagSyms, flagSyms_false em t em' t' (i + 1) ms]

theorem segSyms_dead_eq (c : Content) (live : Option (ℕ × Fin 4)) (em t em' t' : Option ℕ)
    (r : ℕ) (s : Fin 4) (h : live ≠ some (r, s)) :
    segSyms c live em t r s = segSyms c live em' t' r s := by
  have hd : decide (live = some (r, s)) = false := by simp [h]
  simp only [segSyms, hd, flagSyms_false em t em' t']

theorem map_congr_fst {α σ : Type} {X : Option α} {o o' : α → List Sym} {g : α → σ}
    (h : ∀ x, o x = o' x) :
    X.map (fun x => (o x, g x)) = X.map (fun x => (o' x, g x)) := by
  cases X <;> simp [h]

theorem sel_rec_live (acts : ℕ → Act) (c : Content) (p : ℕ) (s : Fin 4) (hp : 1 ≤ p) (q : SState)
    (hb : q.b0 = true) (ht : q.taken = none) :
    ∃ g : Option ℕ → SState, (∀ x, (g x).b0 = true ∧ (g x).taken = x) ∧
      scanO (selectStep acts) q (recSyms c (selInMarks (p, s)) p) =
        (selRun acts 0 none (c.tab p s)).map fun x => (recSyms c (selOutMarks (p, s) x) p, g x) := by
  have hB := sel_B acts q hb p (by omega)
  have D := fun (s' : Fin 4) (h : s' ≠ s) (q' : SState) (x : Option ℕ) =>
    sel_seg_dead acts c (some (p, s)) none none (some 0) x p s' q'
      (by simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, true_and]; exact fun e => h e.symm)
  have E := fun (s' : Fin 4) (h : s' ≠ s) (x : Option ℕ) =>
    segSyms_dead_eq c (some (p, s)) (some 0) none (some 0) x p s'
      (by simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, true_and]; exact fun e => h e.symm)
  have L := fun (q' : SState) (hq' : q'.taken = none) => sel_seg_live acts c p s q' hq'
  simp only [recSyms, selInMarks, selOutMarks, segsOf]
  fin_cases s
  · refine ⟨_, ?_, scanO_cons_map _ hB (scanO_map_some _ (scanO_map_some _
      (scanO_map_some _ (L _ ht) fun x => D 1 (by decide) _ x) fun x => D 2 (by decide) _ x)
      fun x => D 3 (by decide) _ x)⟩
    intro x; exact ⟨rfl, rfl⟩
  · have E1 := scanO_cons_map _ hB (scanO_map_some _ (scanO_map_some _
      (scanO_some_map _ (D 0 (by decide) _ none) (L _ ht)) fun x => D 2 (by decide) _ x)
      fun x => D 3 (by decide) _ x)
    refine ⟨_, ?_, E1.trans (map_congr_fst fun x => ?_)⟩
    · intro x; exact ⟨rfl, rfl⟩
    · rw [E 0 (by decide) x]
      rfl
  · have E1 := scanO_cons_map _ hB (scanO_map_some _ (scanO_some_map _
      (scanO_some_some _ (D 0 (by decide) _ none) (D 1 (by decide) _ none)) (L _ ht))
      fun x => D 3 (by decide) _ x)
    refine ⟨_, ?_, E1.trans (map_congr_fst fun x => ?_)⟩
    · intro x; exact ⟨rfl, rfl⟩
    · rw [E 0 (by decide) x, E 1 (by decide) x]
      rfl
  · have E1 := scanO_cons_map _ hB (scanO_some_map _ (scanO_some_some _
      (scanO_some_some _ (D 0 (by decide) _ none) (D 1 (by decide) _ none))
      (D 2 (by decide) _ none)) (L _ ht))
    refine ⟨_, ?_, E1.trans (map_congr_fst fun x => ?_)⟩
    · intro x; exact ⟨rfl, rfl⟩
    · rw [E 0 (by decide) x, E 1 (by decide) x, E 2 (by decide) x]
      rfl

/-- The SELECT state after `k` records without the LIVE segment. -/
def deadEnd (q : SState) (k : ℕ) : SState :=
  if k = 0 then q else ⟨true, false, false, 0, q.taken⟩

theorem sel_recs_dead (acts : ℕ → Act) (c : Content) (lv : ℕ × Fin 4) (x : Option ℕ) :
    ∀ (k r : ℕ) (q : SState), q.b0 = true → 1 ≤ r → (∀ r', r ≤ r' → r' < r + k → lv.1 ≠ r') →
      scanO (selectStep acts) q (recsFrom c (selInMarks lv) r k) =
        some (recsFrom c (selOutMarks lv x) r k, deadEnd q k)
  | 0, r, q, _, _, _ => by simp [recsFrom, scanO, deadEnd]
  | k + 1, r, q, hb, hr, hne => by
      simp only [recsFrom]
      refine scanO_some_some _ (sel_rec_dead acts c lv x r hr (hne r le_rfl (by omega)) q hb)
        ((sel_recs_dead acts c lv x k (r + 1) _ rfl (by omega)
          fun r' h1 h2 => hne r' (by omega) (by omega)).trans ?_)
      by_cases hk : k = 0 <;> simp [deadEnd, hk]

theorem deadEnd_taken (q : SState) (k : ℕ) : (deadEnd q k).taken = q.taken := by
  unfold deadEnd; split <;> rfl

theorem deadEnd_b0 (q : SState) (hb : q.b0 = true) (k : ℕ) : (deadEnd q k).b0 = true := by
  unfold deadEnd; split <;> simp [hb]

theorem recsFrom_add (c : Content) (mk : Marks) : ∀ (k1 k2 r : ℕ),
    recsFrom c mk r (k1 + k2) = recsFrom c mk r k1 ++ recsFrom c mk (r + k1) k2
  | 0, k2, r => by simp [recsFrom]
  | k1 + 1, k2, r => by
      rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega]
      simp only [recsFrom, recsFrom_add c mk k1 k2 (r + 1), List.append_assoc]
      rw [show r + 1 + k1 = r + (k1 + 1) by omega]

theorem recsFrom_selOut_eq (c : Content) (lv : ℕ × Fin 4) (x y : Option ℕ) : ∀ (k r : ℕ),
    (∀ r', r ≤ r' → r' < r + k → lv.1 ≠ r') →
    recsFrom c (selOutMarks lv x) r k = recsFrom c (selOutMarks lv y) r k
  | 0, _, _ => rfl
  | k + 1, r, h => by
      have hd : ∀ s' : Fin 4, some lv ≠ some (r, s') := by
        intro s' e
        simp only [Option.some.injEq] at e
        exact h r le_rfl (by omega) (by rw [e])
      simp only [recsFrom]
      rw [recsFrom_selOut_eq c lv x y k (r + 1) fun r' h1 h2 => h r' (by omega) (by omega)]
      simp only [recSyms, segsOf, selOutMarks]
      rw [segSyms_dead_eq c (some lv) (some 0) x (some 0) y r 0 (hd 0),
        segSyms_dead_eq c (some lv) (some 0) x (some 0) y r 1 (hd 1),
        segSyms_dead_eq c (some lv) (some 0) x (some 0) y r 2 (hd 2),
        segSyms_dead_eq c (some lv) (some 0) x (some 0) y r 3 (hd 3)]
      rfl

theorem render_split (c : Content) (mk : Marks) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ c.n) :
    render c mk = (preSyms c mk ++
      (Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0)) ::
        (recsFrom c mk 1 (p - 1) ++ (recSyms c mk p ++ recsFrom c mk (p + 1) (c.n - p))))) ++
      postSyms c := by
  have : recsFrom c mk 1 c.n = recsFrom c mk 1 (p - 1) ++ recsFrom c mk (1 + (p - 1)) (c.n - p + 1) := by
    rw [← recsFrom_add]; congr 1; omega
  rw [render, this, show 1 + (p - 1) = p by omega]
  rfl

/-- **SELECT on a delivered working row** (ROUND3 6.8).  On the row PFX leaves
(only `LIVE`, at segment `s` of a real record `p`), the SELECT pass under a
schedule `acts` succeeds exactly when the Figure-13 selection run of that
segment's marks does, and then writes `B*` on `B0`, EM on ordinal 0 and T on
the selected ordinal, and exposes `ALIGN` if something was taken, `HALT`
otherwise.  Every other symbol is copied. -/
theorem select_pass (acts : ℕ → Act) (c : Content) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ c.n)
    (s : Fin 4) :
    selectPass acts (render c (selInMarks (p, s))) =
      (selRun acts 0 none (c.tab p s)).map fun x =>
        (render c (selOutMarks (p, s) x), if x.isSome then Key.ALIGN else Key.HALT) := by
  set q0 : SState := ⟨false, false, false, 0, none⟩
  set q1 : SState := ⟨true, false, false, 0, none⟩
  have hpre : scanO (selectStep acts) q0 (preSyms c (selInMarks (p, s))) =
      some (preSyms c (selOutMarks (p, s) none), q0) :=
    scanO_id _ fun x hx => selectStep_plain acts q0 x (plain_preSyms _ _ x hx)
  have hB0 : selectStep acts q0 (Sym.B (decide ((selInMarks (p, s)).bstar = some 0))
      (decide ((selInMarks (p, s)).bdag = some 0))) =
      some (Sym.B (decide ((some 0 : Option ℕ) = some 0)) (decide ((none : Option ℕ) = some 0)),
        q1) := by
    simp [selectStep, selInMarks, q0, q1]
  have hA := sel_recs_dead acts c (p, s) none (p - 1) 1 q1 rfl le_rfl
    (fun r' h1 h2 => by simp only; omega)
  obtain ⟨g, hg, hP⟩ := sel_rec_live acts c p s hp1 (deadEnd q1 (p - 1))
    (deadEnd_b0 q1 rfl _) (by rw [deadEnd_taken])
  have hBf := fun x => sel_recs_dead acts c (p, s) x (c.n - p) (p + 1) (g x) (hg x).1 (by omega)
    (fun r' h1 _ => by simp only; omega)
  have hpost := fun x => scanO_id (selectStep acts) (q := deadEnd (g x) (c.n - p)) (l := postSyms c)
    fun y hy => selectStep_plain acts _ y (plain_postSyms _ y hy)
  have T := scanO_map_some _ (scanO_some_map _ hpre (scanO_cons_map _ hB0 (scanO_some_map _ hA
    (scanO_map_some _ hP hBf)))) hpost
  rw [render_split c _ p hp1 hpn, selectPass, T, Option.map_map]
  congr 1
  funext x
  simp only [Function.comp_apply, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [render_split c _ p hp1 hpn,
      recsFrom_selOut_eq c (p, s) x none (p - 1) 1 fun r' _ h2 => by simp only; omega]
    rfl
  · simp only [selectKey, deadEnd_taken, (hg x).2]

theorem selRun_lt (acts : ℕ → Act) : ∀ (i : ℕ) (tk : Option ℕ) (ms : List Mark) (y : ℕ),
    selRun acts i tk ms = some (some y) → tk = some y ∨ y < i + ms.length
  | _, tk, [], y, h => by simp [selRun] at h; exact Or.inl h
  | i, tk, m :: ms, y, h => by
      simp only [selRun] at h
      cases hs : selMark tk i m (acts i) with
      | none => simp [hs] at h
      | some v =>
          obtain ⟨tk', tb⟩ := v
          simp only [hs, Option.bind_some] at h
          have hsp := selMark_spec hs
          rcases selRun_lt acts (i + 1) tk' ms y h with h1 | h1
          · cases tb
            · exact Or.inl ((hsp.2 rfl).symm.trans h1)
            · rw [hsp.1 rfl] at h1
              cases h1
              exact Or.inr (by simp)
          · exact Or.inr (by simp; omega)

/-! ## 10. One block's word life, end to end -/

/-- **The carried-word protocol on one working row** (ROUND3 6.8–6.10; R4
§6.10–6.11).  Let
the working row carry `LIVE` on segment `s` of record `p`, and let a legal
SELECT schedule take ordinal `j`.  Then

1. SELECT writes the post-SELECT word `stage … 0` and exposes `ALIGN`;
2. exactly `n + 1` post-SELECT passes follow (`j + 1` ALIGN, `n − j` PACE),
   none exposing `OUT` before the last, which exposes `OUT` on the word with
   `B†` on record `j + 1`;
3. OUT_k of the driver for winner side `d` writes exactly one `LIVE`, on
   segment `turnSeg d k` of record `j + 1`, and no `S*` (R4 X-5), and exposes
   `HALT` exactly when that segment is all `n`;
4. on OUT's word, LIFT_1 writes the one `S*` of the word on the first `S` of
   `CB_k` and publishes the first mode, DEC iff `c_{k,1}`'s working copy has a
   digit `1` (R4 X-5, §6.11).  (LIFT_1 runs only when OUT exposes `LIFT`; the
   statement about the pass holds on OUT's word either way.)

This holds for every `n`, every LIVE position and every selectable `j`. -/
theorem carried_word_protocol (c : Content) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ c.n)
    (s : Fin 4) (acts : ℕ → Act) (j : ℕ) (hsel : selRun acts 0 none (c.tab p s) = some (some j))
    (d : Fin 4) (hcb : sTarget (digVal c.dig) < c.cb.length) :
    selectPass acts (render c (selInMarks (p, s))) =
        some (render c (stage (p, s) j c.n 0), Key.ALIGN) ∧
    (∀ i, i ≤ c.n →
      (postSelectStep^[i] (render c (stage (p, s) j c.n 0), Key.ALIGN)).2 ≠ Key.OUT) ∧
    postSelectStep^[c.n + 1] (render c (stage (p, s) j c.n 0), Key.ALIGN) =
        (render c (cursorMarks (p, s) j none (some (j + 1)) none), Key.OUT) ∧
    outPass d (render c (cursorMarks (p, s) j none (some (j + 1)) none)) =
        (render c (outMarks d c (j + 1)),
          if (c.tab (j + 1) (outSide d (digVal c.dig))).any (fun x => decide (x ≠ Mark.n))
          then Key.LIFT else Key.HALT) ∧
    (outPass d (render c (cursorMarks (p, s) j none (some (j + 1)) none))).1.count
        (Sym.SEG true) = 1 ∧
    ((outPass d (render c (cursorMarks (p, s) j none (some (j + 1)) none))).2 = Key.HALT ↔
      ∀ x ∈ c.tab (j + 1) (outSide d (digVal c.dig)), x = Mark.n) ∧
    lift1Pass (render c (outMarks d c (j + 1))) =
        (render c { outMarks d c (j + 1) with sstar := some (sTarget (digVal c.dig)) },
          (c.cb.getD (sTarget (digVal c.dig)) []).any Prod.snd) ∧
    (lift1Pass (render c (outMarks d c (j + 1)))).1.count (Sym.S true) = 1 := by
  have hj : j < c.n := by
    rcases selRun_lt acts 0 none (c.tab p s) j hsel with h | h
    · cases h
    · rw [hwf p s hp1 hpn] at h; omega
  have hpasses := exactly_n_succ_passes c hwf p hp1 hpn s j hj
  refine ⟨?_, fun i hi => (hpasses.1 i hi).2, hpasses.2,
    out_pass c d _ (j + 1) (by omega) (by omega) rfl,
    out_exactly_one_live c d _ (j + 1) (by omega) (by omega) rfl,
    out_halt_iff_all_n c d _ (j + 1) (by omega) (by omega) rfl,
    lift1_pass c _ hcb, lift1_count_star c _ hcb⟩
  rw [select_pass acts c p hp1 hpn s, hsel]
  simp only [Option.map_some, Option.isSome_some, if_true, selOutMarks_some (p, s) j c.n]

#print axioms align_one_pass_nonfound
#print axioms align_one_pass_found
#print axioms align_iterate
#print axioms pace_one_pass
#print axioms cursor_invariant
#print axioms exactly_n_succ_passes
#print axioms out_pass
#print axioms out_exactly_one_live
#print axioms out_halt_iff_all_n
#print axioms lift1_pass
#print axioms lift1_count_star
#print axioms pfx_pass
#print axioms drop_pass
#print axioms select_pass
#print axioms carried_word_protocol

end Tile.Section4.Round3.CarriedWord
