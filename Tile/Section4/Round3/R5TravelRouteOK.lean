/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.TravelTrvR5Control
public import Tile.Section4.Round3.ScaleR5

@[expose] public section


/-!
# The route keys of a TRAVEL leg

`R5TravelJ` certifies every TRAVEL pass for every word; the route key of a pass
is `finalKey` of the 649-state Mealy controller `TravelTrvR5Control` after
reading the carried word.  This file proves which keys a whole leg emits: on a
stage whose current counter holds `v`, passes `0 … v-1` emit `cont` (`contD`
while the decremented counter is nonzero, `contT` on the pass that reaches
zero) and pass `v` emits the stage's exit key; `v` is the leg length `m`
(`ScaleR5.counters`: `2h+1-R`, `h-R+1`, `h+4`, …, `2`).

## Source of the controller

The table is emitted by `.tilecc/rebuild/tables/gen_travel_trv_r5_control.py`:
it runs `design-round3/TRAVEL/trv.py`'s `build(variant="v2")` with the
patched `PROGRAM4`, `KEYS4`, `make_step_v2_4` of `design-round4/B/lift.py`.
`build` unfolds a **symbol-level transducer** (`make_step_v2_4`, 6-bit symbols
`trv.kind`/`b2.kind`) bit by bit, prefixes a header state reading one `1`, and
minimises (partition refinement).  The 649 rows are that minimised bit-level
machine; nothing else in Lean describes it.

## Proof architecture

1. **The structural controller** (§1–2): `stepQ` is `make_step_v2_4`
   transcribed (states `Q`: `d`, `pre`, `dec`, `term`, `scan`, `post`, `fin`,
   `bad`; `prog` is `PROGRAM4` through `trv.blk_g`).  No table is read.
2. **Pass lemmas on symbolic words** (§3–4): words `trvWord` of the ABI
   `D D · (S c)… · S · tail` (`trv.full_word`), any counter width, any tail.
   `dec_pass`: a `D`-mode pass decrements the starred counter (binary borrow,
   `decGo`) and emits `contD`/`contT`; `term_pass_tdn`, `term_pass_move`: a
   `T`-mode pass on a zero counter emits the stage's exit key, moving the star
   to the next counter when the program continues.
3. **The leg by induction over passes** (§5): `leg_run` — starting from
   counter value `v` (mode `D` iff `v ≠ 0`), the state before pass `i ≤ v` is
   the word with value `v - i` in mode `modeAt v i`; `leg_keys` — pass `i < v`
   emits `cont*`, pass `v` the exit key.
4. **Transfer to the table** (§6): **one named codebook hypothesis**,
   `TrvCodebook`: there is a state map `φ : Q → State` under which the table
   (header bit included) simulates `stepQ` on every reachable state and every
   non-failing symbol, and `fin k` lands on a state with `finalKey = live k`.
   This is exactly what `trv.build` constructs and asserts (`"output
   mismatch"` check, then minimisation, which preserves it); it is a fact about
   the generated table and is not proved here (deciding it would be a
   decision over the 649 rows, excluded).  Modulo it, **`leg_keys_table`**:
   the table's final key of pass `i` is `cont*` for `i < v` and the exit key for
   `i = v`, and its output is the next pass's word.
5. **Leg lengths** (§7): `chain_leg_lengths` — with the stored counters of
   `ScaleR5.counters` the cont-pass counts are `2h+1-R`, `2` (chain 0), …

## Carried facts

* `TrvCodebook` (the generated table realises `make_step_v2_4`).
* The word facts of a stage entry: exactly one star, on the stage's counter,
  holding the value `ScaleR5.counters` assigns, of width `w` with
  `v < 2^w`, and a tail ending in `E` with no star (written by OUT/LIFT/TDM/
  DELAY; not proved here).

No `sorry`, `axiom` or `native_decide`; no `decide` over the table or any stock.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5TravelRouteOK

open Tile.Section4.U4.TravelTrvR5Key
open Tile.Section4.U4.TravelTrvR5Control (State written step finalKey initial FinalKey)

/-! ## 1. Symbols (`trv.py` / `b2.py`) -/

/-- A 6-bit symbol `(s[0], …, s[5])`, read in this order. -/
structure Sym where
  a0 : Bool
  a1 : Bool
  a2 : Bool
  a3 : Bool
  a4 : Bool
  a5 : Bool
  deriving DecidableEq, Repr

/-- The bits of a symbol, in reading order. -/
def Sym.bits (s : Sym) : List Bool := [s.a0, s.a1, s.a2, s.a3, s.a4, s.a5]

/-- `trv.BIT(v) = (0,0,0,0,v,0)`. -/
def bitS (v : Bool) : Sym := ⟨false, false, false, false, v, false⟩
/-- `trv.S(m) = (0,0,0,1,m,0)`; `m = 1` is the star. -/
def sS (m : Bool) : Sym := ⟨false, false, false, true, m, false⟩
/-- `b2.E = (0,0,1,0,0,0)`. -/
def eS : Sym := ⟨false, false, true, false, false, false⟩
/-- `b2.D(x) = (0,1,0,1,x,0)`. -/
def dS (x : Bool) : Sym := ⟨false, true, false, true, x, false⟩

/-- Symbol kinds. -/
inductive Kind
  | flag | bit | S | E | B | SEG | D | bad
  deriving DecidableEq, Repr

/-- `b2.kind` on symbols with `s[0] = 0`. -/
def b2kind (s : Sym) : Kind :=
  let k : Kind := match s.a1, s.a2, s.a3 with
    | false, true, false => .E
    | false, true, true => .B
    | true, false, false => .SEG
    | true, false, true => .D
    | _, _, _ => .bad
  if (k = .E ∨ k = .SEG ∨ k = .D) ∧ s.a5 = true then .bad
  else if k = .E ∧ s.a4 = true then .bad else k

/-- `trv.kind`. -/
def kind (s : Sym) : Kind :=
  if s.a0 then .flag
  else if !s.a1 && !s.a2 && !s.a3 then (if s.a5 then .bad else .bit)
  else if !s.a1 && !s.a2 && s.a3 then (if s.a5 then .bad else .S)
  else b2kind s

@[simp] theorem kind_bitS (v : Bool) : kind (bitS v) = .bit := by cases v <;> rfl
@[simp] theorem kind_sS (m : Bool) : kind (sS m) = .S := by cases m <;> rfl
@[simp] theorem kind_eS : kind eS = .E := rfl
@[simp] theorem kind_dS (x : Bool) : kind (dS x) = .D := by cases x <;> rfl
@[simp] theorem bitS_a4 (v : Bool) : (bitS v).a4 = v := rfl
@[simp] theorem sS_a4 (m : Bool) : (sS m).a4 = m := rfl

/-! ## 2. The structural controller (`lift.py:make_step_v2_4`) -/

/-- The program keys of `PROGRAM4`. -/
inductive PK
  | n | dly | tdm | tdn0 | tdn1 | tdn3
  deriving DecidableEq, Repr

/-- `PROGRAM4[blk_g(idx)]`: counter `idx = 1 … 15` is `(block, g)` with
blocks `0, 1, 3` of five counters. -/
def prog : ℕ → Option PK
  | 1 => some .n
  | 2 => some .tdn0
  | 6 => some .dly
  | 7 => some .n
  | 8 => some .tdn1
  | 11 => some .dly
  | 12 => some .tdm
  | 13 => some .dly
  | 14 => some .n
  | 15 => some .tdn3
  | _ => none

/-- `startswith("TRVtdn")`. -/
def PK.isTdn : PK → Bool
  | .tdn0 | .tdn1 | .tdn3 => true
  | _ => false

/-- The exit key: `key + ("D" if nz else "T")`, or the TDN key. -/
def exitKey : PK → Bool → Key
  | .n, nz => if nz then .nextD else .nextT
  | .dly, nz => if nz then .delayD else .delayT
  | .tdm, nz => if nz then .tdmD else .tdmT
  | .tdn0, _ => .tdn0
  | .tdn1, _ => .tdn1
  | .tdn3, _ => .tdn3

/-- The symbol-level states of `make_step_v2_4` (`END` is `fin`). -/
inductive Q
  | d (st : Mode) (nd : Bool)
  | pre (st : Mode) (cnt : ℕ)
  | dec (idx : ℕ) (bor pos nz : Bool)
  | term (idx : ℕ) (pos : Bool)
  | scan (k : PK) (pos nz : Bool)
  | post (k : Key)
  | fin (k : Key)
  | bad
  deriving DecidableEq

/-- **`make_step_v2_4`**, one symbol (output symbol, next state). -/
def stepQ : Q → Sym → Sym × Q
  | .d st nd, s => if kind s = .D then (s, if nd then .pre st 0 else .d st true) else (s, .bad)
  | .pre st cnt, s =>
    match kind s with
    | .bit => (s, .pre st cnt)
    | .S =>
      if 15 < cnt + 1 then (s, .bad)
      else if !s.a4 then (s, .pre st (cnt + 1))
      else match st with
        | .D => (s, .dec (cnt + 1) true false false)
        | .T => (sS false, .term (cnt + 1) false)
    | _ => (s, .bad)
  | .dec idx bor pos nz, s =>
    match kind s with
    | .bit =>
      if !pos then (s, .dec idx bor true nz)
      else
        let o := if bor then !s.a4 else s.a4
        (bitS o, .dec idx (bor && !s.a4) false (nz || o))
    | .S => if pos || s.a4 || bor then (s, .bad) else (s, .post (if nz then .contD else .contT))
    | _ => (s, .bad)
  | .term idx pos, s =>
    match kind s with
    | .bit => if pos && s.a4 then (s, .bad) else (s, .term idx (!pos))
    | .S =>
      if pos || s.a4 then (s, .bad)
      else match prog idx with
        | none => (s, .bad)
        | some k => if k.isTdn then (s, .post (exitKey k false)) else (sS true, .scan k false false)
    | _ => (s, .bad)
  | .scan k pos nz, s =>
    match kind s with
    | .bit => (s, .scan k (!pos) (nz || (pos && s.a4)))
    | .S => if pos then (s, .bad) else (s, .post (exitKey k nz))
    | _ => (s, .bad)
  | .post k, s =>
    match kind s with
    | .E => (s, .fin k)
    | .S => if s.a4 then (s, .bad) else (s, .post k)
    | .bad => (s, .bad)
    | _ => (s, .post k)
  | .fin k, s => (s, .fin k)
  | .bad, s => (s, .bad)

/-- Run the structural controller over a symbol list. -/
def runQ : Q → List Sym → List Sym × Q
  | q, [] => ([], q)
  | q, s :: l => ((stepQ q s).1 :: (runQ (stepQ q s).2 l).1, (runQ (stepQ q s).2 l).2)

theorem runQ_append (q : Q) (l₁ l₂ : List Sym) :
    runQ q (l₁ ++ l₂) = ((runQ q l₁).1 ++ (runQ (runQ q l₁).2 l₂).1, (runQ (runQ q l₁).2 l₂).2) := by
  induction l₁ generalizing q with
  | nil => rfl
  | cons s l ih => simp [runQ, ih]

theorem runQ_cons (q : Q) (s : Sym) (l : List Sym) :
    runQ q (s :: l) = ((stepQ q s).1 :: (runQ (stepQ q s).2 l).1, (runQ (stepQ q s).2 l).2) := rfl

/-! ## 3. Counters and the copying phases -/

/-- A counter: `(pristine b_i, working a_i)`, least significant first. -/
abbrev Ctr := List (Bool × Bool)

/-- The symbols of a counter, `(b_0 a_0)(b_1 a_1)…` (`trv.counter_syms`). -/
def ctrSyms : Ctr → List Sym
  | [] => []
  | (b, a) :: c => bitS b :: bitS a :: ctrSyms c

/-- Some working digit is `1`. -/
def anyW : Ctr → Bool
  | [] => false
  | (_, a) :: c => a || anyW c

/-- **Binary decrement with borrow**, LSB first (`dec`): the new counter and
the final borrow. -/
def decGo : Bool → Ctr → Ctr × Bool
  | bor, [] => ([], bor)
  | bor, (b, a) :: c =>
    ((b, if bor then !a else a) :: (decGo (bor && !a) c).1, (decGo (bor && !a) c).2)

/-- Unstarred counters, each preceded by its unmarked `S`. -/
def cbSyms : List Ctr → List Sym
  | [] => []
  | c :: cs => sS false :: (ctrSyms c ++ cbSyms cs)

theorem cbSyms_append (a b : List Ctr) : cbSyms (a ++ b) = cbSyms a ++ cbSyms b := by
  induction a with
  | nil => rfl
  | cons c a ih => simp [cbSyms, ih]

/-- Symbols the `post` phase copies without leaving it. -/
def PostSafe (l : List Sym) : Prop :=
  ∀ s ∈ l, kind s ≠ .E ∧ kind s ≠ .bad ∧ ¬ (kind s = .S ∧ s.a4 = true)

theorem postSafe_append {l₁ l₂ : List Sym} (h₁ : PostSafe l₁) (h₂ : PostSafe l₂) :
    PostSafe (l₁ ++ l₂) := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact h₁ s h
  · exact h₂ s h

theorem postSafe_ctr (c : Ctr) : PostSafe (ctrSyms c) := by
  induction c with
  | nil => intro s hs; simp [ctrSyms] at hs
  | cons x c ih =>
    obtain ⟨b, a⟩ := x
    intro s hs
    simp only [ctrSyms, List.mem_cons] at hs
    rcases hs with rfl | rfl | hs
    · simp
    · simp
    · exact ih s hs

theorem postSafe_sS_false : PostSafe [sS false] := by
  intro s hs
  simp only [List.mem_singleton] at hs
  subst hs
  simp

theorem postSafe_cb (cs : List Ctr) : PostSafe (cbSyms cs) := by
  induction cs with
  | nil => intro s hs; simp [cbSyms] at hs
  | cons c cs ih =>
    exact postSafe_append (l₁ := [sS false]) postSafe_sS_false
      (postSafe_append (postSafe_ctr c) ih)

/-- `post` copies a post-safe list. -/
theorem run_post (k : Key) (l r : List Sym) (h : PostSafe l) :
    runQ (.post k) (l ++ r) = (l ++ (runQ (.post k) r).1, (runQ (.post k) r).2) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have hs := h s (List.mem_cons_self ..)
    have ht : PostSafe l := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hstep : stepQ (.post k) s = (s, .post k) := by
      obtain ⟨h1, h2, h3⟩ := hs
      simp only [stepQ]
      cases hk : kind s <;> simp_all
    rw [List.cons_append, runQ_cons, hstep, ih ht]
    rfl

/-- `fin` copies everything. -/
theorem run_fin (k : Key) (l : List Sym) : runQ (.fin k) l = (l, .fin k) := by
  induction l with
  | nil => rfl
  | cons s l ih => simp [runQ, stepQ, ih]

/-- A tail the `post` phase accepts: post-safe symbols, then `E`. -/
def TailOK (tl : List Sym) : Prop := ∃ r rest, tl = r ++ eS :: rest ∧ PostSafe r

theorem run_post_tail (k : Key) (tl : List Sym) (h : TailOK tl) :
    runQ (.post k) tl = (tl, .fin k) := by
  obtain ⟨r, rest, rfl, hr⟩ := h
  rw [run_post k r _ hr, runQ_cons]
  simp [stepQ, run_fin]

/-! Single steps on digit symbols. -/

theorem step_pre_bit (st : Mode) (n : ℕ) (b : Bool) :
    stepQ (.pre st n) (bitS b) = (bitS b, .pre st n) := by cases b <;> rfl
theorem step_dec0 (idx : ℕ) (bor nz b : Bool) :
    stepQ (.dec idx bor false nz) (bitS b) = (bitS b, .dec idx bor true nz) := by
  cases b <;> rfl
theorem step_dec1 (idx : ℕ) (bor nz a : Bool) :
    stepQ (.dec idx bor true nz) (bitS a) =
      (bitS (if bor then !a else a), .dec idx (bor && !a) false (nz || if bor then !a else a)) := by
  cases a <;> cases bor <;> rfl
theorem step_term0 (idx : ℕ) (b : Bool) :
    stepQ (.term idx false) (bitS b) = (bitS b, .term idx true) := by cases b <;> rfl
theorem step_term1 (idx : ℕ) :
    stepQ (.term idx true) (bitS false) = (bitS false, .term idx false) := rfl
theorem step_scan0 (k : PK) (nz b : Bool) :
    stepQ (.scan k false nz) (bitS b) = (bitS b, .scan k true nz) := by
  cases b <;> cases nz <;> rfl
theorem step_scan1 (k : PK) (nz a : Bool) :
    stepQ (.scan k true nz) (bitS a) = (bitS a, .scan k false (nz || a)) := by
  cases a <;> cases nz <;> rfl

/-- The `pre` phase skips unstarred counters. -/
theorem run_pre (st : Mode) (cnt : ℕ) (cs : List Ctr) (r : List Sym)
    (hc : cnt + cs.length ≤ 15) :
    runQ (.pre st cnt) (cbSyms cs ++ r) =
      (cbSyms cs ++ (runQ (.pre st (cnt + cs.length)) r).1,
        (runQ (.pre st (cnt + cs.length)) r).2) := by
  induction cs generalizing cnt with
  | nil => rfl
  | cons c cs ih =>
    have hbits : ∀ (d : Ctr) (r' : List Sym) (n : ℕ),
        runQ (.pre st n) (ctrSyms d ++ r') = (ctrSyms d ++ (runQ (.pre st n) r').1,
          (runQ (.pre st n) r').2) := by
      intro d r' n
      induction d with
      | nil => rfl
      | cons x d ihd =>
        obtain ⟨b, a⟩ := x
        simp only [ctrSyms, List.cons_append, runQ_cons, step_pre_bit, ihd]
    simp only [List.length_cons] at hc
    have hlt : ¬ 15 < cnt + 1 := by omega
    simp only [cbSyms, List.cons_append, List.append_assoc, runQ_cons, stepQ, kind_sS, hlt,
      if_false, sS_a4, Bool.not_false, if_true]
    rw [hbits, ih (cnt + 1) (by omega)]
    simp only [List.length_cons]
    rw [show cnt + 1 + cs.length = cnt + (cs.length + 1) by omega]

/-- The `dec` phase decrements a counter. -/
theorem run_dec (idx : ℕ) (c : Ctr) (bor nz : Bool) (r : List Sym) :
    runQ (.dec idx bor false nz) (ctrSyms c ++ r) =
      (ctrSyms (decGo bor c).1 ++
          (runQ (.dec idx (decGo bor c).2 false (nz || anyW (decGo bor c).1)) r).1,
        (runQ (.dec idx (decGo bor c).2 false (nz || anyW (decGo bor c).1)) r).2) := by
  induction c generalizing bor nz with
  | nil => simp [ctrSyms, decGo, anyW]
  | cons x c ih =>
    obtain ⟨b, a⟩ := x
    simp only [ctrSyms, List.cons_append, runQ_cons, step_dec0, step_dec1, decGo, anyW]
    rw [ih]
    simp only [Bool.or_assoc]

/-- The `term` phase copies a zero counter. -/
theorem run_term (idx : ℕ) (c : Ctr) (hz : anyW c = false) (r : List Sym) :
    runQ (.term idx false) (ctrSyms c ++ r) =
      (ctrSyms c ++ (runQ (.term idx false) r).1, (runQ (.term idx false) r).2) := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    obtain ⟨b, a⟩ := x
    simp only [anyW, Bool.or_eq_false_iff] at hz
    obtain ⟨ha, hc⟩ := hz
    subst ha
    simp only [ctrSyms, List.cons_append, runQ_cons, step_term0, step_term1, ih hc]

/-- The `scan` phase copies a counter and records a nonzero working digit. -/
theorem run_scan (k : PK) (c : Ctr) (nz : Bool) (r : List Sym) :
    runQ (.scan k false nz) (ctrSyms c ++ r) =
      (ctrSyms c ++ (runQ (.scan k false (nz || anyW c)) r).1,
        (runQ (.scan k false (nz || anyW c)) r).2) := by
  induction c generalizing nz with
  | nil => simp [ctrSyms, anyW]
  | cons x c ih =>
    obtain ⟨b, a⟩ := x
    simp only [ctrSyms, List.cons_append, runQ_cons, step_scan0, step_scan1, anyW]
    rw [ih]
    simp only [Bool.or_assoc]

/-- The unstarred counters after the current one, then the separator `S`,
start with an unmarked `S` followed by post-safe symbols. -/
theorem cb_sep (cs : List Ctr) (tl : List Sym) :
    ∃ m, cbSyms cs ++ sS false :: tl = sS false :: (m ++ tl) ∧ PostSafe m := by
  induction cs with
  | nil => exact ⟨[], rfl, fun s hs => by simp at hs⟩
  | cons c cs ih =>
    obtain ⟨m, hm, hs⟩ := ih
    refine ⟨ctrSyms c ++ sS false :: m, ?_, ?_⟩
    · simp only [cbSyms, List.cons_append, List.append_assoc, hm]
    · exact postSafe_append (postSafe_ctr c)
        (postSafe_append (l₁ := [sS false]) postSafe_sS_false hs)

/-! ## 4. One pass on a symbolic word -/

/-- **The TRAVEL word** of `trv.full_word`: `D D`, the unstarred counters
`pre`, the starred current counter `c`, the unstarred counters `post`, the
separator `S`, and the rest of the word `tl`. -/
def trvWord (x y : Bool) (pre : List Ctr) (c : Ctr) (post : List Ctr) (tl : List Sym) :
    List Sym :=
  [dS x, dS y] ++ (cbSyms pre ++ (sS true :: (ctrSyms c ++ (cbSyms post ++ sS false :: tl))))

/-- The word after a pass that erased the star and did not set another. -/
def trvWord0 (x y : Bool) (pre : List Ctr) (c : Ctr) (post : List Ctr) (tl : List Sym) :
    List Sym :=
  [dS x, dS y] ++ (cbSyms pre ++ (sS false :: (ctrSyms c ++ (cbSyms post ++ sS false :: tl))))

/-- The key a run ended with. -/
def finKey : Q → Option Key
  | .fin k => some k
  | _ => none

theorem run_head (μ : Mode) (x y : Bool) (r : List Sym) :
    runQ (.d μ false) ([dS x, dS y] ++ r) =
      ([dS x, dS y] ++ (runQ (.pre μ 0) r).1, (runQ (.pre μ 0) r).2) := by
  simp [runQ, stepQ]

/-- **A `D`-mode pass**: on the starred counter `c` (index `|pre| + 1 ≤ 15`)
with no final borrow (value `≥ 1`), the pass writes the decremented counter
and ends with `contD` if the result is nonzero, `contT` if it is zero. -/
theorem dec_pass (x y : Bool) (pre : List Ctr) (c : Ctr) (post : List Ctr) (tl : List Sym)
    (hpre : pre.length < 15) (hb : (decGo true c).2 = false) (htl : TailOK tl) :
    runQ (.d .D false) (trvWord x y pre c post tl) =
      (trvWord x y pre (decGo true c).1 post tl,
        .fin (if anyW (decGo true c).1 then .contD else .contT)) := by
  obtain ⟨m, hm, hms⟩ := cb_sep post tl
  have hlt : ¬ 15 < 0 + pre.length + 1 := by omega
  rw [trvWord, run_head .D x y, run_pre .D 0 pre _ (by omega), runQ_cons]
  simp only [stepQ, kind_sS, hlt, if_false, sS_a4, Bool.not_true, Bool.false_eq_true]
  rw [run_dec, hm, runQ_cons]
  simp only [stepQ, kind_sS, hb, Bool.false_or, sS_a4, Bool.or_false, if_false,
    Bool.false_eq_true]
  rw [run_post _ m tl hms, run_post_tail _ tl htl]
  simp [trvWord, hm]

/-- **A `T`-mode pass ending the stage at a TDN key**: on a zero counter whose
program key is `tdn*`, the pass erases the star and ends with that key. -/
theorem term_pass_tdn (x y : Bool) (pre : List Ctr) (c : Ctr) (post : List Ctr) (tl : List Sym)
    (k : PK) (hpre : pre.length < 15) (hz : anyW c = false)
    (hk : prog (pre.length + 1) = some k) (htdn : k.isTdn = true) (htl : TailOK tl) :
    runQ (.d .T false) (trvWord x y pre c post tl) =
      (trvWord0 x y pre c post tl, .fin (exitKey k false)) := by
  obtain ⟨m, hm, hms⟩ := cb_sep post tl
  have hlt : ¬ 15 < 0 + pre.length + 1 := by omega
  rw [trvWord, run_head .T x y, run_pre .T 0 pre _ (by omega), runQ_cons]
  simp only [stepQ, kind_sS, hlt, if_false, sS_a4, Bool.not_true, Bool.false_eq_true]
  rw [run_term _ c hz, hm, runQ_cons]
  simp only [stepQ, kind_sS, sS_a4, Bool.or_false, if_false, Nat.zero_add, hk, htdn, if_true,
    Bool.false_eq_true]
  rw [run_post _ m tl hms, run_post_tail _ tl htl]
  simp [trvWord0, hm]

/-- **A `T`-mode pass moving to the next counter**: on a zero counter whose
program key `k` is not a TDN key, the pass erases the star, stars the next
counter `c'`, and ends with `exitKey k (c' ≠ 0)`. -/
theorem term_pass_move (x y : Bool) (pre : List Ctr) (c c' : Ctr) (post : List Ctr)
    (tl : List Sym) (k : PK) (hpre : pre.length < 15) (hz : anyW c = false)
    (hk : prog (pre.length + 1) = some k) (htdn : k.isTdn = false) (htl : TailOK tl) :
    runQ (.d .T false) (trvWord x y pre c (c' :: post) tl) =
      (trvWord x y (pre ++ [c]) c' post tl, .fin (exitKey k (anyW c'))) := by
  obtain ⟨m, hm, hms⟩ := cb_sep post tl
  have hlt : ¬ 15 < 0 + pre.length + 1 := by omega
  rw [trvWord, run_head .T x y, run_pre .T 0 pre _ (by omega), runQ_cons]
  simp only [stepQ, kind_sS, hlt, if_false, sS_a4, Bool.not_true, Bool.false_eq_true]
  rw [run_term _ c hz]
  simp only [cbSyms, List.cons_append, List.append_assoc, runQ_cons]
  simp only [stepQ, kind_sS, sS_a4, Bool.or_false, if_false, Nat.zero_add, hk, htdn,
    Bool.false_eq_true]
  rw [run_scan, hm, runQ_cons]
  simp only [stepQ, kind_sS, if_false, Bool.false_or, Bool.false_eq_true]
  rw [run_post _ m tl hms, run_post_tail _ tl htl]
  simp [trvWord, cbSyms_append, cbSyms, hm]

/-! ## 5. The leg, by induction over passes -/

/-- The counter with pristine digits `pb` and working value `x`. -/
def ctrOf : List Bool → ℕ → Ctr
  | [], _ => []
  | b :: pb, x => (b, x % 2 == 1) :: ctrOf pb (x / 2)

/-- The working value of a counter that fits its width is nonzero iff some
working digit is `1`. -/
theorem anyW_ctrOf (pb : List Bool) (y : ℕ) (hy : y < 2 ^ pb.length) :
    anyW (ctrOf pb y) = decide (y ≠ 0) := by
  induction pb generalizing y with
  | nil => simp at hy; simp [ctrOf, anyW, hy]
  | cons b pb ih =>
    simp only [List.length_cons, pow_succ] at hy
    simp only [ctrOf, anyW]
    rw [ih (y / 2) (by omega)]
    by_cases h : y = 0
    · subst h; simp
    · have : y % 2 = 1 ∨ y / 2 ≠ 0 := by omega
      rcases this with h1 | h1 <;> simp [h, h1]

/-- **Binary decrement**: a counter of value `1 ≤ x < 2^w` decrements to the
counter of value `x - 1`, with no final borrow. -/
theorem decGo_ctrOf (pb : List Bool) (x : ℕ) (h1 : 1 ≤ x) (h2 : x < 2 ^ pb.length) :
    decGo true (ctrOf pb x) = (ctrOf pb (x - 1), false) := by
  induction pb generalizing x with
  | nil => simp at h2; omega
  | cons b pb ih =>
    simp only [List.length_cons, pow_succ] at h2
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have hq : 1 ≤ x / 2 := by omega
      have hb : (x % 2 == 1) = false := by simp [hx]
      have e1 : ((x - 1) % 2 == 1) = true := by simp; omega
      have e2 : (x - 1) / 2 = x / 2 - 1 := by omega
      simp only [ctrOf, decGo, hb, Bool.not_false, Bool.and_self, if_true, e1, e2]
      rw [ih (x / 2) hq (by omega)]
    · have hb : (x % 2 == 1) = true := by simp [hx]
      have e1 : ((x - 1) % 2 == 1) = false := by simp; omega
      have e2 : (x - 1) / 2 = x / 2 := by omega
      have hrest : ∀ c : Ctr, decGo false c = (c, false) := by
        intro c
        induction c with
        | nil => rfl
        | cons y c ihc => obtain ⟨b', a'⟩ := y; simp [decGo, ihc]
      simp only [ctrOf, decGo, hb, Bool.not_true, Bool.and_false, if_true, e1, e2, hrest]

/-- The mode of pass `i` of a stage with counter value `v`: `D` while the
counter is nonzero. -/
def modeAt (v i : ℕ) : Mode := if i < v then .D else .T

/-- The mode a `cont` key launches (`KEYS4`: `TRVcD → D`, `TRVcT → T`). -/
def keyMode : Key → Mode
  | .contT => .T
  | _ => .D

/-- The stage entry: counter value `v` in its stage's slot. -/
structure Stage where
  x : Bool
  y : Bool
  pre : List Ctr
  pb : List Bool
  post : List Ctr
  tl : List Sym

/-- The word of a stage when its counter holds `u`. -/
def Stage.word (S : Stage) (u : ℕ) : List Sym := trvWord S.x S.y S.pre (ctrOf S.pb u) S.post S.tl

/-- The leg state before pass `i`: the mode and the carried word, obtained by
running every earlier pass and taking the mode of its key. -/
def legState (S : Stage) (v : ℕ) : ℕ → Mode × List Sym
  | 0 => (modeAt v 0, S.word v)
  | i + 1 =>
    let r := runQ (.d (legState S v i).1 false) (legState S v i).2
    (keyMode ((finKey r.2).getD .contD), r.1)

/-- The key of pass `i`. -/
def legKey (S : Stage) (v i : ℕ) : Option Key :=
  finKey (runQ (.d (legState S v i).1 false) (legState S v i).2).2

/-- The facts of a stage entry. -/
structure StageOK (S : Stage) (v : ℕ) : Prop where
  pre_lt : S.pre.length < 15
  /-- The control block has fifteen counters (`trv.NCNT`). -/
  total : S.pre.length + 1 + S.post.length = 15
  fits : v < 2 ^ S.pb.length
  tail : TailOK S.tl

/-- **The decrement passes**: before pass `i < v` the leg is in mode `D` on
the word of value `v - i`, and pass `i` emits `contD` (`v - i - 1 ≠ 0`) or
`contT` (`= 0`), writing the word of value `v - i - 1`. -/
theorem leg_run (S : Stage) (v : ℕ) (hS : StageOK S v) :
    ∀ i, i ≤ v → legState S v i = (modeAt v i, S.word (v - i))
  | 0, _ => rfl
  | i + 1, h => by
    have ih := leg_run S v hS i (by omega)
    have hpass := dec_pass S.x S.y S.pre (ctrOf S.pb (v - i)) S.post S.tl hS.pre_lt
      (by rw [decGo_ctrOf _ _ (by omega) (lt_of_le_of_lt (by omega) hS.fits)])
      hS.tail
    rw [decGo_ctrOf _ _ (by omega) (lt_of_le_of_lt (by omega) hS.fits),
      anyW_ctrOf _ _ (lt_of_le_of_lt (by omega) hS.fits)] at hpass
    have hmi : modeAt v i = .D := by simp [modeAt]; omega
    simp only [legState, ih, hmi]
    rw [show (Stage.word S (v - i)) = trvWord S.x S.y S.pre (ctrOf S.pb (v - i)) S.post S.tl
      from rfl, hpass]
    simp only [finKey, Option.getD_some]
    refine Prod.ext ?_ ?_
    · by_cases h0 : v - i - 1 = 0
      · have : ¬ i + 1 < v := by omega
        simp [h0, keyMode, modeAt, this]
      · have : i + 1 < v := by omega
        simp [h0, keyMode, modeAt, this]
    · show trvWord _ _ _ _ _ _ = trvWord _ _ _ _ _ _
      rw [show v - i - 1 = v - (i + 1) by omega]

/-- **Keys of the decrement passes**: pass `i < v` emits `cont`, `contT`
exactly on the pass whose result is zero. -/
theorem leg_keys_cont (S : Stage) (v : ℕ) (hS : StageOK S v) (i : ℕ) (hi : i < v) :
    legKey S v i = some (if v - i - 1 ≠ 0 then .contD else .contT) := by
  rw [legKey, leg_run S v hS i hi.le]
  have hmi : modeAt v i = .D := by simp [modeAt, hi]
  have hpass := dec_pass S.x S.y S.pre (ctrOf S.pb (v - i)) S.post S.tl hS.pre_lt
    (by rw [decGo_ctrOf _ _ (by omega) (lt_of_le_of_lt (by omega) hS.fits)]) hS.tail
  rw [decGo_ctrOf _ _ (by omega) (lt_of_le_of_lt (by omega) hS.fits),
    anyW_ctrOf _ _ (lt_of_le_of_lt (by omega) hS.fits)] at hpass
  simp only [hmi]
  rw [show (Stage.word S (v - i)) = trvWord S.x S.y S.pre (ctrOf S.pb (v - i)) S.post S.tl
    from rfl, hpass]
  by_cases h0 : v - i - 1 = 0 <;> simp [finKey, h0]

/-- The zero counter of width `w`. -/
theorem anyW_ctrOf_zero (pb : List Bool) : anyW (ctrOf pb 0) = false := by
  induction pb with
  | nil => rfl
  | cons b pb ih => simp [ctrOf, anyW, ih]

/-- **The exit pass, TDN key**: pass `v` emits the stage's TDN key. -/
theorem leg_key_exit_tdn (S : Stage) (v : ℕ) (hS : StageOK S v) (k : PK)
    (hk : prog (S.pre.length + 1) = some k) (htdn : k.isTdn = true) :
    legKey S v v = some (exitKey k false) := by
  rw [legKey, leg_run S v hS v le_rfl]
  have hmv : modeAt v v = .T := by simp [modeAt]
  simp only [hmv, Nat.sub_self]
  rw [show (Stage.word S 0) = trvWord S.x S.y S.pre (ctrOf S.pb 0) S.post S.tl from rfl,
    term_pass_tdn _ _ _ _ _ _ k hS.pre_lt (anyW_ctrOf_zero _) hk htdn hS.tail]
  rfl

/-- **The exit pass, next stage**: pass `v` emits `exitKey k (c' ≠ 0)` for
the stage's program key `k` and the next counter `c'`, and stars `c'`. -/
theorem leg_key_exit_move (S : Stage) (v : ℕ) (hS : StageOK S v) (k : PK) (c' : Ctr)
    (post' : List Ctr) (hpost : S.post = c' :: post')
    (hk : prog (S.pre.length + 1) = some k) (htdn : k.isTdn = false) :
    legKey S v v = some (exitKey k (anyW c')) ∧
      (runQ (.d (legState S v v).1 false) (legState S v v).2).1 =
        trvWord S.x S.y (S.pre ++ [ctrOf S.pb 0]) c' post' S.tl := by
  rw [legKey, leg_run S v hS v le_rfl]
  have hmv : modeAt v v = .T := by simp [modeAt]
  simp only [hmv, Nat.sub_self]
  rw [show (Stage.word S 0) = trvWord S.x S.y S.pre (ctrOf S.pb 0) S.post S.tl from rfl, hpost,
    term_pass_move _ _ _ _ _ _ _ k hS.pre_lt (anyW_ctrOf_zero _) hk htdn hS.tail]
  exact ⟨rfl, rfl⟩

/-! ## 6. Transfer to the 649-row table, modulo one codebook fact -/

/-- Run the table over bits: outputs and final state. -/
def tRun : State → List Bool → List Bool × State
  | s, [] => ([], s)
  | s, b :: l => (written s b :: (tRun (step s b) l).1, (tRun (step s b) l).2)

theorem tRun_append (s : State) (l₁ l₂ : List Bool) :
    tRun s (l₁ ++ l₂) = ((tRun s l₁).1 ++ (tRun (tRun s l₁).2 l₂).1, (tRun (tRun s l₁).2 l₂).2) := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons b l ih => simp [tRun, ih]

/-- The states `trv.build` explores: from `("D", st, 0)`, by non-failing
symbols. -/
inductive Reach : Q → Prop
  | start (μ : Mode) : Reach (.d μ false)
  | next {q : Q} (s : Sym) : Reach q → (stepQ q s).2 ≠ .bad → Reach (stepQ q s).2

/-- **The TRAVEL control codebook** (the one carried fact about the generated
table).  There is a map `φ` from the structural states to the 649 table
states such that: the header state `initial μ` reads the leading `1`, echoes
it and goes to `φ (d μ false)` (`trv.build`'s `H` states); from every reachable
state, every symbol that does not fail is read by the table bit by bit with
exactly the structural output symbol, landing on `φ` of the structural
successor (`trv.build`'s `"output mismatch"` assertion, preserved by the
minimisation); and `φ (fin k)` is a final state of live key `k`
(`key_of_final`).  This is the statement `gen_travel_trv_r5_control.py`
establishes when it emits the table. -/
def TrvCodebook : Prop :=
  ∃ φ : Q → State,
    (∀ μ : Mode, written (initial μ) true = true ∧ step (initial μ) true = φ (.d μ false)) ∧
    (∀ (q : Q) (s : Sym), Reach q → (stepQ q s).2 ≠ .bad →
      tRun (φ q) s.bits = ((stepQ q s).1.bits, φ (stepQ q s).2)) ∧
    (∀ k : Key, finalKey (φ (.fin k)) = some (.live k))

/-- Bits of a symbol list. -/
def symBits (l : List Sym) : List Bool := l.flatMap Sym.bits

theorem stepQ_bad (s : Sym) : stepQ .bad s = (s, .bad) := rfl

theorem runQ_bad (l : List Sym) : (runQ .bad l).2 = .bad := by
  induction l with
  | nil => rfl
  | cons s l ih => simpa [runQ, stepQ_bad] using ih

/-- Under the codebook, the table simulates every non-failing structural run. -/
theorem tRun_sim (φ : Q → State)
    (hφ : ∀ (q : Q) (s : Sym), Reach q → (stepQ q s).2 ≠ .bad →
      tRun (φ q) s.bits = ((stepQ q s).1.bits, φ (stepQ q s).2)) :
    ∀ (l : List Sym) (q : Q), Reach q → (runQ q l).2 ≠ .bad →
      tRun (φ q) (symBits l) = (symBits (runQ q l).1, φ (runQ q l).2)
  | [], _, _, _ => rfl
  | s :: l, q, hq, hne => by
    have hs : (stepQ q s).2 ≠ .bad := by
      intro hb
      apply hne
      rw [runQ_cons]
      simp only
      rw [hb]
      exact runQ_bad l
    have ih := tRun_sim φ hφ l (stepQ q s).2 (Reach.next s hq hs)
      (by rw [runQ_cons] at hne; exact hne)
    simp only [symBits, List.flatMap_cons] at ih ⊢
    rw [tRun_append, hφ q s hq hs, ih, runQ_cons]
    rfl

/-- **One pass in the table**: under the codebook, if the structural pass in
mode `μ` on the word `l` ends with key `k`, the table started at the header
state `initial μ` on `1 · bits l` outputs `1 · bits` of the structural output
and ends at a final state of live key `k`. -/
theorem table_pass (hC : TrvCodebook) (μ : Mode) (l : List Sym) (k : Key)
    (hk : (runQ (.d μ false) l).2 = .fin k) :
    (tRun (initial μ) (true :: symBits l)).1 = true :: symBits (runQ (.d μ false) l).1 ∧
      finalKey (tRun (initial μ) (true :: symBits l)).2 = some (.live k) := by
  obtain ⟨φ, h0, h1, h2⟩ := hC
  have hsim := tRun_sim φ h1 l (.d μ false) (Reach.start μ) (by rw [hk]; simp)
  have e : tRun (initial μ) (true :: symBits l) =
      (true :: symBits (runQ (.d μ false) l).1, φ (.fin k)) := by
    simp only [tRun, (h0 μ).1, (h0 μ).2, hsim, hk]
  rw [e]
  exact ⟨rfl, h2 k⟩

/-- The key of pass `i` read in the table. -/
def tableKey (S : Stage) (v i : ℕ) : Option FinalKey :=
  finalKey (tRun (initial (legState S v i).1) (true :: symBits (legState S v i).2)).2

/-- **The whole leg in the table** (modulo `TrvCodebook`): for a stage with
counter value `v`, the table's final key of pass `i < v` is `cont` (`contD`
while the decremented counter is nonzero, `contT` on the pass reaching zero),
and every pass writes the next pass's word. -/
theorem leg_keys_table (hC : TrvCodebook) (S : Stage) (v : ℕ) (hS : StageOK S v) (i : ℕ)
    (hi : i < v) :
    tableKey S v i = some (.live (if v - i - 1 ≠ 0 then .contD else .contT)) ∧
      (tRun (initial (legState S v i).1) (true :: symBits (legState S v i).2)).1 =
        true :: symBits (legState S v (i + 1)).2 := by
  have hk := leg_keys_cont S v hS i hi
  unfold legKey at hk
  have hfin : (runQ (.d (legState S v i).1 false) (legState S v i).2).2 =
      .fin (if v - i - 1 ≠ 0 then .contD else .contT) := by
    revert hk
    cases (runQ (.d (legState S v i).1 false) (legState S v i).2).2 <;> simp [finKey]
  obtain ⟨h1, h2⟩ := table_pass hC _ _ _ hfin
  exact ⟨h2, h1⟩

/-- **The exit pass in the table, TDN stage** (modulo `TrvCodebook`). -/
theorem leg_exit_tdn_table (hC : TrvCodebook) (S : Stage) (v : ℕ) (hS : StageOK S v) (k : PK)
    (hk : prog (S.pre.length + 1) = some k) (htdn : k.isTdn = true) :
    tableKey S v v = some (.live (exitKey k false)) := by
  have h := leg_key_exit_tdn S v hS k hk htdn
  unfold legKey at h
  have hfin : (runQ (.d (legState S v v).1 false) (legState S v v).2).2 =
      .fin (exitKey k false) := by
    revert h
    cases (runQ (.d (legState S v v).1 false) (legState S v v).2).2 <;> simp [finKey]
  exact (table_pass hC _ _ _ hfin).2

/-- **The exit pass in the table, next stage** (modulo `TrvCodebook`): the
key is `exitKey k (c' ≠ 0)` and the output word stars the next counter. -/
theorem leg_exit_move_table (hC : TrvCodebook) (S : Stage) (v : ℕ) (hS : StageOK S v)
    (k : PK) (c' : Ctr) (post' : List Ctr) (hpost : S.post = c' :: post')
    (hk : prog (S.pre.length + 1) = some k) (htdn : k.isTdn = false) :
    tableKey S v v = some (.live (exitKey k (anyW c'))) ∧
      (tRun (initial (legState S v v).1) (true :: symBits (legState S v v).2)).1 =
        true :: symBits (trvWord S.x S.y (S.pre ++ [ctrOf S.pb 0]) c' post' S.tl) := by
  obtain ⟨h, hw⟩ := leg_key_exit_move S v hS k c' post' hpost hk htdn
  unfold legKey at h
  have hfin : (runQ (.d (legState S v v).1 false) (legState S v v).2).2 =
      .fin (exitKey k (anyW c')) := by
    revert h
    cases (runQ (.d (legState S v v).1 false) (legState S v v).2).2 <;> simp [finKey]
  obtain ⟨h1, h2⟩ := table_pass hC _ _ _ hfin
  exact ⟨h2, by rw [h1, hw]⟩

/-! ## 7. The leg lengths -/

/-- **The leg lengths**: a stage whose counter holds the solved
`ScaleR5.counters` value has exactly that many `cont` passes before its exit
pass; for chain 0 these are `2h+1-R` and `2`, for chain 1 `h-R+1`, `h+4`, `2`,
for chain 3 `h-R+3`, `3`, `3`, `h+15`, `2`. -/
theorem chain_leg_lengths (n w wh : ℕ) :
    Tile.Section4.Round3.ScaleR5.counters n w wh 0 =
        [2 * Tile.Section4.Round3.ScaleR5.height n w wh + 1 -
          Tile.Section4.Round3.ScaleR5.passRows n, 2] ∧
      Tile.Section4.Round3.ScaleR5.counters n w wh 1 =
        [Tile.Section4.Round3.ScaleR5.height n w wh - Tile.Section4.Round3.ScaleR5.passRows n + 1,
          Tile.Section4.Round3.ScaleR5.height n w wh + 4, 2] ∧
      Tile.Section4.Round3.ScaleR5.counters n w wh 3 =
        [Tile.Section4.Round3.ScaleR5.height n w wh - Tile.Section4.Round3.ScaleR5.passRows n + 3,
          3, 3, Tile.Section4.Round3.ScaleR5.height n w wh + 15, 2] :=
  ⟨rfl, rfl, rfl⟩

/-- **The leg theorem** (modulo `TrvCodebook`): on a stage whose counter holds
`m` (the leg length, e.g. `2h+1-R` for chain 0's first stage), passes
`0 … m-1` emit `cont` in the table and pass `m` emits the stage's exit key. -/
theorem leg_theorem (hC : TrvCodebook) (S : Stage) (m : ℕ) (hS : StageOK S m) (k : PK)
    (hk : prog (S.pre.length + 1) = some k) :
    (∀ i < m, ∃ μ : Bool, tableKey S m i = some (.live (bif μ then .contD else .contT))) ∧
      ∃ nz, tableKey S m m = some (.live (exitKey k nz)) := by
  refine ⟨fun i hi => ⟨decide (m - i - 1 ≠ 0), ?_⟩, ?_⟩
  · rw [(leg_keys_table hC S m hS i hi).1]
    by_cases h : m - i - 1 = 0 <;> simp [h]
  · cases htdn : k.isTdn
    · cases hpost : S.post with
      | nil =>
        have h14 : S.pre.length = 14 := by have := hS.total; rw [hpost] at this; simp at this; omega
        rw [h14] at hk
        simp only [prog, Option.some.injEq] at hk
        subst hk
        simp [PK.isTdn] at htdn
      | cons c' post' =>
        exact ⟨anyW c', (leg_exit_move_table hC S m hS k c' post' hpost hk htdn).1⟩
    · exact ⟨false, leg_exit_tdn_table hC S m hS k hk htdn⟩

#print axioms dec_pass
#print axioms term_pass_tdn
#print axioms term_pass_move
#print axioms leg_run
#print axioms leg_keys_cont
#print axioms leg_key_exit_tdn
#print axioms leg_key_exit_move
#print axioms table_pass
#print axioms leg_keys_table
#print axioms leg_exit_tdn_table
#print axioms leg_exit_move_table
#print axioms chain_leg_lengths
#print axioms leg_theorem

end Tile.Section4.Round3.R5TravelRouteOK
