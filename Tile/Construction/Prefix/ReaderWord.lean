/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReaderDriver
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# The word layer of Q6SER: working digits restored, marks cleared

The Q6SER driver `qdelta` (emitted from `probe6_serializer_prefix.drv_build`,
i.e. the causal bit reader of `pfx_semantics.transition`) reads the delivered
word six bits per symbol.  In the counter block of the word ABI (ROUND3 §1.6,
R5 §1: `CB = (S c₁)(S c₂) … (S c₁₅)`, each counter a list of digit pairs
`(b a)` — pristine digit, working digit — and each digit one symbol `BIT v =
000 0 v 0`), the driver

* copies every separator `S m = 000 1 m 0` as the unmarked `S 0`
  (the mark `m` is cleared), and
* copies every pristine digit `b` and writes the working digit as `b`
  (restoration `a := b`).

`counterBlock_restore` states this for the whole block, from the `MARK` state
(which reads the first separator) to the `BODY` state after the separator that
closes the fifteenth counter, for arbitrary widths and arbitrary input
digits.  Its only finite inputs are single-symbol facts about `qdelta`,
decided on the emitted table.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.Q6serGen

/-- The run of the Q6SER driver over a bit string: `(written bits, final state)`. -/
def qrun : QState → List Bool → List Bool × QState
  | s, [] => ([], s)
  | s, b :: w => ((qdelta s b).1 :: (qrun (qdelta s b).2 w).1, (qrun (qdelta s b).2 w).2)

theorem qrun_append (s : QState) (u v : List Bool) :
    qrun s (u ++ v) = ((qrun s u).1 ++ (qrun (qrun s u).2 v).1, (qrun (qrun s u).2 v).2) := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih =>
      simp only [List.cons_append, qrun, ih, List.cons_append]

/-- The symbol `BIT v = 000 0 v 0` of a digit. -/
def bitSym (v : Bool) : List Bool := [false, false, false, false, v, false]

/-- The separator `S m = 000 1 m 0`, marked when `m = true`. -/
def sepSym (m : Bool) : List Bool := [false, false, false, true, m, false]

/-- A counter as written in the word: its digit pairs `(pristine, working)`. -/
def pairsIn (c : List (Bool × Bool)) : List Bool :=
  c.flatMap fun p => bitSym p.1 ++ bitSym p.2

/-- The same counter restored: every working digit equal to its pristine digit. -/
def pairsOut (c : List (Bool × Bool)) : List Bool :=
  c.flatMap fun p => bitSym p.1 ++ bitSym p.1

/-- Counters `i+1, i+2, …` as written: marked separator, then digit pairs. -/
def fieldsIn (fs : List (Bool × List (Bool × Bool))) : List Bool :=
  fs.flatMap fun f => sepSym f.1 ++ pairsIn f.2

/-- The same counters restored, separators unmarked. -/
def fieldsOut (fs : List (Bool × List (Bool × Bool))) : List Bool :=
  fs.flatMap fun f => sepSym false ++ pairsOut f.2

/-! ## Single-symbol facts (decided on the emitted table) -/

/-- In counter `i`, one digit pair `(β, α)` is written `(β, β)`. -/
theorem pair_table : ∀ i, i < 16 → 1 ≤ i → ∀ β α : Bool,
    qrun (qB i) (bitSym β ++ bitSym α) = (bitSym β ++ bitSym β, qB i) := by
  decide +kernel

theorem pair_step (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ 15) (β α : Bool) :
    qrun (qB i) (bitSym β ++ bitSym α) = (bitSym β ++ bitSym β, qB i) :=
  pair_table i (by omega) hi β α

/-- A separator after counter `i < 15` is copied unmarked and opens counter `i + 1`. -/
theorem sep_table : ∀ i, i < 15 → 1 ≤ i → ∀ m : Bool,
    qrun (qB i) (sepSym m) = (sepSym false, qB (i + 1)) := by
  decide +kernel

theorem sep_step (i : Nat) (hi : 1 ≤ i) (hi' : i < 15) (m : Bool) :
    qrun (qB i) (sepSym m) = (sepSym false, qB (i + 1)) :=
  sep_table i hi' hi m

/-- The first separator (read in the `MARK` state) is copied unmarked. -/
theorem mark_step : ∀ m : Bool, qrun qMark (sepSym m) = (sepSym false, qB 1) := by
  decide +kernel

/-- The unmarked separator after counter `15` closes the block. -/
theorem last_step : qrun (qB 15) (sepSym false) = (sepSym false, qBody) := by
  decide +kernel

/-! ## Counters and blocks -/

/-- **One counter is restored**: from the state of counter `i`, any list of
digit pairs is written with every working digit equal to its pristine digit,
and the driver stays in counter `i`. -/
theorem counter_restore (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ 15) :
    ∀ c : List (Bool × Bool), qrun (qB i) (pairsIn c) = (pairsOut c, qB i) := by
  intro c
  induction c with
  | nil => rfl
  | cons p c ih =>
      have hin : pairsIn (p :: c) = (bitSym p.1 ++ bitSym p.2) ++ pairsIn c := by
        simp [pairsIn]
      have hout : pairsOut (p :: c) = (bitSym p.1 ++ bitSym p.1) ++ pairsOut c := by
        simp [pairsOut]
      rw [hin, hout, qrun_append, pair_step i hi hi' p.1 p.2]
      simp only [ih]

/-- Counters `i+1 .. i+k` (each a marked or unmarked separator and a counter),
read from the state of counter `i`, are written restored and unmarked. -/
theorem fields_restore :
    ∀ (fs : List (Bool × List (Bool × Bool))) (i : Nat), 1 ≤ i → i + fs.length ≤ 15 →
      qrun (qB i) (fieldsIn fs) = (fieldsOut fs, qB (i + fs.length)) := by
  intro fs
  induction fs with
  | nil => intro i _ _; rfl
  | cons f fs ih =>
      intro i hi hlen
      simp only [List.length_cons] at hlen
      have hin : fieldsIn (f :: fs) = sepSym f.1 ++ (pairsIn f.2 ++ fieldsIn fs) := by
        simp [fieldsIn]
      have hout : fieldsOut (f :: fs) = sepSym false ++ (pairsOut f.2 ++ fieldsOut fs) := by
        simp [fieldsOut]
      rw [hin, hout, qrun_append, sep_step i hi (by omega) f.1]
      simp only
      rw [qrun_append, counter_restore (i + 1) (by omega) (by omega) f.2]
      simp only
      rw [ih (i + 1) (by omega) (by omega)]
      simp only [List.length_cons]
      refine Prod.ext rfl ?_
      simp only
      congr 1
      omega

/-- **The counter block is restored (`a := b`, marks cleared).**  For every
first counter `c₁` with separator mark `m`, and every fourteen further counters
`fs` (each with its own separator mark), the Q6SER driver entering the block in
the `MARK` state writes the block with every separator unmarked and every
working digit equal to its pristine digit, and leaves it in the `BODY` state.
Widths and digits are arbitrary. -/
theorem counterBlock_restore (m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14) :
    qrun qMark (sepSym m ++ pairsIn c ++ fieldsIn fs ++ sepSym false) =
      (sepSym false ++ pairsOut c ++ fieldsOut fs ++ sepSym false, qBody) := by
  rw [qrun_append, qrun_append, qrun_append, mark_step m]
  simp only
  rw [counter_restore 1 le_rfl (by omega) c]
  simp only
  rw [fields_restore fs 1 le_rfl (by omega), hfs]
  simp only
  rw [last_step]

#print axioms counterBlock_restore

end Tile.Construction.Prefix.ReaderWord
