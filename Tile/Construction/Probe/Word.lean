/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReaderWord

@[expose] public section


/-!
# The word layer of PROBE6: one pass decrements the counted probe word

R4 §6.4: the Q6 row carries the probe projection `1 · S · P · S · E`, the
value field `P` a list of digits (least significant first, each digit one
symbol `BIT v`).  The PROBE6 driver `pdelta` (emitted from
`probe6_runtime.driver`) copies the separators and the end symbol, and
subtracts one from `P` with a ripple borrow: the first digit is read with
borrow `1`, a digit `v` read with borrow `c` is written `v xor c`, and the
borrow continues as `c ∧ ¬ v`.  The pass ends in `pDone c` with the final
borrow `c`; its reset key is `continue` for `c = false` (the value was
nonzero) and `terminal` for `c = true` (the value was zero, it wraps).

`probe_pass_word` states this for every nonempty value field;
`probe_rows` iterates it: from the value `v` the probe makes exactly `v`
continue passes and then one terminal pass.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.Word

open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Prefix.ReaderWord (bitSym sepSym)

/-- The run of the PROBE6 driver over a bit string: `(written bits, final state)`. -/
def prun : PState → List Bool → List Bool × PState
  | s, [] => ([], s)
  | s, b :: w => ((pdelta s b).1 :: (prun (pdelta s b).2 w).1, (prun (pdelta s b).2 w).2)

theorem prun_append (s : PState) (u v : List Bool) :
    prun s (u ++ v) = ((prun s u).1 ++ (prun (prun s u).2 v).1, (prun (prun s u).2 v).2) := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append, prun, ih]

/-- The end symbol `E = 001 000`. -/
def endSym : List Bool := [false, false, true, false, false, false]

/-- The probe word with value field `ds` (least significant digit first). -/
def probeWord (ds : List Bool) : List Bool :=
  true :: (sepSym false ++ ds.flatMap bitSym ++ sepSym false ++ endSym)

/-- Every value digit contributes six bits to the probe word. -/
private theorem probeDigits_length (ds : List Bool) :
    (ds.flatMap bitSym).length = 6 * ds.length := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
      cases b <;> simp [bitSym] <;> omega

/-- A probe word has one launch bit, three six-bit framing symbols, and six
bits per value digit. -/
@[simp] theorem probeWord_length (ds : List Bool) :
    (probeWord ds).length = 19 + 6 * ds.length := by
  simp only [probeWord, List.length_cons, List.length_append]
  rw [probeDigits_length]
  simp only [sepSym, endSym, List.length_cons, List.length_nil]
  omega

/-- The ripple-borrow decrement: digits written and final borrow. -/
def decr : Bool → List Bool → List Bool × Bool
  | c, [] => ([], c)
  | c, v :: ds => (xor v c :: (decr (c && !v) ds).1, (decr (c && !v) ds).2)

/-! ## Single-symbol facts (decided on the emitted table) -/

theorem digit_step : ∀ c seen v : Bool, (c = true ∨ seen = true) →
    prun (pP c seen) (bitSym v) = (bitSym (xor v c), pP (c && !v) true) := by
  decide +kernel

theorem head_step :
    prun pInitial ([true] ++ sepSym false) = ([true] ++ sepSym false, pP true false) := by
  decide +kernel

theorem close_step : ∀ c : Bool,
    prun (pP c true) (sepSym false ++ endSym) = (sepSym false ++ endSym, pDone c) := by
  decide +kernel

theorem key_done : pkey (pDone false) = .cont ∧ pkey (pDone true) = .term := by
  decide

/-! ## The value field -/

theorem digits_run : ∀ (ds : List Bool) (c seen : Bool), (c = true ∨ seen = true) →
    prun (pP c seen) (ds.flatMap bitSym) =
      ((decr c ds).1.flatMap bitSym, pP (decr c ds).2 (seen || !ds.isEmpty)) := by
  intro ds
  induction ds with
  | nil => intro c seen _; simp [prun, decr]
  | cons v ds ih =>
      intro c seen h
      rw [List.flatMap_cons, prun_append, digit_step c seen v h]
      simp only
      rw [ih (c && !v) true (Or.inr rfl)]
      simp [decr]

/-- **One PROBE6 pass on the word layer.**  On the probe word with a nonempty
value field `ds`, the driver writes the probe word of the decremented field and
ends in `pDone` of the final borrow. -/
theorem probe_pass_word (ds : List Bool) (hds : ds ≠ []) :
    prun pInitial (probeWord ds) = (probeWord (decr true ds).1, pDone (decr true ds).2) := by
  have hw : probeWord ds =
      ([true] ++ sepSym false) ++ (ds.flatMap bitSym ++ (sepSym false ++ endSym)) := by
    simp [probeWord]
  have hw' : probeWord (decr true ds).1 =
      ([true] ++ sepSym false) ++ ((decr true ds).1.flatMap bitSym ++
          (sepSym false ++ endSym)) := by
    simp [probeWord]
  rw [hw, hw', prun_append, head_step]
  simp only
  rw [prun_append, digits_run ds true false (Or.inl rfl)]
  simp only
  have hne : (false || !ds.isEmpty) = true := by
    cases ds with
    | nil => exact absurd rfl hds
    | cons _ _ => rfl
  rw [hne, close_step]

/-! ## Values -/

/-- The value of a digit list, least significant first. -/
def val : List Bool → Nat
  | [] => 0
  | v :: ds => (if v then 1 else 0) + 2 * val ds

theorem decr_length : ∀ (c : Bool) (ds : List Bool), (decr c ds).1.length = ds.length := by
  intro c ds
  induction ds generalizing c with
  | nil => rfl
  | cons v ds ih => simp [decr, ih]

/-- The decrement with borrow: `val` of the written field plus the borrow-out
times `2 ^ width` equals `val` of the read field minus the borrow-in, plus
`2 ^ width` when it wraps. -/
theorem decr_val : ∀ (c : Bool) (ds : List Bool),
    val (decr c ds).1 + (if c then 1 else 0) =
      val ds + (if (decr c ds).2 then 2 ^ ds.length else 0) := by
  intro c ds
  induction ds generalizing c with
  | nil => cases c <;> simp [decr, val]
  | cons v ds ih =>
      have h := ih (c && !v)
      simp only [decr, val, List.length_cons, pow_succ]
      cases hB : (decr (c && !v) ds).2 <;> simp only [hB] at h ⊢ <;>
        cases c <;> cases v <;> (try simp at h ⊢) <;> omega

/-- A nonzero field is decremented without wrap (key `continue`); the zero
field wraps (key `terminal`). -/
theorem decr_true (ds : List Bool) :
    val (decr true ds).1 + 1 = val ds + (if (decr true ds).2 then 2 ^ ds.length else 0) :=
  by simpa using decr_val true ds

theorem val_lt (ds : List Bool) : val ds < 2 ^ ds.length := by
  induction ds with
  | nil => simp [val]
  | cons v ds ih => cases v <;> simp [val, pow_succ] <;> omega

theorem borrow_iff_zero (ds : List Bool) : (decr true ds).2 = true ↔ val ds = 0 := by
  have h := decr_true ds
  have hl := val_lt (decr true ds).1
  rw [decr_length] at hl
  constructor
  · intro hb; rw [hb] at h; simp at h; omega
  · intro hz
    by_contra hb
    simp only [Bool.not_eq_true] at hb
    rw [hb] at h; simp at h; omega

/-! ## The rows of the probe -/

/-- The word written by the `k`-th probe pass (`k = 0`: the input). -/
def rowWord (ds : List Bool) : Nat → List Bool
  | 0 => ds
  | k + 1 => (decr true (rowWord ds k)).1

theorem rowWord_length (ds : List Bool) : ∀ k, (rowWord ds k).length = ds.length := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [rowWord, decr_length, ih]

/-- Every generation keeps the initial probe word's station count. -/
@[simp] theorem probeRow_length (ds : List Bool) (k : ℕ) :
    (probeWord (rowWord ds k)).length = 19 + 6 * ds.length := by
  simp only [probeWord_length, rowWord_length]

theorem rowWord_val (ds : List Bool) : ∀ k, k ≤ val ds → val (rowWord ds k) = val ds - k := by
  intro k
  induction k with
  | zero => intro _; simp [rowWord]
  | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hne : val (rowWord ds k) ≠ 0 := by omega
      have hb : (decr true (rowWord ds k)).2 = false := by
        cases hbb : (decr true (rowWord ds k)).2
        · rfl
        · exact absurd ((borrow_iff_zero _).1 hbb) hne
      have h := decr_true (rowWord ds k)
      rw [hb] at h
      simp only [rowWord]
      simp at h
      omega

/-- **The probe makes exactly `val ds` continue passes and then one terminal
pass.**  Pass `k` (reading `rowWord ds k`) ends with key `continue` for
`k < val ds` and with key `terminal` for `k = val ds`. -/
theorem probe_rows (ds : List Bool) (hds : ds ≠ []) (k : Nat) (hk : k ≤ val ds) :
    (prun pInitial (probeWord (rowWord ds k))).1 = probeWord (rowWord ds (k + 1)) ∧
    pkey (prun pInitial (probeWord (rowWord ds k))).2 = (if k < val ds then .cont else .term) := by
  have hne : rowWord ds k ≠ [] := by
    intro h
    have := rowWord_length ds k
    rw [h] at this
    exact hds (List.length_eq_zero_iff.mp this.symm)
  rw [probe_pass_word _ hne]
  refine ⟨rfl, ?_⟩
  have hv := rowWord_val ds k hk
  by_cases hlt : k < val ds
  · rw [if_pos hlt]
    have hb : (decr true (rowWord ds k)).2 = false := by
      cases hbb : (decr true (rowWord ds k)).2
      · rfl
      · have := (borrow_iff_zero _).1 hbb; omega
    simp only [hb, key_done.1]
  · rw [if_neg hlt]
    have hb : (decr true (rowWord ds k)).2 = true := (borrow_iff_zero _).2 (by omega)
    simp only [hb, key_done.2]

#print axioms probe_pass_word
#print axioms probe_rows
#print axioms probeWord_length
#print axioms probeRow_length

end Tile.Construction.Probe.Word
