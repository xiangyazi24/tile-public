/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Bits
public import Mathlib.Tactic

@[expose] public section


/-!
# Fixed-width binary decrement, as pure arithmetic

This module is the arithmetic kernel of the parametric counter probe behind
Meunier et al. §4.2.3 (paper p. 29, extracted lines 1346--1356). It mentions no
lattice coordinate, no tile, and no aTAM notion: everything here is a statement
about `List Bool` and `ℕ`, so that the later geometric and dynamic layers can
cite arithmetic facts without circularity.

**Certified reimplementation, not a transcription.** The source sentence says
only that a logarithmic-width binary counter "counts down, beginning from the
value `h` … to `0`", and delegates the counter itself to references [17,18].
Neither the paper nor those references supply the definitions, the borrow
convention, or the theorems below; they are reconstructed here and certified.
Nothing in this file is offered as an erratum against the paper.

## Conventions, frozen here and used by every later module

* A word has **exactly** `width` bits, and `width ≥ 1` in every layout that
  consumes this file. Words are `List Bool` of length `width`.
* Logical bit `0` is the **least significant** bit (little-endian lists).
* **Leading zeroes are binary padding.** They are a property of the numeral,
  and are unrelated to the *spatial* padding of the later geometry, which is a
  different notion with a different name and a different type
  (`Layout.spatialPadding : ℕ`, a count of lattice steps).
* Subtraction is an explicit **borrow scan** from the least significant end,
  with the incoming borrow initially `true`. It is not `Nat.pred`, and it is
  not modular `BitVec` subtraction; `subtractOne` is partial precisely so that
  the underflow case is visible in its type.
* A positive input clears the final borrow and yields exactly `n - 1`.
* The zero input **retains** the borrow, and `subtractOne` then returns `none`:
  the wrapped all-ones word is computed by `scan` but is deliberately *not*
  committed by `subtractOne`. `Controls.lean` exhibits the modular subtractor
  that does commit it, and proves this transducer rejects it.
* `h = 0` is supported by everything in this file.

## Source-fidelity note on fixed width

This development uses fixed-width, leading-zero-padded rows: every row of the
generated probe has exactly `width` logical bits whatever its value. Three
distinct source facts bear on that choice and are kept apart here.

* **Meunier et al.** state only that the probe is a "log-width binary counter"
  that "counts down, beginning from the value `h` … to `0`" (§4.2.3, paper
  p. 29). They give no formal definition of the row width and no atomic tile or
  coordinate table. Figure 15 (printed p. 32) draws the `h = 10` instance with
  the *same four* logical bit gadgets on every row, including the high-order
  zero, so the figure is compatible with a fixed four-bit width. Nothing in the
  paper says its counter shrinks or suppresses leading zeroes, and no claim to
  the contrary is made here.
* **Reference [18]** (Doty et al., STACS 2010, printed p. 284) is the source
  that explicitly adopts a counter which *shrinks in width*. That is a property
  of the delegated reference, not of Figure 15.
* Consequently the fixed-width convention below is labelled a **certified
  fixed-width reimplementation** for the ordinary reason that governs this whole
  directory — the paper supplies no atomic tile table or coordinates, so the
  construction has to be rebuilt and certified. It is *not* labelled a deviation
  from the visible width of Figure 15, because it is not one.

Fixed width is chosen because a shrinking row makes the row-to-row geometry
depend on the value, which would put the value into the *shape* of the assembly
and hence into the safety induction.

What this file can and cannot say about that price is worth stating exactly.
`length_rowWord` proves that every generated row is a list of exactly `width`
Booleans, and `rowWord_length_independent_of_value` proves that this list
length depends on neither the row index nor `h`. Those are statements about
*logical digit counts*; this module has no coordinates and therefore cannot
speak about lattice cells at all. They are the arithmetic input to the physical
statement, which belongs to the geometry layer: once that layer proves a
constant number of lattice cells per logical bit, it can conclude that the
physical row width is `O(width)`, independent of the row value. No such
physical or asymptotic claim is made here.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Binary

/-! ## 1. Little-endian words and their numeric value -/

/-- The numeric value of a little-endian Boolean word: the head is the least
significant bit. The empty word has value `0`. -/
def value : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * value bs

/-- The empty word has numeric value zero. -/
@[simp] theorem value_nil : value [] = 0 := rfl

/-- One little-endian digit step: the head contributes its own weight `1` and
the tail contributes twice its value. -/
@[simp] theorem value_cons (b : Bool) (bs : List Bool) :
    value (b :: bs) = b.toNat + 2 * value bs := rfl

/-- The fixed-width little-endian encoding of a natural number: exactly `w`
bits, **retaining** leading zeroes. This is the padded convention described in
the module header, not the shrinking convention of reference [18]. Figure 15 of
Meunier et al. is compatible with a fixed width and is not what this contrasts
with. -/
def encode : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, n => n.bodd :: encode w n.div2

/-- The encoding has exactly the requested width, for every value. This is the
statement that binary padding is present. -/
@[simp] theorem length_encode (w n : ℕ) : (encode w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [encode, ih]

/-- Halving a number that fits in `w + 1` bits leaves a number that fits in
`w` bits. -/
theorem div2_lt_pow_of_lt_pow_succ {w n : ℕ} (h : n < 2 ^ (w + 1)) :
    n.div2 < 2 ^ w := by
  rw [Nat.div2_val]
  omega

/-- **Decoding inverts encoding for every value that fits.** The hypothesis
`n < 2 ^ w` is exactly the fitting condition; without it the high bits are
discarded and the statement is false. -/
theorem value_encode {w n : ℕ} (h : n < 2 ^ w) : value (encode w n) = n := by
  induction w generalizing n with
  | zero =>
      simp only [pow_zero, Nat.lt_one_iff] at h
      subst h
      rfl
  | succ w ih =>
      simp only [encode, value]
      rw [ih (div2_lt_pow_of_lt_pow_succ h)]
      exact Nat.bodd_add_div2 n

/-- Every word fits strictly below the power of two given by its length; the
converse direction of the fitting condition. -/
theorem value_lt_pow_length (bits : List Bool) :
    value bits < 2 ^ bits.length := by
  induction bits with
  | nil => simp [value]
  | cons b bs ih => cases b <;> simp [value, pow_succ] <;> omega

/-- **Encoding inverts decoding at the word's own width.** Together with
`value_encode` this is the encode/decode correctness pair; it is what lets a
later proof recover a word from its numeric value without losing padding. -/
theorem encode_value (bits : List Bool) :
    encode bits.length (value bits) = bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
      have hbit : value (b :: bs) = Nat.bit b (value bs) := by
        cases b <;>
          simp only [value_cons, Nat.bit, cond_true, cond_false,
            Bool.toNat_true, Bool.toNat_false] <;> omega
      rw [List.length_cons, hbit, encode, Nat.bodd_bit, Nat.div2_bit, ih]

/-- A word has value zero exactly when every one of its digits is zero. Stated
digitwise because the borrow scan detects zero digitwise, not numerically. -/
theorem value_eq_zero_iff (bits : List Bool) :
    value bits = 0 ↔ ∀ b ∈ bits, b = false := by
  induction bits with
  | nil => simp [value]
  | cons b bs ih => cases b <;> simp [value, ih]

/-! ## 2. The explicit borrow scan

`Nat.pred` and modular `BitVec` subtraction are deliberately absent. The
transducer below is a one-bit full subtractor iterated from the least
significant end, and its correctness is the conservation identity, not an
appeal to a library subtraction. -/

/-- The one-bit full subtractor. Given the current digit and the incoming
borrow it returns the output digit and the outgoing borrow. -/
def subtractBit (bit borrow : Bool) : Bool × Bool :=
  match borrow, bit with
  | false, b => (b, false)
  | true, false => (true, true)
  | true, true => (false, false)

/-- **Bit-level borrow-step correctness.** The single-digit conservation law:
the incoming digit plus twice the outgoing borrow equals the outgoing digit
plus the incoming borrow. Every numeric fact about the scan is an iterate of
this identity. -/
theorem subtractBit_conservation (bit borrow : Bool) :
    bit.toNat + 2 * (subtractBit bit borrow).2.toNat =
      (subtractBit bit borrow).1.toNat + borrow.toNat := by
  cases bit <;> cases borrow <;> rfl

/-- The outgoing borrow is set exactly when the incoming borrow is set and the
digit is zero: borrow propagates only through zeroes. -/
theorem subtractBit_borrow_out (bit borrow : Bool) :
    (subtractBit bit borrow).2 = (borrow && !bit) := by
  cases bit <;> cases borrow <;> rfl

/-- Scan a little-endian word from its least significant end with an explicit
incoming borrow, returning the output word and the final borrow. -/
def scan : List Bool → Bool → List Bool × Bool
  | [], borrow => ([], borrow)
  | bit :: bits, borrow =>
      let here := subtractBit bit borrow
      let rest := scan bits here.2
      (here.1 :: rest.1, rest.2)

/-- Scanning the empty word consumes nothing and returns the incoming borrow
unchanged. -/
@[simp] theorem scan_nil (borrow : Bool) : scan [] borrow = ([], borrow) := rfl

/-- One step of the scan, exposing the two components separately: the output
head is the local difference digit and the recursion continues with the local
outgoing borrow. -/
theorem scan_cons (b : Bool) (bs : List Bool) (borrow : Bool) :
    scan (b :: bs) borrow =
      ((subtractBit b borrow).1 :: (scan bs (subtractBit b borrow).2).1,
        (scan bs (subtractBit b borrow).2).2) := rfl

/-- A cleared incoming borrow propagates nothing: the scan is the identity. -/
@[simp] theorem scan_false (bits : List Bool) :
    scan bits false = (bits, false) := by
  induction bits with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [scan, subtractBit, ih]

/-- The scan preserves the width of the word: fixed-width in, fixed-width
out. -/
@[simp] theorem scan_length (bits : List Bool) (borrow : Bool) :
    (scan bits borrow).1.length = bits.length := by
  induction bits generalizing borrow with
  | nil => rfl
  | cons b bs ih => cases b <;> cases borrow <;> simp [scan, subtractBit, ih]

/-- **The conservation law of the complete borrow scan.** The value of the
input word plus `2 ^ length` times the final borrow equals the value of the
output word plus the incoming borrow. This single identity carries all the
numeric content of the transducer, including the wrap that `subtractOne`
refuses to commit. -/
theorem scan_conservation (bits : List Bool) (borrow : Bool) :
    value bits + 2 ^ bits.length * (scan bits borrow).2.toNat =
      value (scan bits borrow).1 + borrow.toNat := by
  induction bits generalizing borrow with
  | nil => cases borrow <;> simp [scan, value]
  | cons b bs ih =>
      have hstep := subtractBit_conservation b borrow
      have hih := ih (subtractBit b borrow).2
      have hpow : 2 ^ (bs.length + 1) *
            (scan bs (subtractBit b borrow).2).2.toNat =
          2 * (2 ^ bs.length * (scan bs (subtractBit b borrow).2).2.toNat) := by
        rw [pow_succ]; ring
      rw [scan_cons, value_cons, value_cons, List.length_cons, hpow]
      omega

/-- **The underflow signal is exactly the all-zero test.** With the borrow
initially set, the final borrow survives the scan precisely when every digit
of the input is zero. -/
theorem scan_true_borrow_iff (bits : List Bool) :
    (scan bits true).2 = true ↔ ∀ b ∈ bits, b = false := by
  induction bits with
  | nil => simp [scan]
  | cons b bs ih => cases b <;> simp [scan, subtractBit, ih]

/-! ## 3. Partial subtract-one: underflow is refused, not wrapped -/

/-- Subtract one from a fixed-width word by an explicit borrow scan started
with the borrow set. On underflow — that is, when the final borrow survives —
the result is `none`: the wrapped all-ones word computed by `scan` is
deliberately **not** committed. -/
def subtractOne (bits : List Bool) : Option (List Bool) :=
  if (scan bits true).2 then none else some (scan bits true).1

/-- The final borrow of a borrow-set scan is the numeric zero test. Bridging
lemma between the digitwise `scan_true_borrow_iff` and numeric statements. -/
theorem scan_true_borrow_iff_value (bits : List Bool) :
    (scan bits true).2 = true ↔ value bits = 0 := by
  rw [scan_true_borrow_iff, value_eq_zero_iff]

/-- **`subtractOne` rejects exactly the zero word.** The underflow branch is
taken if and only if the input has numeric value zero. -/
theorem subtractOne_eq_none_iff (bits : List Bool) :
    subtractOne bits = none ↔ value bits = 0 := by
  have hb := scan_true_borrow_iff_value bits
  cases h : (scan bits true).2 with
  | false =>
      have hne : ¬ value bits = 0 := by
        intro hz
        rw [hb.mpr hz] at h
        exact Bool.noConfusion h
      simp [subtractOne, h, hne]
  | true => simp [subtractOne, h, hb.mp h]

/-- Contrapositive convenience form: a positive word has a successor. -/
theorem subtractOne_isSome_iff (bits : List Bool) :
    (subtractOne bits).isSome ↔ 0 < value bits := by
  cases h : subtractOne bits with
  | none =>
      have := (subtractOne_eq_none_iff bits).mp h
      simp [this]
  | some out =>
      have hne : ¬ subtractOne bits = none := by simp [h]
      have : ¬ value bits = 0 := fun hz =>
        hne ((subtractOne_eq_none_iff bits).mpr hz)
      simp [Nat.pos_of_ne_zero this]

/-- **Exactness on positive inputs.** For a value that fits in `w` bits and is
positive, the borrow scan returns precisely the `w`-bit padded encoding of
`n - 1`. The proof runs through the conservation law; `Nat.pred` never
appears. -/
theorem subtractOne_encode {w n : ℕ} (hfit : n < 2 ^ w) (hpos : 0 < n) :
    subtractOne (encode w n) = some (encode w (n - 1)) := by
  have hvalue : value (encode w n) = n := value_encode hfit
  have hborrow : (scan (encode w n) true).2 = false := by
    cases h : (scan (encode w n) true).2 with
    | false => rfl
    | true =>
        have hz : value (encode w n) = 0 := by
          rw [value_eq_zero_iff, ← scan_true_borrow_iff]
          exact h
        omega
  have hnumeric : value (scan (encode w n) true).1 = n - 1 := by
    have hc := scan_conservation (encode w n) true
    rw [hborrow, hvalue] at hc
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero,
      Nat.add_zero] at hc
    omega
  have hlen : (scan (encode w n) true).1.length = w := by
    rw [scan_length, length_encode]
  have hword : (scan (encode w n) true).1 = encode w (n - 1) := by
    calc (scan (encode w n) true).1
        = encode (scan (encode w n) true).1.length
            (value (scan (encode w n) true).1) := (encode_value _).symm
      _ = encode w (n - 1) := by rw [hlen, hnumeric]
  simp [subtractOne, hborrow, hword]

/-- **At zero the transducer reports underflow rather than committing the
wrapped all-ones row.** This is the theorem the zero-wrap negative control of
`Controls.lean` is aimed at. -/
theorem subtractOne_encode_zero (w : ℕ) : subtractOne (encode w 0) = none := by
  rw [subtractOne_eq_none_iff]
  exact value_encode (by simp)

/-- The padded encoding of zero is the all-zero word of the requested width:
the extreme case of leading-zero padding. -/
theorem encode_zero (w : ℕ) : encode w 0 = List.replicate w false := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [encode, List.replicate_succ] using ih

/-- Scanning an all-zero word with the borrow set flips every digit to one and
keeps the borrow: the modular wrap, computed but not committed. -/
theorem scan_replicate_false (w : ℕ) :
    scan (List.replicate w false) true = (List.replicate w true, true) := by
  induction w with
  | zero => rfl
  | succ w ih =>
      simp [List.replicate_succ, scan_cons, subtractBit, ih]

/-- The wrapped word that a *modular* subtractor would have committed at zero
is exactly the all-ones word, and the scan does compute it — it is
`subtractOne` that refuses it. Recorded so that the negative control compares
against a real object rather than a straw man. -/
theorem scan_zero_wraps (w : ℕ) :
    (scan (encode w 0) true).1 = List.replicate w true ∧
      (scan (encode w 0) true).2 = true := by
  rw [encode_zero, scan_replicate_false]
  exact ⟨rfl, rfl⟩

/-! ## 4. The row family of one counter run

A counter run with parameters `width` and `h` writes rows `0, 1, …, h`. Row `r`
holds the padded encoding of `h - r`; row `h` holds zero and has no successor.
These are the statements the geometric layer cites when it claims that its
generated plan realizes a decrement. -/

/-- The word written by logical row `r` of the counter: the `width`-bit padded
encoding of `h - r`. Defined for all `r`, but the theorems below are the ones
that matter and they assume `r ≤ h`. -/
def rowWord (width h r : ℕ) : List Bool := encode width (h - r)

/-- Every generated row is a list of exactly `width` Booleans. This is the
*logical* digit count of the padding convention: the encoded word length is a
function of `width` alone. It says nothing about lattice cells; the physical
row width is a geometry statement and is proved there. -/
@[simp] theorem length_rowWord (width h r : ℕ) :
    (rowWord width h r).length = width := by
  simp [rowWord]

/-- **The logical word length is independent of the row index and of `h`.**
Every row carries the same number of encoded digits, so the row value is not
visible in the digit count. This is the arithmetic input to the physical
`O(width)` statement, which belongs to the geometry layer and is proved there
from a constant cell count per logical bit; no lattice or asymptotic claim is
made in this module. -/
theorem rowWord_length_independent_of_value (width h h' r r' : ℕ) :
    (rowWord width h r).length = (rowWord width h' r').length := by
  simp

/-- **Row `r` represents `h - r`,** for every `r ≤ h`. The fitting hypothesis
`h < 2 ^ width` is the layout's admissibility condition. -/
theorem value_rowWord {width h r : ℕ} (hfit : h < 2 ^ width) (hr : r ≤ h) :
    value (rowWord width h r) = h - r := by
  refine value_encode ?_
  omega

/-- **Row `h` is the zero row.** -/
theorem value_rowWord_last {width h : ℕ} (hfit : h < 2 ^ width) :
    value (rowWord width h h) = 0 := by
  simpa using value_rowWord hfit (le_refl h)

/-- **Row `h` has no decrement successor.** The scan reports underflow there,
so the run has no row `h + 1`; this is what makes the counter stop rather than
wrap. -/
theorem subtractOne_rowWord_last {width h : ℕ} (hfit : h < 2 ^ width) :
    subtractOne (rowWord width h h) = none := by
  rw [subtractOne_eq_none_iff]
  exact value_rowWord_last hfit

/-- **Each earlier row decrements exactly to the next row.** For `r < h` the
explicit borrow scan carries row `r` to row `r + 1`, with no wrap and no
appeal to `Nat.pred`. -/
theorem subtractOne_rowWord {width h r : ℕ} (hfit : h < 2 ^ width)
    (hr : r < h) :
    subtractOne (rowWord width h r) = some (rowWord width h (r + 1)) := by
  have hfitr : h - r < 2 ^ width := by omega
  have hposr : 0 < h - r := by omega
  have hstep : h - r - 1 = h - (r + 1) := by omega
  rw [rowWord, subtractOne_encode hfitr hposr, hstep]
  rfl

/-- **Row `r` is positive for every `r < h`,** the companion of
`subtractOne_rowWord_last`: the run really does take `h` steps before it
stops. -/
theorem value_rowWord_pos {width h r : ℕ} (hfit : h < 2 ^ width) (hr : r < h) :
    0 < value (rowWord width h r) := by
  rw [value_rowWord hfit (le_of_lt hr)]
  omega

/-- **`h = 0` is supported.** With `h = 0` the run has the single row `0`, that
row is already zero, and it has no successor. -/
theorem rowWord_zero_height {width : ℕ} (hfit : 0 < 2 ^ width) :
    value (rowWord width 0 0) = 0 ∧ subtractOne (rowWord width 0 0) = none :=
  ⟨value_rowWord_last hfit, subtractOne_rowWord_last hfit⟩

/-! ## 5. Digit access

The geometry needs the individual digits of a row, indexed by *logical* bit
position. The logical index never changes meaning: index `0` is always the
least significant bit, whatever the physical direction of the row. -/

/-- Logical digit `i` of a word, with `false` outside the word. Logical index
`0` is the least significant bit. -/
def bitAt (bits : List Bool) (i : ℕ) : Bool := bits.getD i false

/-- Digit access agrees with indexing inside the word. -/
theorem bitAt_eq_getElem (bits : List Bool) {i : ℕ} (hi : i < bits.length) :
    bitAt bits i = bits[i] :=
  _root_.List.getD_eq_getElem bits false hi

/-- Digit access on a generated row is total below `width`. -/
theorem bitAt_rowWord_eq_getElem {width h r i : ℕ} (hi : i < width) :
    bitAt (rowWord width h r) i =
      (rowWord width h r)[i]'(by simpa using hi) :=
  bitAt_eq_getElem _ (by simpa using hi)

/-- Two words of the same width with the same digits are equal; this is the
extensionality principle the geometry uses to identify a generated row with the
row the arithmetic predicts. -/
theorem eq_of_bitAt {u v : List Bool} (hlen : u.length = v.length)
    (h : ∀ i, i < u.length → bitAt u i = bitAt v i) : u = v := by
  apply List.ext_getElem hlen
  intro i hu hv
  have hi := h i hu
  rw [bitAt_eq_getElem u hu, bitAt_eq_getElem v hv] at hi
  exact hi

end Binary
end CounterProbe
end Gadgets
end Tile
