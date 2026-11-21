/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Binary
import Mathlib.Tactic.DeriveFintype

/-!
# The counter probe's pure protocol controller

The finite control of one counter probe, as mathematics: a state type, a read
transition, an end-of-word classification, and the invariants that say what the
state *means* after a prefix of a word has been read.

Nothing in this module is physical. There is no glue, no tile, no coordinate and
no assembly here — only `Bool`, `List Bool` and the already-proved borrow
arithmetic of `Binary`. The physical inventory of `Protocol/Inventory.lean`
carries this type on its seams, and every face audit there is stated against the
transitions proved here.

**Certified reconstruction, not a transcription.** Meunier et al. §4.2.3 prints
no complete tile table and no controller; the chronology below — a read-only
prescan, then a decrement pass, with typed returns between them — is
reconstructed here and stands on its own proofs. No paper erratum is claimed.

## Why two passes, and why the decrement state has two bits

A single direct-decrement pass cannot tell a *positive* result from a *newly
zero* result. Both `2 - 1 = 1` and `1 - 0 = 0`… more precisely both the
decrement of `2` and the decrement of `1` finish with the outgoing borrow
cleared, so a controller that carries only the borrow conflates them
(`Controls.dec_conflates_without_seenOneOut`). The repaired decrement state
therefore carries a second bit: the OR of the output digits already written.
That bit is exactly the "is the result nonzero" predicate, accumulated online,
and it is what selects between the typed return and the zero suffix at end of
word.

The prescan carries the analogous OR of the *input* digits, which is what lets
an initial value of zero reach the zero suffix without ever writing a decrement
row.

## The transition table this module proves

```text
scan s,  read b        →  scan (s || b)
dec q z, read b        →  dec (q && !b) (z || (b xor q))

scan false  at EOW     →  the common zero suffix
scan true   at EOW     →  a typed return to the decrement pass
dec false false at EOW →  the common zero suffix
dec false true  at EOW →  a typed return to the next prescan
dec true _      at EOW →  no protocol continuation
```
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol

/-! ## 1. The controller

A finite type: two constructors, three `Bool` fields in total. It mentions no
width, no row, no coordinate and no program data, which is what makes a single
fixed tile inventory able to carry it. -/

/-- **The control state of one pass over a counter word.**

* `scan seenOne` is the read-only prescan; `seenOne` is the disjunction of every
  input digit read so far.
* `dec borrow seenOneOut` is the decrement pass; `borrow` is the running borrow
  of the subtraction and `seenOneOut` is the disjunction of every *output* digit
  written so far.

The second field of `dec` is the repair: without it the controller cannot
distinguish a positive result from a result that has just become zero. -/
inductive PassCtl where
  /-- The read-only prescan, carrying the OR of the input digits seen so far. -/
  | scan (seenOne : Bool)
  /-- The decrement pass, carrying the running borrow and the OR of the output
  digits written so far. -/
  | dec (borrow seenOneOut : Bool)
  deriving DecidableEq, Repr, Fintype

set_option backward.isDefEq.respectTransparency false in
/-- **The kind of a typed return.** A pass that ends positively returns along
the shared return path, and the tag says which pass it is returning *to*: a
positive prescan hands over to the decrement pass, a positive decrement hands
over to the next prescan. Carrying the tag is what stops the two returns from
sharing a seam. -/
inductive ReturnKind where
  /-- A return that resumes a prescan pass. -/
  | toScan
  /-- A return that resumes a decrement pass. -/
  | toDec
  deriving DecidableEq, Repr, Fintype

/-- **What the controller does at the end of a word.** Exactly three outcomes,
and the classification theorem below shows they are mutually exclusive and
exhaustive. -/
inductive EowOutcome where
  /-- The value is zero: continue into the common zero-marker suffix. -/
  | zeroSuffix
  /-- The value is positive: return along the shared path with this tag. -/
  | typedReturn (kind : ReturnKind)
  /-- No protocol continuation: an unfinished borrow at end of word. -/
  | closed
  deriving DecidableEq, Repr, Fintype

namespace PassCtl

/-! ## 2. The read transition

One digit is consumed per logical bit position. The prescan accumulates a
disjunction; the decrement performs one full-subtractor step and accumulates the
disjunction of its own output. -/

/-- **The read transition.** A prescan ORs the digit it reads into its flag; a
decrement pass takes one borrow step and ORs the digit it *writes* into its
flag. The decrement half is the arithmetic of `Binary.subtractBit`, and
`read_dec_eq_subtractBit` proves that rather than assuming it. -/
def read : PassCtl → Bool → PassCtl
  | .scan s, b => .scan (s || b)
  | .dec q z, b => .dec (q && !b) (z || xor b q)

/-- The prescan transition equation. -/
@[simp] theorem read_scan (s b : Bool) : (scan s).read b = scan (s || b) := rfl

/-- The decrement transition equation. -/
@[simp] theorem read_dec (q z b : Bool) :
    (dec q z).read b = dec (q && !b) (z || xor b q) := rfl

/-- **The decrement transition is the full subtractor.** Both components of the
read step are the already-proved arithmetic of `Binary.subtractBit`: the new
borrow is its outgoing borrow and the digit ORed into the flag is its output
digit. This is the projection that keeps the controller faithful — it computes no
new arithmetic of its own. -/
theorem read_dec_eq_subtractBit (q z b : Bool) :
    (dec q z).read b =
      dec (Binary.subtractBit b q).2 (z || (Binary.subtractBit b q).1) := by
  cases q <;> cases b <;> rfl

/-- **Reading a whole word**, least significant digit first. -/
def readList : PassCtl → List Bool → PassCtl
  | c, [] => c
  | c, b :: bs => (c.read b).readList bs

/-- Reading nothing changes nothing. -/
@[simp] theorem readList_nil (c : PassCtl) : c.readList [] = c := rfl

/-- Reading a word is reading its first digit and then the rest. -/
@[simp] theorem readList_cons (c : PassCtl) (b : Bool) (bs : List Bool) :
    c.readList (b :: bs) = (c.read b).readList bs := rfl

/-! ## 3. The end-of-word classification -/

/-- **The end-of-word branch.** A prescan that saw a one returns to the
decrement pass; a decrement that wrote a one returns to the next prescan; either
pass that saw only zeroes enters the common zero suffix; and a decrement whose
borrow survived has no continuation at all. -/
def eow : PassCtl → EowOutcome
  | .scan false => .zeroSuffix
  | .scan true => .typedReturn .toDec
  | .dec false false => .zeroSuffix
  | .dec false true => .typedReturn .toScan
  | .dec true _ => .closed

/-- A prescan that saw no one enters the zero suffix. -/
@[simp] theorem eow_scan_false : (scan false).eow = .zeroSuffix := rfl

/-- A prescan that saw a one returns, typed for the decrement pass. -/
@[simp] theorem eow_scan_true : (scan true).eow = .typedReturn .toDec := rfl

/-- A finished decrement that wrote only zeroes enters the zero suffix. -/
@[simp] theorem eow_dec_zero : (dec false false).eow = .zeroSuffix := rfl

/-- A finished decrement that wrote a one returns, typed for the prescan. -/
@[simp] theorem eow_dec_pos : (dec false true).eow = .typedReturn .toScan := rfl

/-- A decrement whose borrow survived the word has no continuation. -/
@[simp] theorem eow_dec_underflow (z : Bool) : (dec true z).eow = .closed := rfl

/-- **The three outcomes are exhaustive and mutually exclusive**, and each is
reached by a named family of states. This is the classification the physical
branch doors implement: one door per outcome, and no state opens two. -/
theorem eow_classification (c : PassCtl) :
    (c.eow = .zeroSuffix ↔ (c = scan false ∨ c = dec false false)) ∧
      (c.eow = .typedReturn .toDec ↔ c = scan true) ∧
      (c.eow = .typedReturn .toScan ↔ c = dec false true) ∧
      (c.eow = .closed ↔ ∃ z, c = dec true z) := by
  cases c with
  | scan s => cases s <;> simp [eow]
  | dec q z => cases q <;> cases z <;> simp [eow]

/-! ## 4. The launch states -/

/-- **The prescan launch state.** Every prescan starts here, having seen
nothing. -/
def scanLaunch : PassCtl := scan false

/-- **The decrement launch state.** A decrement pass starts with the borrow set
— that is what makes it a subtraction of one — and with no output digit written
yet. -/
def decLaunch : PassCtl := dec true false

/-- The two launch states are distinct, so a seam carrying one cannot be
mistaken for a seam carrying the other. -/
theorem scanLaunch_ne_decLaunch : scanLaunch ≠ decLaunch := by decide

/-! ## 5. The prefix invariants

What the controller state *means* after part of a word has been read. Both are
proved by induction on the word, generalising the state, and the decrement
invariant is stated directly against `Binary.scan` so that no arithmetic is
re-derived here. -/

/-- **The disjunction of a word**, used as the specification of both flags. -/
def anyOne (bs : List Bool) : Bool := bs.any id

/-- The disjunction of the empty word is false. -/
@[simp] theorem anyOne_nil : anyOne [] = false := rfl

/-- One step of the disjunction. -/
@[simp] theorem anyOne_cons (b : Bool) (bs : List Bool) :
    anyOne (b :: bs) = (b || anyOne bs) := by
  simp [anyOne]

/-- **The prescan invariant.** After reading a prefix, the prescan's flag is the
disjunction of the digits it has read, ORed into whatever it started with. In
particular a prescan launched at `scan false` over a word ends at
`scan (anyOne word)`. -/
theorem readList_scan (s : Bool) (bs : List Bool) :
    (scan s).readList bs = scan (s || anyOne bs) := by
  induction bs generalizing s with
  | nil => simp
  | cons b bs ih => rw [readList_cons, read_scan, ih]; simp [Bool.or_assoc]

/-- **The prescan launch invariant**, the form the end-of-word door consumes. -/
theorem readList_scanLaunch (bs : List Bool) :
    scanLaunch.readList bs = scan (anyOne bs) := by
  rw [scanLaunch, readList_scan]
  simp

/-- **The decrement invariant.** After reading a prefix, the decrement pass
carries exactly the borrow the arithmetic layer's `Binary.scan` produces, and
its second flag is the disjunction of the output word ORed into its initial
flag. This is the erasure back to the proved borrow recurrence: the controller
adds bookkeeping, never arithmetic. -/
theorem readList_dec (q z : Bool) (bs : List Bool) :
    (dec q z).readList bs =
      dec (Binary.scan bs q).2 (z || anyOne (Binary.scan bs q).1) := by
  induction bs generalizing q z with
  | nil => simp [Binary.scan]
  | cons b bs ih =>
      rw [readList_cons, read_dec_eq_subtractBit, ih, Binary.scan_cons]
      simp [Bool.or_assoc]

/-- **The decrement launch invariant**, the form the end-of-word door consumes:
after a full pass from the launch state the borrow is the arithmetic layer's
underflow signal and the flag says whether the result is nonzero. -/
theorem readList_decLaunch (bs : List Bool) :
    decLaunch.readList bs =
      dec (Binary.scan bs true).2 (anyOne (Binary.scan bs true).1) := by
  rw [decLaunch, readList_dec]
  simp

/-! ## 6. What the two flags decide

The prescan flag is the "input is nonzero" predicate and the decrement flag is
the "output is nonzero" predicate, each stated against `Binary.value`. These are
the two facts that make the end-of-word doors mean what their names say. -/

/-- **The disjunction of a word is its nonzero test.** -/
theorem anyOne_eq_true_iff (bs : List Bool) :
    anyOne bs = true ↔ 0 < Binary.value bs := by
  induction bs with
  | nil => simp [anyOne, Binary.value]
  | cons b bs ih =>
      cases b with
      | false =>
          rw [anyOne_cons, Binary.value_cons]
          simp only [Bool.false_or, Bool.toNat_false, ih]
          omega
      | true =>
          rw [anyOne_cons, Binary.value_cons]
          simp

/-- **The prescan decides whether the input is zero.** A prescan launched over a
word reaches the zero suffix exactly when the word's value is zero, and reaches
the typed return to the decrement pass exactly when it is positive. This is what
lets an initial value of zero skip the decrement pass entirely. -/
theorem scanLaunch_eow_iff (bs : List Bool) :
    ((scanLaunch.readList bs).eow = .zeroSuffix ↔ Binary.value bs = 0) ∧
      ((scanLaunch.readList bs).eow = .typedReturn .toDec ↔
        0 < Binary.value bs) := by
  rw [readList_scanLaunch]
  cases hany : anyOne bs with
  | false =>
      have hzero : Binary.value bs = 0 := by
        by_contra hne
        have hone := (anyOne_eq_true_iff bs).mpr (Nat.pos_of_ne_zero hne)
        rw [hany] at hone
        exact Bool.noConfusion hone
      simp [eow, hzero]
  | true =>
      have hpos : 0 < Binary.value bs := (anyOne_eq_true_iff bs).mp hany
      simp [eow, hpos, Nat.ne_of_gt hpos]

/-- **The decrement decides whether the result is zero.** A decrement pass that
completes without an outstanding borrow reaches the zero suffix exactly when the
word it wrote is zero, and the typed return to the next prescan exactly when
that word is positive. -/
theorem decLaunch_eow_iff (bs : List Bool) (hfin : (Binary.scan bs true).2 = false) :
    ((decLaunch.readList bs).eow = .zeroSuffix ↔
        Binary.value (Binary.scan bs true).1 = 0) ∧
      ((decLaunch.readList bs).eow = .typedReturn .toScan ↔
        0 < Binary.value (Binary.scan bs true).1) := by
  rw [readList_decLaunch, hfin]
  cases hany : anyOne (Binary.scan bs true).1 with
  | false =>
      have hzero : Binary.value (Binary.scan bs true).1 = 0 := by
        by_contra hne
        have hone := (anyOne_eq_true_iff (Binary.scan bs true).1).mpr
          (Nat.pos_of_ne_zero hne)
        rw [hany] at hone
        exact Bool.noConfusion hone
      simp [eow, hzero]
  | true =>
      have hpos : 0 < Binary.value (Binary.scan bs true).1 :=
        (anyOne_eq_true_iff _).mp hany
      simp [eow, hpos, Nat.ne_of_gt hpos]

/-- **A surviving borrow is exactly underflow.** The `closed` outcome occurs
precisely when the input word was already zero, which is the case the prescan
has already diverted to the zero suffix. -/
theorem decLaunch_eow_closed_iff (bs : List Bool) :
    (decLaunch.readList bs).eow = .closed ↔ Binary.value bs = 0 := by
  rw [readList_decLaunch]
  cases hfin : (Binary.scan bs true).2 with
  | false =>
      have hne : Binary.value bs ≠ 0 := by
        intro h
        rw [(Binary.scan_true_borrow_iff_value bs).mpr h] at hfin
        exact Bool.noConfusion hfin
      cases hz : anyOne (Binary.scan bs true).1 <;> simp [eow, hne]
  | true =>
      have h := (Binary.scan_true_borrow_iff_value bs).mp hfin
      simp [eow, h]

/-! ## 7. The separating calculation

The concrete instance the repair exists for: two two-digit words whose
decrement passes end in *different* controller states, and therefore take
different end-of-word doors. -/

/-- The little-endian two-digit word for the value two. -/
def wordTwo : List Bool := [false, true]

/-- The little-endian two-digit word for the value one. -/
def wordOne : List Bool := [true, false]

/-- The two words really denote two and one. -/
theorem value_wordTwo : Binary.value wordTwo = 2 := rfl

/-- The two words really denote two and one. -/
theorem value_wordOne : Binary.value wordOne = 1 := rfl

/-- **Decrementing two ends positive.** The pass finishes with the borrow
cleared and the output flag set, so it takes the typed return to the next
prescan. -/
theorem decLaunch_wordTwo : decLaunch.readList wordTwo = dec false true := by decide

/-- **Decrementing one ends zero.** The pass finishes with the borrow cleared
and the output flag clear, so it takes the zero-suffix door. -/
theorem decLaunch_wordOne : decLaunch.readList wordOne = dec false false := by decide

/-- **The separating calculation.** `2 → 1` and `1 → 0` finish in different
controller states and therefore in different end-of-word branches. This is the
defect the repaired state type eliminates: with the borrow alone the two are
indistinguishable, since both clear it. -/
theorem decLaunch_separates :
    decLaunch.readList wordTwo ≠ decLaunch.readList wordOne ∧
      (decLaunch.readList wordTwo).eow ≠ (decLaunch.readList wordOne).eow ∧
      (decLaunch.readList wordTwo).eow = .typedReturn .toScan ∧
      (decLaunch.readList wordOne).eow = .zeroSuffix := by decide

/-- **The borrow alone does not separate them.** Both passes clear the borrow,
which is precisely why a controller carrying only the borrow conflates a
positive result with a newly zero one. -/
theorem decLaunch_borrow_does_not_separate :
    (Binary.scan wordTwo true).2 = (Binary.scan wordOne true).2 := by decide

end PassCtl
end Protocol
end CounterProbe
end Gadgets
end Tile
