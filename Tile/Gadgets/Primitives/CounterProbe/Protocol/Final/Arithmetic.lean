/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Ctl

/-!
# Output arithmetic for the final counter protocol

The physical writer needs one finite function that says which digit a pass
deposits.  A prescan copies its input digit; a decrement pass writes the output
of the existing full subtractor.  The functions below thread the already
verified `PassCtl.read` state, so the geometry and inventory never duplicate
the borrow recurrence.

This module is independent of the writer atlas.  It fixes only the finite
arithmetic labels that later writer roles carry.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

/-! ## 1. One-column output -/

/-- The digit deposited by one pass at one logical column.  Prescans copy the
input, while decrement passes use the output component of
`Binary.subtractBit`; the accumulated nonzero flag does not affect the digit. -/
def writtenBit : PassCtl → Bool → Bool
  | .scan _, input => input
  | .dec borrow _, input => (Binary.subtractBit input borrow).1

/-- A prescan writes back exactly the digit it reads. -/
@[simp] theorem writtenBit_scan (seenOne input : Bool) :
    writtenBit (.scan seenOne) input = input := rfl

/-- A decrement writes the full subtractor's output digit. -/
@[simp] theorem writtenBit_dec (borrow seenOneOut input : Bool) :
    writtenBit (.dec borrow seenOneOut) input =
      (Binary.subtractBit input borrow).1 := rfl

/-- The controller successor attached to a writer column is the existing read
transition; this named projection keeps later face tables independent of the
constructor equations of `PassCtl`. -/
def nextCtl (ctl : PassCtl) (input : Bool) : PassCtl := ctl.read input

/-- The named successor agrees definitionally with the protocol controller. -/
@[simp] theorem nextCtl_eq_read (ctl : PassCtl) (input : Bool) :
    nextCtl ctl input = ctl.read input := rfl

/-! ## 2. A whole writer pass -/

/-- The output word written by a pass, in least-significant-digit-first order.
Each recursive call advances the same controller whose state is carried by the
physical writer seam. -/
def writtenWord : PassCtl → List Bool → List Bool
  | _, [] => []
  | ctl, input :: rest =>
      writtenBit ctl input :: writtenWord (nextCtl ctl input) rest

/-- A writer emits one digit per input digit. -/
@[simp] theorem length_writtenWord (ctl : PassCtl) (bits : List Bool) :
    (writtenWord ctl bits).length = bits.length := by
  induction bits generalizing ctl with
  | nil => rfl
  | cons input rest ih => simp [writtenWord, ih]

/-- Every prescan copies its entire word, independently of its initial
`seenOne` flag.  The proof follows the word while the flag evolves through
`PassCtl.read`. -/
theorem writtenWord_scan (seenOne : Bool) (bits : List Bool) :
    writtenWord (.scan seenOne) bits = bits := by
  induction bits generalizing seenOne with
  | nil => rfl
  | cons input rest ih =>
      simp [writtenWord, nextCtl, ih]

/-- A launched prescan copies its whole input word. -/
theorem writtenWord_scanLaunch (bits : List Bool) :
    writtenWord PassCtl.scanLaunch bits = bits := by
  exact writtenWord_scan false bits

/-- A decrement writer emits exactly the output word computed by
`Binary.scan`.  The `seenOneOut` bookkeeping is erased because it affects only
the end-of-word branch, not the subtractor output. -/
theorem writtenWord_dec (borrow seenOneOut : Bool) (bits : List Bool) :
    writtenWord (.dec borrow seenOneOut) bits = (Binary.scan bits borrow).1 := by
  induction bits generalizing borrow seenOneOut with
  | nil => rfl
  | cons input rest ih =>
      rw [writtenWord, writtenBit_dec]
      simp only [nextCtl, PassCtl.read_dec_eq_subtractBit, Binary.scan_cons]
      rw [ih]

/-- A launched decrement writes the certified subtraction-of-one output. -/
theorem writtenWord_decLaunch (bits : List Bool) :
    writtenWord PassCtl.decLaunch bits = (Binary.scan bits true).1 := by
  exact writtenWord_dec true false bits

/-- The partial subtract-one operation accepts exactly when the launched
writer's output is a committed positive-input successor.  At zero the same
borrow scan computes a wrapped word, but `subtractOne` rejects it. -/
theorem subtractOne_eq_some_writtenWord_iff (bits : List Bool) :
    Binary.subtractOne bits = some (writtenWord PassCtl.decLaunch bits) ↔
      0 < Binary.value bits := by
  constructor
  · intro h
    have hisSome : (Binary.subtractOne bits).isSome := by simp [h]
    exact (Binary.subtractOne_isSome_iff bits).mp hisSome
  · intro hpos
    have hborrow : (Binary.scan bits true).2 = false := by
      cases h : (Binary.scan bits true).2 with
      | false => rfl
      | true =>
          have hzero := (Binary.scan_true_borrow_iff_value bits).mp h
          omega
    rw [writtenWord_decLaunch]
    simp [Binary.subtractOne, hborrow]

/-- On every positive input, the launched writer's output has numeric value
one less than the input.  This is the arithmetic statement later decoded from
the physical row frame. -/
theorem value_writtenWord_decLaunch (bits : List Bool)
    (hpos : 0 < Binary.value bits) :
    Binary.value (writtenWord PassCtl.decLaunch bits) = Binary.value bits - 1 := by
  rw [writtenWord_decLaunch]
  have hborrow : (Binary.scan bits true).2 = false := by
    cases h : (Binary.scan bits true).2 with
    | false => rfl
    | true =>
        have hzero := (Binary.scan_true_borrow_iff_value bits).mp h
        omega
  have hconservation := Binary.scan_conservation bits true
  rw [hborrow] at hconservation
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero,
    Nat.add_zero] at hconservation
  omega

/-! ## 3. Concrete arithmetic regressions -/

/-- The two-bit encoding of two is written as the two-bit encoding of one. -/
theorem writtenWord_wordTwo :
    writtenWord PassCtl.decLaunch PassCtl.wordTwo = PassCtl.wordOne := by
  decide

/-- The two-bit encoding of one is written as the all-zero two-bit word. -/
theorem writtenWord_wordOne :
    writtenWord PassCtl.decLaunch PassCtl.wordOne = [false, false] := by
  decide

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
