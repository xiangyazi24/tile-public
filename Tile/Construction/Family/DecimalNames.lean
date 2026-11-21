/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.SelectSpelling

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Family.DecimalNames

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

/-- Generic base-ten inverse; this is NOT an enumeration of station states. -/
def decodeDecimal (cs : List Char) : Nat :=
  Nat.ofDigitChars 10 cs 0

theorem decodeDecimal_encode (n : Nat) :
    decodeDecimal (Nat.toDigits 10 n) = n := by
  simp only [decodeDecimal, Nat.ofDigitChars_ten_toDigits]

/-- The decimal text representation is injective at every natural number. -/
theorem decimal_repr_injective (a b : Nat)
    (h : toString a = toString b) : a = b := by
  have hd : Nat.toDigits 10 a = Nat.toDigits 10 b := by
    simpa only [Nat.toList_repr, Nat.toString_eq_repr] using
      congrArg String.toList h
  calc
    a = decodeDecimal (Nat.toDigits 10 a) :=
      (decodeDecimal_encode a).symm
    _ = decodeDecimal (Nat.toDigits 10 b) := congrArg decodeDecimal hd
    _ = b := decodeDecimal_encode b

#print axioms decodeDecimal_encode
#print axioms decimal_repr_injective

end Tile.Construction.Family.DecimalNames
