/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FamilySelectSpelling

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.DecimalNames

open Tile.Section4.U4
open Tile.Section4.Round3.R5CommonSelectSourceDecoder (StateName)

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

theorem q_text_injective (a b : Nat)
    (h : StateName.text (.q a) = StateName.text (.q b)) :
    a = b := by
  change "q" ++ toString a = "q" ++ toString b at h
  exact decimal_repr_injective a b
    ((String.append_right_inj "q").mp h)

/-- The H.out spelling cannot be a q(decimal) spelling, regardless of n. -/
theorem text_Hout_only (a : StateName)
    (h : StateName.text a = "H.out") : a = .out := by
  cases a with
  | q n =>
    have hf := congrArg (fun s : String => s.toList.head?) h
    simp [StateName.text, String.toList_append] at hf
  | sel => simp [StateName.text] at h
  | al => simp [StateName.text] at h
  | pa => simp [StateName.text] at h
  | out => rfl

/-- The literal five-state prefix places H.out at index one; all remaining
    entries are q(k+1) and thus constructor-disjoint from H.out. -/
theorem stationStateNames_Hout_index (n : Nat)
    (h : FamilySelectSpelling.stationStateNames[n]? =
      some StateName.out) : n = 1 := by
  change (#[StateName.al, StateName.out, StateName.pa,
    StateName.sel, StateName.q 0] ++
      FamilySelectSpelling.stationPositiveQOrder.map
        (fun k => StateName.q (k + 1)))[n]? = _ at h
  by_cases hn : n < 5
  · rw [Array.getElem?_append_left (by simpa using hn)] at h
    interval_cases n <;> simp at h ⊢
  · have hn' : 5 ≤ n := Nat.le_of_not_gt hn
    rw [Array.getElem?_append_right (by simpa using hn')] at h
    simp only [Array.getElem?_map] at h
    obtain ⟨k, hk, heq⟩ := Option.map_eq_some_iff.mp h
    cases heq

/-- Universal H.out index decoder in the actual 2,904-entry ABI,
    proved from the array constructor rather than checking its entries. -/
theorem stationNames_Hout_index (n : Nat)
    (h : FamilySelectSpelling.stationNames[n]? = some "H.out") :
    n = 1 := by
  simp only [FamilySelectSpelling.stationNames,
    Array.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, ht⟩ := h
  have ha' : a = .out := text_Hout_only a ht
  subst a
  exact stationStateNames_Hout_index n ha

theorem stationNames_one :
    FamilySelectSpelling.stationNames[1]? = some "H.out" := by
  simp only [FamilySelectSpelling.stationNames,
    FamilySelectSpelling.stationStateNames]
  rw [Array.getElem?_map, Array.getElem?_append_left (by decide)]
  rfl

#print axioms decodeDecimal_encode
#print axioms decimal_repr_injective
#print axioms q_text_injective
#print axioms text_Hout_only
#print axioms stationStateNames_Hout_index
#print axioms stationNames_Hout_index
#print axioms stationNames_one

end Tile.Section4.Round3.DecimalNames
