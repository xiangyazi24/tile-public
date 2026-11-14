/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.G1P5ProbeState

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.ProbeDigits1

open Tile.Section4.Round3.Q6StructuralState
  (Word Prefix prefixes bitWord bitWords separatorWord bitOrZeroSeparator)
open Tile.Section4.Round3.Q6StructuralTransition
  (bitOrZeroSeparatorOptions emptyProbe emptyEnd isBit)
open Tile.Section4.Round3.Q6StructuralProbeState
  (State step symbolStep outputSymbol)
open Tile.Section4.Round3.Q6serGen (PState pdelta pP pE)
open Tile.Section4.Round3.ProbeState (sourceState sourceState_pE)

/-! Elementary list facts, independent of the numeric driver. -/

private theorem take_snoc_getD (w : Word) (n : Nat) (d : Bool)
    (hn : n < w.length) :
    w.take n ++ [w.getD n d] = w.take (n + 1) := by
  induction w generalizing n with
  | nil => simp at hn
  | cons a w ih =>
      cases n with
      | zero => rfl
      | succ n =>
          change a :: (w.take n ++ [w.getD n d]) =
            a :: w.take (n + 1)
          exact congrArg (List.cons a) (ih n (by simpa using hn))

private theorem bit_of_snoc_prefix (w : Word) (n : Nat) (b : Bool)
    (hn : n < w.length) (hp : w.take n ++ [b] <+: w) :
    b = w.getD n false := by
  induction w generalizing n with
  | nil => simp at hn
  | cons a w ih =>
      cases n with
      | zero =>
          change b = a
          obtain ⟨tail, ht⟩ := hp
          change b :: tail = a :: w at ht
          exact (List.cons.inj ht).1
      | succ n =>
          change b = w.getD n false
          apply ih n (by simpa using hn)
          obtain ⟨tail, ht⟩ := hp
          refine ⟨tail, ?_⟩
          change a :: ((w.take n ++ [b]) ++ tail) = a :: w at ht
          exact (List.cons.inj ht).2

private theorem prefix_length_lt {words : Finset Word} {u : Word}
    (hu : u ∈ prefixes words) : u.length < 6 := by
  unfold prefixes at hu
  obtain ⟨w, _, hm⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hm
  rw [← he, List.length_take]
  exact lt_of_le_of_lt (Nat.min_le_left _ _) (Finset.mem_range.mp hn)

private theorem fullWord_not_prefix (w : Word) (hw : w.length = 6) :
    w ∉ prefixes bitOrZeroSeparator := by
  intro hm
  have ht := prefix_length_lt hm
  rw [hw] at ht
  omega

private def zeros : Nat → Word
  | 0 => []
  | n + 1 => false :: zeros n

private theorem getD_zero_stem (k n : Nat) (tail : Word) (d : Bool)
    (hn : n < k) :
    (zeros k ++ tail).getD n d = false := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
      cases n with
      | zero => rfl
      | succ n =>
          change (zeros k ++ tail).getD n d = false
          exact ih n (by omega)

/-- A list abbreviation only: bitWord x has tag false, and the permitted
separator has tag true and payload false. -/
private def framedWord (tag digit : Bool) : Word :=
  [false, false, false, tag, digit, false]

private theorem framed_before (tag digit : Bool) (n : Nat) (d : Bool)
    (hn : n < 3) : (framedWord tag digit).getD n d = false := by
  change (zeros 3 ++ [tag, digit, false]).getD n d = false
  exact getD_zero_stem 3 n [tag, digit, false] d hn

private theorem take_common (tag digit otherTag otherDigit : Bool)
    (n : Nat) (hn : n ≤ 3) :
    (framedWord tag digit).take n =
      (framedWord otherTag otherDigit).take n := by
  change (zeros 3 ++ [tag, digit, false]).take n =
    (zeros 3 ++ [otherTag, otherDigit, false]).take n
  have hn' : n ≤ (zeros 3).length := hn
  simp only [List.take_append_of_le_length hn']

private theorem output_bit (borrow x : Bool) :
    outputSymbol borrow (bitWord x) = bitWord (x != borrow) := by
  cases borrow <;> cases x <;> rfl

private theorem output_separator (borrow : Bool) :
    outputSymbol borrow (separatorWord false) = separatorWord false := rfl

private theorem isBit_bit (x : Bool) : isBit (bitWord x) = true := by
  cases x <;> rfl

private theorem isBit_separator : isBit (separatorWord false) = false := rfl

/-! Constructed prefixes of the original three words. -/

def prefixFromWord (w : Word) (hw : w ∈ bitOrZeroSeparator)
    (i : Fin 6) : Prefix bitOrZeroSeparator :=
  ⟨w.take i.val, by
    unfold prefixes
    apply Finset.mem_biUnion.mpr
    refine ⟨w, hw, ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩⟩

def digitPrefix (x : Bool) (i : Fin 6) : Prefix bitOrZeroSeparator :=
  prefixFromWord (bitWord x)
    (by cases x <;> simp [bitOrZeroSeparator, bitWords]) i

def separatorPrefix (i : Fin 6) : Prefix bitOrZeroSeparator :=
  prefixFromWord (separatorWord false) (by simp [bitOrZeroSeparator]) i

theorem digitPrefix_length (x : Bool) (i : Fin 6) :
    (digitPrefix x i).val.length = i.val := by
  change ((bitWord x).take i.val).length = i.val
  rw [List.length_take]
  change min i.val 6 = i.val
  exact Nat.min_eq_left (Nat.le_of_lt i.isLt)

theorem separatorPrefix_length (i : Fin 6) :
    (separatorPrefix i).val.length = i.val := by
  change ((separatorWord false).take i.val).length = i.val
  rw [List.length_take]
  change min i.val 6 = i.val
  exact Nat.min_eq_left (Nat.le_of_lt i.isLt)

/-- Every prefix retains an actual source-word witness. -/
theorem prefixAt_surjective (p : Prefix bitOrZeroSeparator) :
    (∃ (x : Bool) (i : Fin 6), digitPrefix x i = p) ∨
      (∃ i : Fin 6, separatorPrefix i = p) := by
  rcases p with ⟨u, hu⟩
  unfold prefixes at hu
  obtain ⟨w, hw, hm⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hm
  have hw' : w = separatorWord false ∨
      w = bitWord false ∨ w = bitWord true := by
    simpa [bitOrZeroSeparator, bitWords] using hw
  rcases hw' with rfl | rfl | rfl
  · exact Or.inr ⟨⟨n, Finset.mem_range.mp hn⟩, Subtype.ext he⟩
  · exact Or.inl ⟨false, ⟨n, Finset.mem_range.mp hn⟩, Subtype.ext he⟩
  · exact Or.inl ⟨true, ⟨n, Finset.mem_range.mp hn⟩, Subtype.ext he⟩

/-- Four shared nodes; two branch nodes; two digit tails; one separator tail. -/
inductive Index where
  | stem (i : Fin 4)
  | branch (tag : Bool)
  | bitLast (digit : Bool)
  | separatorLast
  deriving DecidableEq

def stemPrefix (i : Fin 4) : Prefix bitOrZeroSeparator :=
  digitPrefix false ⟨i.val, by have := i.isLt; omega⟩

def stemSucc (i : Fin 4) (hi : i.val < 3) : Fin 4 :=
  ⟨i.val + 1, by omega⟩

def branchPrefix : Bool → Prefix bitOrZeroSeparator
  | false => digitPrefix false 4
  | true => separatorPrefix 4

def prefixOfIndex : Index → Prefix bitOrZeroSeparator
  | .stem i => stemPrefix i
  | .branch tag => branchPrefix tag
  | .bitLast x => digitPrefix x 5
  | .separatorLast => separatorPrefix 5

theorem stemPrefix_length (i : Fin 4) :
    (stemPrefix i).val.length = i.val := by
  exact digitPrefix_length false ⟨i.val, by have := i.isLt; omega⟩

theorem branchPrefix_length (tag : Bool) :
    (branchPrefix tag).val.length = 4 := by
  cases tag <;> rfl

/-- Coverage uses word witnesses and the strict-prefix length bound. -/
theorem prefixOfIndex_surjective (p : Prefix bitOrZeroSeparator) :
    ∃ j : Index, prefixOfIndex j = p := by
  rcases prefixAt_surjective p with ⟨x, i, rfl⟩ | ⟨i, rfl⟩
  · by_cases hi : i.val < 4
    · refine ⟨.stem ⟨i.val, hi⟩, ?_⟩
      apply Subtype.ext
      change (framedWord false false).take i.val =
        (framedWord false x).take i.val
      exact take_common false false false x i.val (by omega)
    · have hc : i.val = 4 ∨ i.val = 5 := by have := i.isLt; omega
      rcases hc with h4 | h5
      · have he : i = (4 : Fin 6) := Fin.ext h4
        subst i
        exact ⟨.branch false, rfl⟩
      · have he : i = (5 : Fin 6) := Fin.ext h5
        subst i
        exact ⟨.bitLast x, rfl⟩
  · by_cases hi : i.val < 4
    · refine ⟨.stem ⟨i.val, hi⟩, ?_⟩
      apply Subtype.ext
      change (framedWord false false).take i.val =
        (framedWord true false).take i.val
      exact take_common false false true false i.val (by omega)
    · have hc : i.val = 4 ∨ i.val = 5 := by have := i.isLt; omega
      rcases hc with h4 | h5
      · have he : i = (4 : Fin 6) := Fin.ext h4
        subst i
        exact ⟨.branch true, rfl⟩
      · have he : i = (5 : Fin 6) := Fin.ext h5
        subst i
        exact ⟨.separatorLast, rfl⟩

/-- Decode the length, then the branch marker, then the saved input digit. -/
def indexOfPrefix (p : Prefix bitOrZeroSeparator) : Index :=
  if h : p.val.length < 4 then .stem ⟨p.val.length, h⟩
  else if p.val.length = 4 then .branch (p.val.getD 3 false)
  else if p.val.getD 3 false then .separatorLast
  else .bitLast (p.val.getD 4 false)

theorem indexOfPrefix_prefixOfIndex (j : Index) :
    indexOfPrefix (prefixOfIndex j) = j := by
  cases j with
  | stem i =>
      have hl : (prefixOfIndex (.stem i)).val.length = i.val :=
        stemPrefix_length i
      have hh : (prefixOfIndex (.stem i)).val.length < 4 := by
        rw [hl]
        exact i.isLt
      unfold indexOfPrefix
      rw [dif_pos hh]
      exact congrArg Index.stem (Fin.ext hl)
  | branch tag => cases tag <;> rfl
  | bitLast x => rfl
  | separatorLast => rfl

theorem prefixOfIndex_indexOfPrefix (p : Prefix bitOrZeroSeparator) :
    prefixOfIndex (indexOfPrefix p) = p := by
  obtain ⟨j, rfl⟩ := prefixOfIndex_surjective p
  rw [indexOfPrefix_prefixOfIndex]

/-! Original numeric constructors for the nine DIGITS1 prefix nodes. -/

def numericStem (borrow : Bool) (i : Fin 4) : PState :=
  match borrow, i.val with
  | false, 0 => .p_P_b0_seen1_p
  | false, 1 => .p_P_b0_seen1_p0
  | false, 2 => .p_P_b0_seen1_p00
  | false, _ => .p_P_b0_seen1_p000
  | true, 0 => .p_P_b1_seen1_p
  | true, 1 => .p_P_b1_seen1_p0
  | true, 2 => .p_P_b1_seen1_p00
  | true, _ => .p_P_b1_seen1_p000

def numericBranch : Bool → Bool → PState
  | false, false => .p_P_b0_seen1_p0000
  | false, true => .p_P_b0_seen1_p0001
  | true, false => .p_P_b1_seen1_p0000
  | true, true => .p_P_b1_seen1_p0001

def numericTail : Bool → Bool → PState
  | false, false => .p_P_b0_seen1_p00000
  | false, true => .p_P_b0_seen1_p00001
  | true, false => .p_P_b1_seen1_p00000
  | true, true => .p_P_b1_seen1_p00001

def numericSeparatorLast : Bool → PState
  | false => .p_P_b0_seen1_p00010
  | true => .p_P_b1_seen1_p00010

def numeric (borrow : Bool) : Index → PState
  | .stem i => numericStem borrow i
  | .branch tag => numericBranch borrow tag
  | .bitLast x => numericTail borrow x
  | .separatorLast => numericSeparatorLast borrow

/-- These equations reduce the imported constructor interpretation itself. -/
theorem sourceState_numericStem (borrow : Bool) (i : Fin 4) :
    sourceState (numericStem borrow i) = .digits1 borrow (stemPrefix i) := by
  cases borrow <;> fin_cases i <;> rfl

theorem sourceState_numericBranch (borrow tag : Bool) :
    sourceState (numericBranch borrow tag) =
      .digits1 borrow (branchPrefix tag) := by
  cases borrow <;> cases tag <;> rfl

theorem sourceState_numericTail (borrow x : Bool) :
    sourceState (numericTail borrow x) = .digits1 borrow (digitPrefix x 5) := by
  cases borrow <;> cases x <;> rfl

theorem sourceState_numericSeparatorLast (borrow : Bool) :
    sourceState (numericSeparatorLast borrow) =
      .digits1 borrow (separatorPrefix 5) := by
  cases borrow <;> rfl

theorem sourceState_numeric (borrow : Bool) (j : Index) :
    sourceState (numeric borrow j) = .digits1 borrow (prefixOfIndex j) := by
  cases j with
  | stem i => exact sourceState_numericStem borrow i
  | branch tag => exact sourceState_numericBranch borrow tag
  | bitLast x => exact sourceState_numericTail borrow x
  | separatorLast => exact sourceState_numericSeparatorLast borrow

theorem numeric_covers (borrow : Bool) (p : Prefix bitOrZeroSeparator) :
    ∃ j : Index, sourceState (numeric borrow j) = .digits1 borrow p := by
  obtain ⟨j, rfl⟩ := prefixOfIndex_surjective p
  exact ⟨j, sourceState_numeric borrow j⟩

/-- Only entry states have an empty prefix. -/
theorem sourceState_finish (borrow : Bool) :
    sourceState (pP borrow true) = .digits1 borrow emptyProbe := by
  cases borrow <;> rfl

theorem numeric_stem_zero (borrow : Bool) (i : Fin 4) (hi : i.val < 3) :
    pdelta (numericStem borrow i) false =
      (false, numericStem borrow (stemSucc i hi)) := by
  rcases i with ⟨n, hn⟩
  change n < 3 at hi
  have hc : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hc with rfl | rfl | rfl <;> cases borrow <;> rfl

theorem numeric_stem_one (borrow : Bool) (i : Fin 4) (hi : i.val < 3) :
    pdelta (numericStem borrow i) true = (true, .p_BAD) := by
  rcases i with ⟨n, hn⟩
  change n < 3 at hi
  have hc : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hc with rfl | rfl | rfl <;> cases borrow <;> rfl

theorem numeric_branch (borrow b : Bool) :
    pdelta (numericStem borrow 3) b = (b, numericBranch borrow b) := by
  cases borrow <;> cases b <;> rfl

theorem numeric_payload (borrow b : Bool) :
    pdelta (numericBranch borrow false) b =
      ((b != borrow : Bool), numericTail borrow b) := by
  cases borrow <;> cases b <;> rfl

theorem numeric_last_zero (borrow x : Bool) :
    pdelta (numericTail borrow x) false =
      (false, pP (borrow && (!x : Bool)) true) := by
  cases borrow <;> cases x <;> rfl

theorem numeric_last_one (borrow x : Bool) :
    pdelta (numericTail borrow x) true = (true, .p_BAD) := by
  cases borrow <;> cases x <;> rfl

theorem numeric_separator_zero (borrow : Bool) :
    pdelta (numericBranch borrow true) false =
      (false, numericSeparatorLast borrow) := by
  cases borrow <;> rfl

theorem numeric_separator_one (borrow : Bool) :
    pdelta (numericBranch borrow true) true = (true, .p_BAD) := by
  cases borrow <;> rfl

theorem numeric_separator_last_zero (borrow : Bool) :
    pdelta (numericSeparatorLast borrow) false = (false, pE borrow) := by
  cases borrow <;> rfl

theorem numeric_separator_last_one (borrow : Bool) :
    pdelta (numericSeparatorLast borrow) true = (true, .p_BAD) := by
  cases borrow <;> rfl

/-! Unfold the actual typed DIGITS1 clause. The filter and lookup premises
in these private helpers are proved below, not exported as assumptions. -/

private theorem digits_continue (borrow : Bool) (p : Prefix bitOrZeroSeparator)
    (b o : Bool) (w : Word)
    (hc : (bitOrZeroSeparatorOptions.filter fun u =>
      p.val ++ [b] <+: u).head? = some w)
    (hm : p.val ++ [b] ∈ prefixes bitOrZeroSeparator)
    (hw : (outputSymbol borrow w).getD p.val.length b = o) :
    step (.digits1 borrow p) b =
      (o, .digits1 borrow ⟨p.val ++ [b], hm⟩) := by
  have hw' : ((outputSymbol borrow w)[p.val.length]?).getD b = o := hw
  simp [step, symbolStep, hc, hm, hw']

private theorem digits_finish_bit (borrow : Bool)
    (p : Prefix bitOrZeroSeparator) (b o x : Bool) (w : Word)
    (hc : (bitOrZeroSeparatorOptions.filter fun u =>
      p.val ++ [b] <+: u).head? = some w)
    (hm : p.val ++ [b] ∉ prefixes bitOrZeroSeparator)
    (hw : (outputSymbol borrow w).getD p.val.length b = o)
    (hb : isBit w = true) (hx : w.getD 4 false = x) :
    step (.digits1 borrow p) b =
      (o, .digits1 (borrow && (!x : Bool)) emptyProbe) := by
  have hw' : ((outputSymbol borrow w)[p.val.length]?).getD b = o := hw
  have hx' : (w[4]?).getD false = x := hx
  simp [step, symbolStep, hc, hm, hw', hb, hx']

private theorem digits_finish_separator (borrow : Bool)
    (p : Prefix bitOrZeroSeparator) (b o : Bool) (w : Word)
    (hc : (bitOrZeroSeparatorOptions.filter fun u =>
      p.val ++ [b] <+: u).head? = some w)
    (hm : p.val ++ [b] ∉ prefixes bitOrZeroSeparator)
    (hw : (outputSymbol borrow w).getD p.val.length b = o)
    (hb : isBit w = false) :
    step (.digits1 borrow p) b = (o, .ending borrow emptyEnd) := by
  have hw' : ((outputSymbol borrow w)[p.val.length]?).getD b = o := hw
  simp [step, symbolStep, hc, hm, hw', hb]

private theorem digits_reject (borrow : Bool) (p : Prefix bitOrZeroSeparator)
    (b : Bool)
    (hc : (bitOrZeroSeparatorOptions.filter fun u =>
      p.val ++ [b] <+: u).head? = none) :
    step (.digits1 borrow p) b = (b, .bad) := by
  simp [step, symbolStep, hc]

/-! Shared stem: its position remains symbolic in the typed proof. -/

private theorem stem_extension (tag digit : Bool) (i : Fin 4)
    (hi : i.val < 3) :
    (stemPrefix i).val ++ [false] =
      (framedWord tag digit).take (i.val + 1) := by
  change (framedWord false false).take i.val ++ [false] =
    (framedWord tag digit).take (i.val + 1)
  calc
    _ = (framedWord tag digit).take i.val ++
        [(framedWord tag digit).getD i.val false] := by
      rw [take_common false false tag digit i.val (Nat.le_of_lt hi),
        framed_before tag digit i.val false hi]
    _ = _ := take_snoc_getD (framedWord tag digit) i.val false (by
      change i.val < 6
      have := i.isLt
      omega)

private theorem stem_candidate (tag digit : Bool) (i : Fin 4)
    (hi : i.val < 3) :
    (stemPrefix i).val ++ [false] <+: framedWord tag digit := by
  rw [stem_extension tag digit i hi]
  exact ⟨(framedWord tag digit).drop (i.val + 1),
    List.take_append_drop _ _⟩

private theorem stem_reject (tag digit : Bool) (i : Fin 4)
    (hi : i.val < 3) :
    ¬ ((stemPrefix i).val ++ [true] <+: framedWord tag digit) := by
  intro hp
  change (framedWord false false).take i.val ++ [true] <+:
    framedWord tag digit at hp
  rw [take_common false false tag digit i.val (Nat.le_of_lt hi)] at hp
  have he : true = (framedWord tag digit).getD i.val false :=
    bit_of_snoc_prefix (framedWord tag digit) i.val true (by
      change i.val < 6
      have := i.isLt
      omega) hp
  rw [framed_before tag digit i.val false hi] at he
  cases he

theorem typed_stem_zero (borrow : Bool) (i : Fin 4) (hi : i.val < 3) :
    step (.digits1 borrow (stemPrefix i)) false =
      (false, .digits1 borrow (stemPrefix (stemSucc i hi))) := by
  have hc : (bitOrZeroSeparatorOptions.filter fun u =>
      (stemPrefix i).val ++ [false] <+: u).head? = some (bitWord false) := by
    change (([framedWord false false, framedWord false true,
      framedWord true false] : List Word).filter fun u =>
        (stemPrefix i).val ++ [false] <+: u).head? =
          some (framedWord false false)
    have h0 := stem_candidate false false i hi
    have h1 := stem_candidate false true i hi
    have hs := stem_candidate true false i hi
    simp [h0, h1, hs]
  have he : (stemPrefix i).val ++ [false] =
      (stemPrefix (stemSucc i hi)).val := stem_extension false false i hi
  have hm : (stemPrefix i).val ++ [false] ∈ prefixes bitOrZeroSeparator := by
    rw [he]
    exact (stemPrefix (stemSucc i hi)).property
  have hw : (outputSymbol borrow (bitWord false)).getD
      (stemPrefix i).val.length false = false := by
    rw [output_bit, stemPrefix_length]
    exact framed_before false (false != borrow) i.val false hi
  have hs := digits_continue borrow (stemPrefix i) false false
    (bitWord false) hc hm hw
  have hp : (⟨(stemPrefix i).val ++ [false], hm⟩ :
      Prefix bitOrZeroSeparator) = stemPrefix (stemSucc i hi) := Subtype.ext he
  rw [hp] at hs
  exact hs

theorem typed_stem_one (borrow : Bool) (i : Fin 4) (hi : i.val < 3) :
    step (.digits1 borrow (stemPrefix i)) true = (true, .bad) := by
  refine digits_reject borrow (stemPrefix i) true ?_
  change (([framedWord false false, framedWord false true,
    framedWord true false] : List Word).filter fun u =>
      (stemPrefix i).val ++ [true] <+: u).head? = none
  have h0 := stem_reject false false i hi
  have h1 := stem_reject false true i hi
  have hs := stem_reject true false i hi
  simp [h0, h1, hs]

/-! Structural prefix tests at the branch, payload, and closing positions. -/

private theorem branch_prefix_iff (b tag digit : Bool) :
    (stemPrefix (3 : Fin 4)).val ++ [b] <+: framedWord tag digit ↔
      b = tag := by
  constructor
  · intro hp
    exact bit_of_snoc_prefix (framedWord tag digit) 3 b (by
      change 3 < 6
      omega) hp
  · rintro rfl
    exact ⟨[digit, false], rfl⟩

private theorem payload_prefix_iff (tag b otherTag digit : Bool) :
    (framedWord tag false).take 4 ++ [b] <+: framedWord otherTag digit ↔
      tag = otherTag ∧ b = digit := by
  constructor
  · rintro ⟨tail, ht⟩
    change false :: false :: false :: tag :: b :: tail =
      false :: false :: false :: otherTag :: digit :: false :: [] at ht
    have h1 := (List.cons.inj ht).2
    have h2 := (List.cons.inj h1).2
    have h3 := (List.cons.inj h2).2
    exact ⟨(List.cons.inj h3).1,
      (List.cons.inj (List.cons.inj h3).2).1⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨[false], rfl⟩

private theorem last_prefix_iff (tag digit b otherTag otherDigit : Bool) :
    (framedWord tag digit).take 5 ++ [b] <+:
        framedWord otherTag otherDigit ↔
      tag = otherTag ∧ digit = otherDigit ∧ b = false := by
  constructor
  · rintro ⟨tail, ht⟩
    change false :: false :: false :: tag :: digit :: b :: tail =
      false :: false :: false :: otherTag :: otherDigit :: false :: [] at ht
    have h1 := (List.cons.inj ht).2
    have h2 := (List.cons.inj h1).2
    have h3 := (List.cons.inj h2).2
    have h4 := (List.cons.inj h3).2
    have h5 := (List.cons.inj h4).2
    exact ⟨(List.cons.inj h3).1, (List.cons.inj h4).1,
      (List.cons.inj h5).1⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨[], rfl⟩

private theorem branch_head (b : Bool) :
    (bitOrZeroSeparatorOptions.filter fun u =>
      (stemPrefix (3 : Fin 4)).val ++ [b] <+: u).head? =
        some (if b then separatorWord false else bitWord false) := by
  change (([framedWord false false, framedWord false true,
    framedWord true false] : List Word).filter fun u =>
      (stemPrefix (3 : Fin 4)).val ++ [b] <+: u).head? =
        some (if b then framedWord true false else framedWord false false)
  cases b <;> simp [branch_prefix_iff]

private theorem payload_head (b : Bool) :
    (bitOrZeroSeparatorOptions.filter fun u =>
      (branchPrefix false).val ++ [b] <+: u).head? = some (bitWord b) := by
  change (([framedWord false false, framedWord false true,
    framedWord true false] : List Word).filter fun u =>
      (framedWord false false).take 4 ++ [b] <+: u).head? =
        some (framedWord false b)
  cases b <;> simp [payload_prefix_iff]

private theorem last_head_zero (x : Bool) :
    (bitOrZeroSeparatorOptions.filter fun u =>
      (digitPrefix x (5 : Fin 6)).val ++ [false] <+: u).head? =
        some (bitWord x) := by
  change (([framedWord false false, framedWord false true,
    framedWord true false] : List Word).filter fun u =>
      (framedWord false x).take 5 ++ [false] <+: u).head? =
        some (framedWord false x)
  cases x <;> simp [last_prefix_iff]

private theorem last_head_one (x : Bool) :
    (bitOrZeroSeparatorOptions.filter fun u =>
      (digitPrefix x (5 : Fin 6)).val ++ [true] <+: u).head? = none := by
  change (([framedWord false false, framedWord false true,
    framedWord true false] : List Word).filter fun u =>
      (framedWord false x).take 5 ++ [true] <+: u).head? = none
  simp [last_prefix_iff]

private theorem separator_payload_head (b : Bool) :
    (bitOrZeroSeparatorOptions.filter fun u =>
      (branchPrefix true).val ++ [b] <+: u).head? =
        (if b then none else some (separatorWord false)) := by
  change (([framedWord false false, framedWord false true,
    framedWord true false] : List Word).filter fun u =>
      (framedWord true false).take 4 ++ [b] <+: u).head? =
        (if b then none else some (framedWord true false))
  cases b <;> simp [payload_prefix_iff]

private theorem separator_last_head (b : Bool) :
    (bitOrZeroSeparatorOptions.filter fun u =>
      (separatorPrefix (5 : Fin 6)).val ++ [b] <+: u).head? =
        (if b then none else some (separatorWord false)) := by
  change (([framedWord false false, framedWord false true,
    framedWord true false] : List Word).filter fun u =>
      (framedWord true false).take 5 ++ [b] <+: u).head? =
        (if b then none else some (framedWord true false))
  cases b <;> simp [last_prefix_iff]

/-! Actual typed transitions for all nodes after the shared stem. -/

/-- The fourth input bit is copied and selects the branch. -/
theorem typed_branch (borrow b : Bool) :
    step (.digits1 borrow (stemPrefix 3)) b =
      (b, .digits1 borrow (branchPrefix b)) := by
  cases b with
  | false =>
      refine digits_continue borrow (stemPrefix 3) false false (bitWord false)
        (branch_head false) (branchPrefix false).property ?_
      rw [output_bit, stemPrefix_length]
      rfl
  | true =>
      refine digits_continue borrow (stemPrefix 3) true true (separatorWord false)
        (branch_head true) (branchPrefix true).property ?_
      rw [output_separator, stemPrefix_length]
      rfl

/-- The output is XOR with borrow; the prefix saves the original input. -/
theorem typed_payload (borrow b : Bool) :
    step (.digits1 borrow (branchPrefix false)) b =
      ((b != borrow : Bool), .digits1 borrow (digitPrefix b 5)) := by
  refine digits_continue borrow (branchPrefix false) b (b != borrow) (bitWord b)
    (payload_head b) (digitPrefix b 5).property ?_
  rw [output_bit, branchPrefix_length]
  rfl

/-- Completing a digit resets the prefix and updates the pending borrow. -/
theorem typed_last_zero (borrow x : Bool) :
    step (.digits1 borrow (digitPrefix x 5)) false =
      (false, .digits1 (borrow && (!x : Bool)) emptyProbe) := by
  refine digits_finish_bit borrow (digitPrefix x 5) false false x (bitWord x)
    (last_head_zero x) ?_ ?_ (isBit_bit x) rfl
  · change bitWord x ∉ prefixes bitOrZeroSeparator
    exact fullWord_not_prefix (bitWord x) rfl
  · rw [output_bit, digitPrefix_length]
    rfl

theorem typed_last_one (borrow x : Bool) :
    step (.digits1 borrow (digitPrefix x 5)) true = (true, .bad) := by
  exact digits_reject borrow (digitPrefix x 5) true (last_head_one x)

theorem typed_separator_zero (borrow : Bool) :
    step (.digits1 borrow (branchPrefix true)) false =
      (false, .digits1 borrow (separatorPrefix 5)) := by
  refine digits_continue borrow (branchPrefix true) false false
    (separatorWord false) (separator_payload_head false)
    (separatorPrefix 5).property ?_
  rw [output_separator, branchPrefix_length]
  rfl

theorem typed_separator_one (borrow : Bool) :
    step (.digits1 borrow (branchPrefix true)) true = (true, .bad) := by
  exact digits_reject borrow (branchPrefix true) true (separator_payload_head true)

/-- Completing the separator enters END with the same borrow. -/
theorem typed_separator_last_zero (borrow : Bool) :
    step (.digits1 borrow (separatorPrefix 5)) false =
      (false, .ending borrow emptyEnd) := by
  refine digits_finish_separator borrow (separatorPrefix 5) false false
    (separatorWord false) (separator_last_head false) ?_ ?_ isBit_separator
  · change separatorWord false ∉ prefixes bitOrZeroSeparator
    exact fullWord_not_prefix (separatorWord false) rfl
  · rw [output_separator, separatorPrefix_length]
    rfl

theorem typed_separator_last_one (borrow : Bool) :
    step (.digits1 borrow (separatorPrefix 5)) true = (true, .bad) := by
  exact digits_reject borrow (separatorPrefix 5) true (separator_last_head true)

/-! Pair-valued commuting: both the emitted Bool and translated successor. -/

theorem digits1_commutes (borrow : Bool) (j : Index) (b : Bool) :
    ((pdelta (numeric borrow j) b).1,
      sourceState ((pdelta (numeric borrow j) b).2)) =
    step (sourceState (numeric borrow j)) b := by
  rw [sourceState_numeric borrow j]
  cases j with
  | stem i =>
      change ((pdelta (numericStem borrow i) b).1,
        sourceState ((pdelta (numericStem borrow i) b).2)) =
          step (.digits1 borrow (stemPrefix i)) b
      by_cases hi : i.val < 3
      · cases b with
        | false =>
            rw [numeric_stem_zero borrow i hi, typed_stem_zero borrow i hi]
            exact congrArg (fun s : State => (false, s))
              (sourceState_numericStem borrow (stemSucc i hi))
        | true =>
            rw [numeric_stem_one borrow i hi, typed_stem_one borrow i hi]
            rfl
      · have he : i = (3 : Fin 4) := Fin.ext (by have := i.isLt; omega)
        subst i
        rw [numeric_branch, typed_branch]
        exact congrArg (fun s : State => (b, s))
          (sourceState_numericBranch borrow b)
  | branch tag =>
      change ((pdelta (numericBranch borrow tag) b).1,
        sourceState ((pdelta (numericBranch borrow tag) b).2)) =
          step (.digits1 borrow (branchPrefix tag)) b
      cases tag with
      | false =>
          rw [numeric_payload, typed_payload]
          exact congrArg (fun s : State => ((b != borrow : Bool), s))
            (sourceState_numericTail borrow b)
      | true =>
          cases b with
          | false =>
              rw [numeric_separator_zero, typed_separator_zero]
              exact congrArg (fun s : State => (false, s))
                (sourceState_numericSeparatorLast borrow)
          | true =>
              rw [numeric_separator_one, typed_separator_one]
              rfl
  | bitLast x =>
      change ((pdelta (numericTail borrow x) b).1,
        sourceState ((pdelta (numericTail borrow x) b).2)) =
          step (.digits1 borrow (digitPrefix x 5)) b
      cases b with
      | false =>
          rw [numeric_last_zero, typed_last_zero]
          exact congrArg (fun s : State => (false, s))
            (sourceState_finish (borrow && (!x : Bool)))
      | true =>
          rw [numeric_last_one, typed_last_one]
          rfl
  | separatorLast =>
      change ((pdelta (numericSeparatorLast borrow) b).1,
        sourceState ((pdelta (numericSeparatorLast borrow) b).2)) =
          step (.digits1 borrow (separatorPrefix 5)) b
      cases b with
      | false =>
          rw [numeric_separator_last_zero, typed_separator_last_zero]
          exact congrArg (fun s : State => (false, s)) (sourceState_pE borrow)
      | true =>
          rw [numeric_separator_last_one, typed_separator_last_one]
          rfl

theorem digits1_written (borrow : Bool) (j : Index) (b : Bool) :
    (pdelta (numeric borrow j) b).1 =
      (step (sourceState (numeric borrow j)) b).1 :=
  congrArg Prod.fst (digits1_commutes borrow j b)

theorem digits1_next (borrow : Bool) (j : Index) (b : Bool) :
    sourceState ((pdelta (numeric borrow j) b).2) =
      (step (sourceState (numeric borrow j)) b).2 :=
  congrArg Prod.snd (digits1_commutes borrow j b)

/-! Arbitrary semantic-prefix interface; no commuting premise. -/

def numericOfPrefix (borrow : Bool) (p : Prefix bitOrZeroSeparator) : PState :=
  numeric borrow (indexOfPrefix p)

theorem sourceState_numericOfPrefix (borrow : Bool)
    (p : Prefix bitOrZeroSeparator) :
    sourceState (numericOfPrefix borrow p) = .digits1 borrow p := by
  unfold numericOfPrefix
  rw [sourceState_numeric, prefixOfIndex_indexOfPrefix]

theorem digits1_commutes_prefix (borrow : Bool)
    (p : Prefix bitOrZeroSeparator) (b : Bool) :
    ((pdelta (numericOfPrefix borrow p) b).1,
      sourceState ((pdelta (numericOfPrefix borrow p) b).2)) =
    step (.digits1 borrow p) b := by
  calc
    _ = step (sourceState (numericOfPrefix borrow p)) b :=
      digits1_commutes borrow (indexOfPrefix p) b
    _ = _ := by rw [sourceState_numericOfPrefix]

theorem digits1_written_prefix (borrow : Bool)
    (p : Prefix bitOrZeroSeparator) (b : Bool) :
    (pdelta (numericOfPrefix borrow p) b).1 =
      (step (.digits1 borrow p) b).1 :=
  congrArg Prod.fst (digits1_commutes_prefix borrow p b)

theorem digits1_next_prefix (borrow : Bool)
    (p : Prefix bitOrZeroSeparator) (b : Bool) :
    sourceState ((pdelta (numericOfPrefix borrow p) b).2) =
      (step (.digits1 borrow p) b).2 :=
  congrArg Prod.snd (digits1_commutes_prefix borrow p b)

/-- Original-constructor interfaces for phase assembly. -/
theorem digits1_commutes_stem (borrow : Bool) (i : Fin 4) (b : Bool) :
    ((pdelta (numericStem borrow i) b).1,
      sourceState ((pdelta (numericStem borrow i) b).2)) =
    step (sourceState (numericStem borrow i)) b :=
  digits1_commutes borrow (.stem i) b

theorem digits1_commutes_branch (borrow tag b : Bool) :
    ((pdelta (numericBranch borrow tag) b).1,
      sourceState ((pdelta (numericBranch borrow tag) b).2)) =
    step (sourceState (numericBranch borrow tag)) b :=
  digits1_commutes borrow (.branch tag) b

theorem digits1_commutes_tail (borrow x b : Bool) :
    ((pdelta (numericTail borrow x) b).1,
      sourceState ((pdelta (numericTail borrow x) b).2)) =
    step (sourceState (numericTail borrow x)) b :=
  digits1_commutes borrow (.bitLast x) b

theorem digits1_commutes_separator_last (borrow b : Bool) :
    ((pdelta (numericSeparatorLast borrow) b).1,
      sourceState ((pdelta (numericSeparatorLast borrow) b).2)) =
    step (sourceState (numericSeparatorLast borrow)) b :=
  digits1_commutes borrow .separatorLast b

#check sourceState_numeric
#check numeric_covers
#check digits1_commutes
#check digits1_written
#check digits1_next
#check sourceState_numericOfPrefix
#check digits1_commutes_prefix
#print axioms prefixOfIndex_surjective
#print axioms indexOfPrefix_prefixOfIndex
#print axioms prefixOfIndex_indexOfPrefix
#print axioms sourceState_numeric
#print axioms numeric_covers
#print axioms typed_stem_zero
#print axioms typed_stem_one
#print axioms typed_branch
#print axioms typed_payload
#print axioms typed_last_zero
#print axioms typed_last_one
#print axioms typed_separator_zero
#print axioms typed_separator_one
#print axioms typed_separator_last_zero
#print axioms typed_separator_last_one
#print axioms digits1_commutes
#print axioms digits1_written
#print axioms digits1_next
#print axioms sourceState_numericOfPrefix
#print axioms digits1_commutes_prefix
#print axioms digits1_written_prefix
#print axioms digits1_next_prefix

end Tile.Section4.Round3.ProbeDigits1
