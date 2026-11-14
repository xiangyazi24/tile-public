/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.G1P5ProbeState

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.ProbeDigits0

open Tile.Section4.Round3.Q6StructuralState
  (Word Prefix prefixes bitWord bitWords)
open Tile.Section4.Round3.Q6StructuralTransition
  (bitOptions bools emptyProbe)
open Tile.Section4.Round3.Q6StructuralProbeState
  (State step symbolStep outputSymbol)
open Tile.Section4.Round3.Q6serGen (PState pdelta pP)
open Tile.Section4.Round3.ProbeState (sourceState)

/-! Elementary word facts; no numeric driver states occur here. -/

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

private theorem word_before (x : Bool) (n : Nat) (d : Bool)
    (hn : n < 4) : (bitWord x).getD n d = false := by
  change (zeros 4 ++ [x, false]).getD n d = false
  exact getD_zero_stem 4 n [x, false] d hn

private theorem take_common (x y : Bool) (n : Nat) (hn : n ≤ 4) :
    (bitWord x).take n = (bitWord y).take n := by
  change (zeros 4 ++ [x, false]).take n =
    (zeros 4 ++ [y, false]).take n
  have hn' : n ≤ (zeros 4).length := hn
  simp only [List.take_append_of_le_length hn']

private theorem output_bit (x : Bool) :
    outputSymbol true (bitWord x) = bitWord (!x) := by
  cases x <;> rfl

/-! Prefixes are constructed from the original two source words. -/

def prefixAt (x : Bool) (i : Fin 6) : Prefix bitWords :=
  ⟨(bitWord x).take i.val, by
    unfold prefixes
    apply Finset.mem_biUnion.mpr
    refine ⟨bitWord x, by cases x <;> simp [bitWords], ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩⟩

theorem prefixAt_length (x : Bool) (i : Fin 6) :
    (prefixAt x i).val.length = i.val := by
  change ((bitWord x).take i.val).length = i.val
  rw [List.length_take]
  change min i.val 6 = i.val
  exact Nat.min_eq_left (Nat.le_of_lt i.isLt)

theorem prefixAt_surjective (p : Prefix bitWords) :
    ∃ (x : Bool) (i : Fin 6), prefixAt x i = p := by
  rcases p with ⟨u, hu⟩
  unfold prefixes at hu
  obtain ⟨w, hw, hm⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hm
  have hw' : w = bitWord false ∨ w = bitWord true := by
    simpa [bitWords] using hw
  rcases hw' with rfl | rfl
  · exact ⟨false, ⟨n, Finset.mem_range.mp hn⟩, Subtype.ext he⟩
  · exact ⟨true, ⟨n, Finset.mem_range.mp hn⟩, Subtype.ext he⟩

private theorem fullWord_not_prefix (x : Bool) :
    bitWord x ∉ prefixes bitWords := by
  intro hm
  have h := prefix_length_lt hm
  change 6 < 6 at h
  omega

/-- Five shared nodes, then one node for each input payload bit. -/
abbrev Index := Fin 5 ⊕ Bool

def stemPrefix (i : Fin 5) : Prefix bitWords :=
  prefixAt false ⟨i.val, by have := i.isLt; omega⟩

def stemSucc (i : Fin 5) (hi : i.val < 4) : Fin 5 :=
  ⟨i.val + 1, by omega⟩

def prefixOfIndex : Index → Prefix bitWords
  | .inl i => stemPrefix i
  | .inr x => prefixAt x 5

theorem stemPrefix_length (i : Fin 5) :
    (stemPrefix i).val.length = i.val := by
  exact prefixAt_length false ⟨i.val, by have := i.isLt; omega⟩

/-- Coverage follows from a word witness and its proper-prefix length. -/
theorem prefixOfIndex_surjective (p : Prefix bitWords) :
    ∃ j : Index, prefixOfIndex j = p := by
  obtain ⟨x, i, rfl⟩ := prefixAt_surjective p
  by_cases hi : i.val < 5
  · refine ⟨Sum.inl ⟨i.val, hi⟩, ?_⟩
    apply Subtype.ext
    change (bitWord false).take i.val = (bitWord x).take i.val
    exact take_common false x i.val (by omega)
  · have hv : i.val = 5 := by have := i.isLt; omega
    have he : i = (5 : Fin 6) := Fin.ext hv
    subst i
    exact ⟨Sum.inr x, rfl⟩

/-- Deterministic trie index: the fifth input bit is used only at length 5. -/
def indexOfPrefix (p : Prefix bitWords) : Index :=
  if h : p.val.length < 5 then .inl ⟨p.val.length, h⟩
  else .inr (p.val.getD 4 false)

theorem indexOfPrefix_prefixOfIndex (j : Index) :
    indexOfPrefix (prefixOfIndex j) = j := by
  cases j with
  | inl i =>
      have hl : (prefixOfIndex (Sum.inl i)).val.length = i.val :=
        stemPrefix_length i
      have hh : (prefixOfIndex (Sum.inl i)).val.length < 5 := by
        rw [hl]
        exact i.isLt
      unfold indexOfPrefix
      rw [dif_pos hh]
      exact congrArg (fun k : Fin 5 => (Sum.inl k : Index)) (Fin.ext hl)
  | inr x => rfl

theorem prefixOfIndex_indexOfPrefix (p : Prefix bitWords) :
    prefixOfIndex (indexOfPrefix p) = p := by
  obtain ⟨j, rfl⟩ := prefixOfIndex_surjective p
  rw [indexOfPrefix_prefixOfIndex]

/-! The original seven numeric constructors, not a replacement driver. -/

def numericStem (i : Fin 5) : PState :=
  match i.val with
  | 0 => .p_P_b1_seen0_p
  | 1 => .p_P_b1_seen0_p0
  | 2 => .p_P_b1_seen0_p00
  | 3 => .p_P_b1_seen0_p000
  | _ => .p_P_b1_seen0_p0000

def numericTail : Bool → PState
  | false => .p_P_b1_seen0_p00000
  | true => .p_P_b1_seen0_p00001

def numeric : Index → PState
  | .inl i => numericStem i
  | .inr x => numericTail x

/-- These reduce the given sourceState; its definition is not changed. -/
theorem sourceState_numericStem (i : Fin 5) :
    sourceState (numericStem i) = .digits0 (stemPrefix i) := by
  fin_cases i <;> rfl

theorem sourceState_numericTail (x : Bool) :
    sourceState (numericTail x) = .digits0 (prefixAt x 5) := by
  cases x <;> rfl

theorem sourceState_numeric (j : Index) :
    sourceState (numeric j) = .digits0 (prefixOfIndex j) := by
  cases j with
  | inl i => exact sourceState_numericStem i
  | inr x => exact sourceState_numericTail x

/-- Only the completion destination is translated; no DIGITS1 step is used. -/
theorem sourceState_finish (x : Bool) :
    sourceState (pP (!x) true) = .digits1 (!x) emptyProbe := by
  cases x <;> rfl

/-- The four original accepted shared-stem clauses. -/
theorem numeric_stem_zero (i : Fin 5) (hi : i.val < 4) :
    pdelta (numericStem i) false =
      (false, numericStem (stemSucc i hi)) := by
  rcases i with ⟨n, hn⟩
  change n < 4 at hi
  have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> rfl

/-- The four original rejecting shared-stem clauses. -/
theorem numeric_stem_one (i : Fin 5) (hi : i.val < 4) :
    pdelta (numericStem i) true = (true, .p_BAD) := by
  rcases i with ⟨n, hn⟩
  change n < 4 at hi
  have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> rfl

/-- Both payload clauses accept; the written bit is not the saved input bit. -/
theorem numeric_payload (b : Bool) :
    pdelta (numericStem 4) b = ((!b : Bool), numericTail b) := by
  cases b <;> rfl

theorem numeric_last_zero (x : Bool) :
    pdelta (numericTail x) false = (false, pP (!x) true) := by
  cases x <;> rfl

theorem numeric_last_one (x : Bool) :
    pdelta (numericTail x) true = (true, .p_BAD) := by
  cases x <;> rfl

/-! Unfold the actual typed DIGITS0 clause. The premises below concern
its word filter and lookups; all are constructed at the call sites. -/

private theorem digits_continue (p : Prefix bitWords) (b o : Bool) (w : Word)
    (hc : (bitOptions.filter fun u => p.val ++ [b] <+: u).head? = some w)
    (hm : p.val ++ [b] ∈ prefixes bitWords)
    (hw : (outputSymbol true w).getD p.val.length b = o) :
    step (.digits0 p) b = (o, .digits0 ⟨p.val ++ [b], hm⟩) := by
  have hw' : ((outputSymbol true w)[p.val.length]?).getD b = o := hw
  simp [step, symbolStep, hc, hm, hw']

private theorem digits_finish (p : Prefix bitWords) (b o x : Bool) (w : Word)
    (hc : (bitOptions.filter fun u => p.val ++ [b] <+: u).head? = some w)
    (hm : p.val ++ [b] ∉ prefixes bitWords)
    (hw : (outputSymbol true w).getD p.val.length b = o)
    (hx : w.getD 4 false = x) :
    step (.digits0 p) b = (o, .digits1 (!x) emptyProbe) := by
  have hw' : ((outputSymbol true w)[p.val.length]?).getD b = o := hw
  have hx' : (w[4]?).getD false = x := hx
  simp [step, symbolStep, hc, hm, hw', hx']

private theorem digits_reject (p : Prefix bitWords) (b : Bool)
    (hc : (bitOptions.filter fun u => p.val ++ [b] <+: u).head? = none) :
    step (.digits0 p) b = (b, .bad) := by
  simp [step, symbolStep, hc]

/-! Shared stem: induction on words supplies the prefix tests; there is
no case analysis on the four stem positions in the typed proof. -/

private theorem stem_extension (x : Bool) (i : Fin 5) (hi : i.val < 4) :
    (stemPrefix i).val ++ [false] = (bitWord x).take (i.val + 1) := by
  change (bitWord false).take i.val ++ [false] =
    (bitWord x).take (i.val + 1)
  calc
    _ = (bitWord x).take i.val ++ [(bitWord x).getD i.val false] := by
      rw [take_common false x i.val (Nat.le_of_lt hi),
        word_before x i.val false hi]
    _ = _ := take_snoc_getD (bitWord x) i.val false (by
      change i.val < 6
      have := i.isLt
      omega)

private theorem stem_candidate (x : Bool) (i : Fin 5) (hi : i.val < 4) :
    (stemPrefix i).val ++ [false] <+: bitWord x := by
  rw [stem_extension x i hi]
  exact ⟨(bitWord x).drop (i.val + 1), List.take_append_drop _ _⟩

private theorem stem_reject (x : Bool) (i : Fin 5) (hi : i.val < 4) :
    ¬ ((stemPrefix i).val ++ [true] <+: bitWord x) := by
  intro hp
  change (bitWord false).take i.val ++ [true] <+: bitWord x at hp
  rw [take_common false x i.val (Nat.le_of_lt hi)] at hp
  have he : true = (bitWord x).getD i.val false :=
    bit_of_snoc_prefix (bitWord x) i.val true (by
      change i.val < 6
      have := i.isLt
      omega) hp
  rw [word_before x i.val false hi] at he
  cases he

theorem typed_stem_zero (i : Fin 5) (hi : i.val < 4) :
    step (.digits0 (stemPrefix i)) false =
      (false, .digits0 (stemPrefix (stemSucc i hi))) := by
  have hc :
      (bitOptions.filter fun u => (stemPrefix i).val ++ [false] <+: u).head? =
        some (bitWord false) := by
    have h0 := stem_candidate false i hi
    have h1 := stem_candidate true i hi
    simp [bitOptions, bools, h0, h1]
  have he : (stemPrefix i).val ++ [false] =
      (stemPrefix (stemSucc i hi)).val := stem_extension false i hi
  have hm : (stemPrefix i).val ++ [false] ∈ prefixes bitWords := by
    rw [he]
    exact (stemPrefix (stemSucc i hi)).property
  have hw : (outputSymbol true (bitWord false)).getD
      (stemPrefix i).val.length false = false := by
    rw [output_bit, stemPrefix_length]
    exact word_before true i.val false hi
  have hs := digits_continue (stemPrefix i) false false (bitWord false) hc hm hw
  have hp : (⟨(stemPrefix i).val ++ [false], hm⟩ : Prefix bitWords) =
      stemPrefix (stemSucc i hi) := Subtype.ext he
  rw [hp] at hs
  exact hs

theorem typed_stem_one (i : Fin 5) (hi : i.val < 4) :
    step (.digits0 (stemPrefix i)) true = (true, .bad) := by
  refine digits_reject (stemPrefix i) true ?_
  have h0 := stem_reject false i hi
  have h1 := stem_reject true i hi
  simp [bitOptions, bools, h0, h1]

/-! The branching position: the new input itself selects the word. -/

private theorem payload_prefix_iff (b x : Bool) :
    (stemPrefix (4 : Fin 5)).val ++ [b] <+: bitWord x ↔ b = x := by
  constructor
  · intro hp
    exact bit_of_snoc_prefix (bitWord x) 4 b (by
      change 4 < 6
      omega) hp
  · rintro rfl
    exact ⟨[false], rfl⟩

private theorem payload_head (b : Bool) :
    (bitOptions.filter fun u => (stemPrefix (4 : Fin 5)).val ++ [b] <+: u).head? =
      some (bitWord b) := by
  cases b <;> simp [bitOptions, bools, payload_prefix_iff]

/-- Both branches are valid, and the next prefix records b, not !b. -/
theorem typed_payload (b : Bool) :
    step (.digits0 (stemPrefix 4)) b =
      ((!b : Bool), .digits0 (prefixAt b 5)) := by
  refine digits_continue (stemPrefix 4) b (!b) (bitWord b)
    (payload_head b) (prefixAt b 5).property ?_
  rw [output_bit, stemPrefix_length]
  rfl

/-! After the payload, the only remaining symbol bit is the closing zero. -/

private theorem last_prefix_iff (x b y : Bool) :
    (prefixAt x (5 : Fin 6)).val ++ [b] <+: bitWord y ↔
      x = y ∧ b = false := by
  constructor
  · rintro ⟨tail, ht⟩
    change false :: false :: false :: false :: x :: b :: tail =
      false :: false :: false :: false :: y :: false :: [] at ht
    have h1 := (List.cons.inj ht).2
    have h2 := (List.cons.inj h1).2
    have h3 := (List.cons.inj h2).2
    have h4 := (List.cons.inj h3).2
    exact ⟨(List.cons.inj h4).1,
      (List.cons.inj (List.cons.inj h4).2).1⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨[], rfl⟩

private theorem last_head_zero (x : Bool) :
    (bitOptions.filter fun u => (prefixAt x (5 : Fin 6)).val ++ [false] <+: u).head? =
      some (bitWord x) := by
  cases x <;> simp [bitOptions, bools, last_prefix_iff]

private theorem last_head_one (x : Bool) :
    (bitOptions.filter fun u => (prefixAt x (5 : Fin 6)).val ++ [true] <+: u).head? =
      none := by
  simp [bitOptions, bools, last_prefix_iff]

theorem typed_last_zero (x : Bool) :
    step (.digits0 (prefixAt x 5)) false =
      (false, .digits1 (!x) emptyProbe) := by
  refine digits_finish (prefixAt x 5) false false x (bitWord x)
    (last_head_zero x) ?_ ?_ rfl
  · change bitWord x ∉ prefixes bitWords
    exact fullWord_not_prefix x
  · rw [output_bit, prefixAt_length]
    rfl

theorem typed_last_one (x : Bool) :
    step (.digits0 (prefixAt x 5)) true = (true, .bad) := by
  exact digits_reject (prefixAt x 5) true (last_head_one x)

/-! Commuting for every one of the seven actual DIGITS0 prefixes,
with an arbitrary input bit. No commuting hypothesis is assumed. -/

theorem digits0_commutes (j : Index) (b : Bool) :
    ((pdelta (numeric j) b).1,
      sourceState ((pdelta (numeric j) b).2)) =
    step (sourceState (numeric j)) b := by
  rw [sourceState_numeric j]
  cases j with
  | inl i =>
      change ((pdelta (numericStem i) b).1,
        sourceState ((pdelta (numericStem i) b).2)) =
          step (.digits0 (stemPrefix i)) b
      by_cases hi : i.val < 4
      · cases b with
        | false =>
            rw [numeric_stem_zero i hi, typed_stem_zero i hi]
            exact congrArg (fun s : State => (false, s))
              (sourceState_numericStem (stemSucc i hi))
        | true =>
            rw [numeric_stem_one i hi, typed_stem_one i hi]
            rfl
      · have he : i = (4 : Fin 5) := Fin.ext (by have := i.isLt; omega)
        subst i
        rw [numeric_payload, typed_payload]
        exact congrArg (fun s : State => ((!b : Bool), s))
          (sourceState_numericTail b)
  | inr x =>
      change ((pdelta (numericTail x) b).1,
        sourceState ((pdelta (numericTail x) b).2)) =
          step (.digits0 (prefixAt x 5)) b
      cases b with
      | false =>
          rw [numeric_last_zero, typed_last_zero]
          exact congrArg (fun s : State => (false, s)) (sourceState_finish x)
      | true =>
          rw [numeric_last_one, typed_last_one]
          rfl

theorem digits0_written (j : Index) (b : Bool) :
    (pdelta (numeric j) b).1 =
      (step (sourceState (numeric j)) b).1 :=
  congrArg Prod.fst (digits0_commutes j b)

theorem digits0_next (j : Index) (b : Bool) :
    sourceState ((pdelta (numeric j) b).2) =
      (step (sourceState (numeric j)) b).2 :=
  congrArg Prod.snd (digits0_commutes j b)

/-! Arbitrary semantic-prefix interface, with deterministic numeric indexing. -/

def numericOfPrefix (p : Prefix bitWords) : PState :=
  numeric (indexOfPrefix p)

theorem sourceState_numericOfPrefix (p : Prefix bitWords) :
    sourceState (numericOfPrefix p) = .digits0 p := by
  unfold numericOfPrefix
  rw [sourceState_numeric, prefixOfIndex_indexOfPrefix]

theorem digits0_commutes_prefix (p : Prefix bitWords) (b : Bool) :
    ((pdelta (numericOfPrefix p) b).1,
      sourceState ((pdelta (numericOfPrefix p) b).2)) =
    step (.digits0 p) b := by
  calc
    _ = step (sourceState (numericOfPrefix p)) b :=
      digits0_commutes (indexOfPrefix p) b
    _ = _ := by rw [sourceState_numericOfPrefix]

/-- Direct original-constructor interfaces for phase assembly. -/
theorem digits0_commutes_stem (i : Fin 5) (b : Bool) :
    ((pdelta (numericStem i) b).1,
      sourceState ((pdelta (numericStem i) b).2)) =
    step (sourceState (numericStem i)) b :=
  digits0_commutes (Sum.inl i) b

theorem digits0_commutes_tail (x b : Bool) :
    ((pdelta (numericTail x) b).1,
      sourceState ((pdelta (numericTail x) b).2)) =
    step (sourceState (numericTail x)) b :=
  digits0_commutes (Sum.inr x) b

/-- Literal payload endpoint: neither read bit is a rejection. -/
theorem payload_actual (b : Bool) :
    step (sourceState .p_P_b1_seen0_p0000) b =
      ((!b : Bool), .digits0 (prefixAt b 5)) := by
  exact typed_payload b

/-- Literal final-prefix endpoint: the borrow is !inputDigit. -/
theorem last_actual (x : Bool) :
    step (sourceState (numericTail x)) false =
      (false, .digits1 (!x) emptyProbe) := by
  rw [sourceState_numericTail]
  exact typed_last_zero x

#check digits0_commutes
#check digits0_written
#check digits0_next
#check digits0_commutes_prefix
#print axioms prefixOfIndex_surjective
#print axioms prefixOfIndex_indexOfPrefix
#print axioms typed_stem_zero
#print axioms typed_stem_one
#print axioms typed_payload
#print axioms typed_last_zero
#print axioms typed_last_one
#print axioms digits0_commutes
#print axioms digits0_commutes_prefix

end Tile.Section4.Round3.ProbeDigits0
