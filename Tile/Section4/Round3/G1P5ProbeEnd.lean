/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.G1P5ProbeState

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.G1P5ProbeEnd

open Tile.Section4.Round3.Q6StructuralState
  (Word Prefix prefixes endWord endWords)
open Tile.Section4.Round3.Q6StructuralProbeState
  (State step symbolStep)
open Tile.Section4.Round3.Q6serGen (PState pdelta pDone)
open Tile.Section4.Round3.ProbeState
  (sourceState sourceState_pDone)

/-! Local structural list facts. These do not inspect driver states. -/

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

private theorem getD_default_irrelevant (w : Word) (n : Nat)
    (d e : Bool) (hn : n < w.length) :
    w.getD n d = w.getD n e := by
  induction w generalizing n with
  | nil => simp at hn
  | cons a w ih =>
      cases n with
      | zero => rfl
      | succ n =>
          change w.getD n d = w.getD n e
          exact ih n (by simpa using hn)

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

theorem prefix_length_lt {words : Finset Word} {u : Word}
    (hu : u ∈ prefixes words) : u.length < 6 := by
  unfold prefixes at hu
  obtain ⟨w, _, hm⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hm
  rw [← he, List.length_take]
  exact lt_of_le_of_lt (Nat.min_le_left _ _) (Finset.mem_range.mp hn)

/-! Generic singleton-option copy semantics for the actual symbolStep.
The hypotheses below are prefix and output-word facts, not commuting
hypotheses. END produces all of them structurally below. -/

private theorem singleton_copy_continue
    (words : Finset Word) (w : Word) (p : Prefix words) (b : Bool)
    (continueState : Prefix words → State) (finishState : Word → State)
    (hp : p.val ++ [b] <+: w)
    (hm : p.val ++ [b] ∈ prefixes words)
    (hw : w.getD p.val.length b = b) :
    symbolStep words [w] p b id continueState finishState =
      (b, continueState ⟨p.val ++ [b], hm⟩) := by
  have hw' : (w[p.val.length]?).getD b = b := hw
  simp [symbolStep, hp, hm, hw']

private theorem singleton_copy_finish
    (words : Finset Word) (w : Word) (p : Prefix words) (b : Bool)
    (continueState : Prefix words → State) (finishState : Word → State)
    (hp : p.val ++ [b] <+: w)
    (hm : p.val ++ [b] ∉ prefixes words)
    (hw : w.getD p.val.length b = b) :
    symbolStep words [w] p b id continueState finishState =
      (b, finishState w) := by
  have hw' : (w[p.val.length]?).getD b = b := hw
  simp [symbolStep, hp, hm, hw']

private theorem singleton_copy_reject
    (words : Finset Word) (w : Word) (p : Prefix words) (b : Bool)
    (continueState : Prefix words → State) (finishState : Word → State)
    (hp : ¬ (p.val ++ [b] <+: w)) :
    symbolStep words [w] p b id continueState finishState =
      (b, .bad) := by
  simp [symbolStep, hp]

/-! The existing END grammar, indexed by proper-prefix length. -/

/-- Membership is constructed from endWord and the defining take witness. -/
def prefixAt (i : Fin 6) : Prefix endWords :=
  ⟨endWord.take i.val, by
    unfold prefixes
    apply Finset.mem_biUnion.mpr
    refine ⟨endWord, by simp [endWords], ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩⟩

theorem prefixAt_length (i : Fin 6) :
    (prefixAt i).val.length = i.val := by
  change (endWord.take i.val).length = i.val
  rw [List.length_take]
  change min i.val 6 = i.val
  exact Nat.min_eq_left (Nat.le_of_lt i.isLt)

/-- Coverage comes from singleton-word membership, not a prefix census. -/
theorem prefixAt_surjective (p : Prefix endWords) :
    ∃ i : Fin 6, prefixAt i = p := by
  rcases p with ⟨u, hu⟩
  unfold prefixes at hu
  obtain ⟨w, hw, hm⟩ := Finset.mem_biUnion.mp hu
  have hw' : w = endWord := by
    simpa [endWords] using hw
  subst w
  obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hm
  refine ⟨⟨n, Finset.mem_range.mp hn⟩, ?_⟩
  apply Subtype.ext
  exact he

/-- A deterministic inverse index, obtained from the prefix's length. -/
def prefixIndex (p : Prefix endWords) : Fin 6 :=
  ⟨p.val.length, prefix_length_lt p.property⟩

theorem prefixIndex_prefixAt (i : Fin 6) :
    prefixIndex (prefixAt i) = i := by
  apply Fin.ext
  exact prefixAt_length i

theorem prefixAt_prefixIndex (p : Prefix endWords) :
    prefixAt (prefixIndex p) = p := by
  obtain ⟨i, rfl⟩ := prefixAt_surjective p
  rw [prefixIndex_prefixAt]

/-- The next bit is read from the actual endWord = 001000. -/
def inputBit (i : Fin 6) : Bool :=
  endWord.getD i.val false

/-! The original END constructor family, with symbolic borrow.
Only these six phase positions are exposed at the numeric boundary. -/

def numericEnd (borrow : Bool) (i : Fin 6) : PState :=
  match i.val with
  | 0 => if borrow then .p_E_b1_seen1_p else .p_E_b0_seen1_p
  | 1 => if borrow then .p_E_b1_seen1_p0 else .p_E_b0_seen1_p0
  | 2 => if borrow then .p_E_b1_seen1_p00 else .p_E_b0_seen1_p00
  | 3 => if borrow then .p_E_b1_seen1_p001 else .p_E_b0_seen1_p001
  | 4 => if borrow then .p_E_b1_seen1_p0010 else .p_E_b0_seen1_p0010
  | _ => if borrow then .p_E_b1_seen1_p00100 else .p_E_b0_seen1_p00100

/-- Accepted successor in the original constructor family. -/
def numericNext (borrow : Bool) (i : Fin 6) : PState :=
  if h : i.val + 1 < 6 then numericEnd borrow ⟨i.val + 1, h⟩
  else pDone borrow

/-- Accepted successor in the existing typed state type. -/
def typedNext (borrow : Bool) (i : Fin 6) : State :=
  if h : i.val + 1 < 6 then .ending borrow (prefixAt ⟨i.val + 1, h⟩)
  else .done borrow

/-- The imported sourceState is used unchanged; its private definitions
are reduced by conversion, never referenced by private names. -/
theorem sourceState_numericEnd (borrow : Bool) (i : Fin 6) :
    sourceState (numericEnd borrow i) = .ending borrow (prefixAt i) := by
  fin_cases i <;> cases borrow <;> rfl

theorem sourceState_numericNext (borrow : Bool) (i : Fin 6) :
    sourceState (numericNext borrow i) = typedNext borrow i := by
  by_cases h : i.val + 1 < 6
  · simpa only [numericNext, typedNext, dif_pos h] using
      sourceState_numericEnd borrow (⟨i.val + 1, h⟩ : Fin 6)
  · simp only [numericNext, typedNext, dif_neg h]
    exact sourceState_pDone borrow

/-- Exactly the accepted END clauses of the original pdelta.
The finite split is on symbol position; borrow only selects its spelling. -/
theorem numeric_good (borrow : Bool) (i : Fin 6) :
    pdelta (numericEnd borrow i) (inputBit i) =
      (inputBit i, numericNext borrow i) := by
  fin_cases i <;> cases borrow <;> rfl

/-- Exactly the rejecting END clauses of the original pdelta. -/
theorem numeric_reject (borrow : Bool) (i : Fin 6) :
    pdelta (numericEnd borrow i) (!(inputBit i)) =
      (!(inputBit i), .p_BAD) := by
  fin_cases i <;> cases borrow <;> rfl

/-! All typed-side premises are now produced from endWord and its
proper-prefix grammar, without splitting the six positions or borrow. -/

private theorem extension_eq_take (i : Fin 6) :
    (prefixAt i).val ++ [inputBit i] = endWord.take (i.val + 1) := by
  exact take_snoc_getD endWord i.val false (by
    change i.val < 6
    exact i.isLt)

private theorem valid_candidate (i : Fin 6) :
    (prefixAt i).val ++ [inputBit i] <+: endWord := by
  rw [extension_eq_take]
  exact ⟨endWord.drop (i.val + 1), List.take_append_drop _ _⟩

private theorem valid_written (i : Fin 6) :
    endWord.getD (prefixAt i).val.length (inputBit i) = inputBit i := by
  rw [prefixAt_length]
  exact getD_default_irrelevant endWord i.val (inputBit i) false (by
    change i.val < 6
    exact i.isLt)

private theorem extension_mem (i : Fin 6) (h : i.val + 1 < 6) :
    (prefixAt i).val ++ [inputBit i] ∈ prefixes endWords := by
  rw [extension_eq_take]
  exact (prefixAt ⟨i.val + 1, h⟩).property

private theorem extension_not_mem (i : Fin 6)
    (h : ¬ i.val + 1 < 6) :
    (prefixAt i).val ++ [inputBit i] ∉ prefixes endWords := by
  intro hm
  have hlen := prefix_length_lt hm
  have hlen' : i.val + 1 < 6 := by
    simpa only [List.length_append, List.length_cons,
      List.length_nil, prefixAt_length] using hlen
  exact h hlen'

private theorem reject_candidate (i : Fin 6) :
    ¬ ((prefixAt i).val ++ [!(inputBit i)] <+: endWord) := by
  intro hp
  have he : (!(inputBit i) : Bool) = inputBit i :=
    bit_of_snoc_prefix endWord i.val (!(inputBit i))
      (by
        change i.val < 6
        exact i.isLt) hp
  cases hb : inputBit i <;> simp [hb] at he

/-- Accepted END input advances the proper prefix or finishes in done.
The singleton semantics keeps borrow as an arbitrary parameter. -/
theorem typed_good (borrow : Bool) (i : Fin 6) :
    step (.ending borrow (prefixAt i)) (inputBit i) =
      (inputBit i, typedNext borrow i) := by
  change symbolStep endWords [endWord] (prefixAt i) (inputBit i) id
      (State.ending borrow) (fun _ => State.done borrow) =
    (inputBit i, typedNext borrow i)
  by_cases h : i.val + 1 < 6
  · have hs := singleton_copy_continue endWords endWord
      (prefixAt i) (inputBit i)
      (State.ending borrow) (fun _ => State.done borrow)
      (valid_candidate i) (extension_mem i h) (valid_written i)
    have hp :
        (⟨(prefixAt i).val ++ [inputBit i], extension_mem i h⟩ :
          Prefix endWords) = prefixAt ⟨i.val + 1, h⟩ := by
      apply Subtype.ext
      exact extension_eq_take i
    rw [hp] at hs
    simpa only [typedNext, dif_pos h] using hs
  · have hs := singleton_copy_finish endWords endWord
      (prefixAt i) (inputBit i)
      (State.ending borrow) (fun _ => State.done borrow)
      (valid_candidate i) (extension_not_mem i h) (valid_written i)
    simpa only [typedNext, dif_neg h] using hs

/-- A wrong END bit has no candidate, including at the last position. -/
theorem typed_reject (borrow : Bool) (i : Fin 6) :
    step (.ending borrow (prefixAt i)) (!(inputBit i)) =
      (!(inputBit i), .bad) := by
  change symbolStep endWords [endWord] (prefixAt i) (!(inputBit i)) id
      (State.ending borrow) (fun _ => State.done borrow) =
    (!(inputBit i), .bad)
  exact singleton_copy_reject endWords endWord
    (prefixAt i) (!(inputBit i))
    (State.ending borrow) (fun _ => State.done borrow)
    (reject_candidate i)

/-! The END D producer. There is no commuting hypothesis. -/

theorem end_commutes (borrow : Bool) (i : Fin 6) (b : Bool) :
    ((pdelta (numericEnd borrow i) b).1,
      sourceState ((pdelta (numericEnd borrow i) b).2)) =
    step (sourceState (numericEnd borrow i)) b := by
  rw [sourceState_numericEnd borrow i]
  by_cases hb : b = inputBit i
  · rw [hb, numeric_good, typed_good]
    exact congrArg (fun s : State => (inputBit i, s))
      (sourceState_numericNext borrow i)
  · have hb' : b = !(inputBit i) := by
      cases b <;> cases hi : inputBit i <;> simp_all
    rw [hb', numeric_reject, typed_reject]
    rfl

/-- Written-bit projection of the original numeric transition. -/
theorem end_written (borrow : Bool) (i : Fin 6) (b : Bool) :
    (pdelta (numericEnd borrow i) b).1 =
      (step (sourceState (numericEnd borrow i)) b).1 :=
  congrArg Prod.fst (end_commutes borrow i b)

/-- Next-state projection of the original numeric transition. -/
theorem end_next (borrow : Bool) (i : Fin 6) (b : Bool) :
    sourceState ((pdelta (numericEnd borrow i) b).2) =
      (step (sourceState (numericEnd borrow i)) b).2 :=
  congrArg Prod.snd (end_commutes borrow i b)

/-! Arbitrary legal END-prefix interface, using the deterministic index. -/

def numericOfPrefix (borrow : Bool) (p : Prefix endWords) : PState :=
  numericEnd borrow (prefixIndex p)

theorem sourceState_numericOfPrefix (borrow : Bool) (p : Prefix endWords) :
    sourceState (numericOfPrefix borrow p) = .ending borrow p := by
  unfold numericOfPrefix
  rw [sourceState_numericEnd, prefixAt_prefixIndex]

theorem end_commutes_prefix (borrow : Bool) (p : Prefix endWords) (b : Bool) :
    ((pdelta (numericOfPrefix borrow p) b).1,
      sourceState ((pdelta (numericOfPrefix borrow p) b).2)) =
    step (.ending borrow p) b := by
  simpa only [numericOfPrefix, sourceState_numericEnd,
    prefixAt_prefixIndex] using end_commutes borrow (prefixIndex p) b

/-! Final-position interfaces. numericEnd borrow 5 denotes precisely
p_E_b0_seen1_p00100 or p_E_b1_seen1_p00100. These use the phase results
above; they do not prove a transition whose starting state is DONE. -/

theorem end_last_numeric (borrow : Bool) :
    pdelta (numericEnd borrow (5 : Fin 6)) false =
      (false, pDone borrow) := by
  exact numeric_good borrow (5 : Fin 6)

theorem end_last_numeric_reject (borrow : Bool) :
    pdelta (numericEnd borrow (5 : Fin 6)) true =
      (true, .p_BAD) := by
  exact numeric_reject borrow (5 : Fin 6)

theorem end_last_typed (borrow : Bool) :
    step (sourceState (numericEnd borrow (5 : Fin 6))) false =
      (false, .done borrow) := by
  rw [sourceState_numericEnd]
  exact typed_good borrow (5 : Fin 6)

theorem end_last_reject (borrow : Bool) :
    step (sourceState (numericEnd borrow (5 : Fin 6))) true =
      (true, .bad) := by
  rw [sourceState_numericEnd]
  exact typed_reject borrow (5 : Fin 6)

#check end_commutes
#check end_commutes_prefix
#print axioms sourceState_numericEnd
#print axioms numeric_good
#print axioms numeric_reject
#print axioms typed_good
#print axioms typed_reject
#print axioms end_commutes
#print axioms end_commutes_prefix
#print axioms end_last_typed
#print axioms end_last_reject

end Tile.Section4.Round3.G1P5ProbeEnd
