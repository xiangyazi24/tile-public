/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.G1P5ProbeState

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.ProbeStart

open Tile.Section4.Round3.Q6StructuralState
  (Word Prefix prefixes separatorWord)
open Tile.Section4.Round3.Q6StructuralProbeState
  (State startWords step symbolStep)
open Tile.Section4.Round3.Q6serGen (PState pdelta)
open Tile.Section4.Round3.ProbeState (sourceState)

/-! Structural list facts. None of these inspects a numeric driver state. -/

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

/-! The existing singleton START grammar, indexed by proper-prefix length. -/

def prefixAt (i : Fin 6) : Prefix startWords :=
  ⟨(separatorWord false).take i.val, by
    unfold prefixes
    apply Finset.mem_biUnion.mpr
    refine ⟨separatorWord false, by simp [startWords], ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩⟩

theorem prefixAt_length (i : Fin 6) :
    (prefixAt i).val.length = i.val := by
  change ((separatorWord false).take i.val).length = i.val
  rw [List.length_take]
  change min i.val 6 = i.val
  exact Nat.min_eq_left (Nat.le_of_lt i.isLt)

/-- Every legal START prefix is obtained from its defining singleton word. -/
theorem prefixAt_surjective (p : Prefix startWords) :
    ∃ i : Fin 6, prefixAt i = p := by
  rcases p with ⟨u, hu⟩
  unfold prefixes at hu
  obtain ⟨w, hw, hm⟩ := Finset.mem_biUnion.mp hu
  have hw' : w = separatorWord false := by
    simpa [startWords] using hw
  subst w
  obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hm
  refine ⟨⟨n, Finset.mem_range.mp hn⟩, ?_⟩
  apply Subtype.ext
  exact he

/-- A deterministic index; no choice or state search is used. -/
def prefixIndex (p : Prefix startWords) : Fin 6 :=
  ⟨p.val.length, prefix_length_lt p.property⟩

theorem prefixIndex_prefixAt (i : Fin 6) :
    prefixIndex (prefixAt i) = i := by
  apply Fin.ext
  exact prefixAt_length i

theorem prefixAt_prefixIndex (p : Prefix startWords) :
    prefixAt (prefixIndex p) = p := by
  obtain ⟨i, rfl⟩ := prefixAt_surjective p
  rw [prefixIndex_prefixAt]

/-- The actual next symbol bit, not an independent driver definition. -/
def inputBit (i : Fin 6) : Bool :=
  (separatorWord false).getD i.val false

/-- Only the original six START constructors. The last branch is i = 5
because the domain is Fin 6. -/
def numericStart (i : Fin 6) : PState :=
  match i.val with
  | 0 => .p_S_b1_seen0_p
  | 1 => .p_S_b1_seen0_p0
  | 2 => .p_S_b1_seen0_p00
  | 3 => .p_S_b1_seen0_p000
  | 4 => .p_S_b1_seen0_p0001
  | _ => .p_S_b1_seen0_p00010

/-- The accepted successor in the original numeric constructor family. -/
def numericNext (i : Fin 6) : PState :=
  if h : i.val + 1 < 6 then numericStart ⟨i.val + 1, h⟩
  else .p_P_b1_seen0_p

/-- The accepted successor in the existing typed state type. -/
def typedNext (i : Fin 6) : State :=
  if h : i.val + 1 < 6 then .start (prefixAt ⟨i.val + 1, h⟩)
  else .digits0 Q6StructuralTransition.emptyBit

/-- This uses the supplied sourceState verbatim, not a new START-only map. -/
theorem sourceState_numericStart (i : Fin 6) :
    sourceState (numericStart i) = .start (prefixAt i) := by
  fin_cases i <;> rfl

theorem sourceState_numericNext (i : Fin 6) :
    sourceState (numericNext i) = typedNext i := by
  by_cases h : i.val + 1 < 6
  · simpa only [numericNext, typedNext, dif_pos h] using
      sourceState_numericStart (⟨i.val + 1, h⟩ : Fin 6)
  · simp only [numericNext, typedNext, dif_neg h]
    rfl

/-! The numeric boundary: exactly six accepted and six rejecting START
clauses of the original pdelta. There is no case split on PState. -/

theorem numeric_good (i : Fin 6) :
    pdelta (numericStart i) (inputBit i) =
      (inputBit i, numericNext i) := by
  fin_cases i <;> rfl

theorem numeric_reject (i : Fin 6) :
    pdelta (numericStart i) (!(inputBit i)) =
      (!(inputBit i), .p_BAD) := by
  fin_cases i <;> rfl

/-! The typed boundary is proved from singleton-word semantics, without
case analysis on the six positions or on any typed/numeric state family. -/

private theorem extension_eq_take (i : Fin 6) :
    (prefixAt i).val ++ [inputBit i] =
      (separatorWord false).take (i.val + 1) := by
  exact take_snoc_getD (separatorWord false) i.val false (by
    change i.val < 6
    exact i.isLt)

private theorem valid_candidate (i : Fin 6) :
    (prefixAt i).val ++ [inputBit i] <+: separatorWord false := by
  rw [extension_eq_take]
  exact ⟨(separatorWord false).drop (i.val + 1),
    List.take_append_drop _ _⟩

private theorem valid_written (i : Fin 6) :
    (separatorWord false).getD (prefixAt i).val.length (inputBit i) =
      inputBit i := by
  rw [prefixAt_length]
  exact getD_default_irrelevant (separatorWord false) i.val
    (inputBit i) false (by
      change i.val < 6
      exact i.isLt)

private theorem extension_mem (i : Fin 6) (h : i.val + 1 < 6) :
    (prefixAt i).val ++ [inputBit i] ∈ prefixes startWords := by
  rw [extension_eq_take]
  exact (prefixAt ⟨i.val + 1, h⟩).property

private theorem extension_not_mem (i : Fin 6)
    (h : ¬ i.val + 1 < 6) :
    (prefixAt i).val ++ [inputBit i] ∉ prefixes startWords := by
  intro hm
  have hlen := prefix_length_lt hm
  have hlen' : i.val + 1 < 6 := by
    simpa only [List.length_append, List.length_cons,
      List.length_nil, prefixAt_length] using hlen
  exact h hlen'

private theorem reject_candidate (i : Fin 6) :
    ¬ ((prefixAt i).val ++ [!(inputBit i)] <+: separatorWord false) := by
  intro hp
  have he : (!(inputBit i) : Bool) = inputBit i :=
    bit_of_snoc_prefix (separatorWord false) i.val (!(inputBit i))
      (by
        change i.val < 6
        exact i.isLt) hp
  cases hb : inputBit i <;> simp [hb] at he

/-- Unfold the actual singleton START branch, retaining its dependent
proper-prefix witness. The premises are word facts, not a transition bridge. -/
private theorem start_continue (p : Prefix startWords) (b : Bool)
    (hp : p.val ++ [b] <+: separatorWord false)
    (hm : p.val ++ [b] ∈ prefixes startWords)
    (hw : (separatorWord false).getD p.val.length b = b) :
    step (.start p) b = (b, .start ⟨p.val ++ [b], hm⟩) := by
  have hw' : ((separatorWord false)[p.val.length]?).getD b = b := hw
  simp [step, symbolStep, hp, hm, hw']

private theorem start_finish (p : Prefix startWords) (b : Bool)
    (hp : p.val ++ [b] <+: separatorWord false)
    (hm : p.val ++ [b] ∉ prefixes startWords)
    (hw : (separatorWord false).getD p.val.length b = b) :
    step (.start p) b =
      (b, .digits0 Q6StructuralTransition.emptyBit) := by
  have hw' : ((separatorWord false)[p.val.length]?).getD b = b := hw
  simp [step, symbolStep, hp, hm, hw']

private theorem start_reject (p : Prefix startWords) (b : Bool)
    (hp : ¬ (p.val ++ [b] <+: separatorWord false)) :
    step (.start p) b = (b, .bad) := by
  simp [step, symbolStep, hp]

/-- Accepted START input: advance a proper prefix, or enter digits0 after
consuming the complete separator. All word premises are produced above. -/
theorem typed_good (i : Fin 6) :
    step (.start (prefixAt i)) (inputBit i) =
      (inputBit i, typedNext i) := by
  by_cases h : i.val + 1 < 6
  · have hs := start_continue (prefixAt i) (inputBit i)
      (valid_candidate i) (extension_mem i h) (valid_written i)
    have hp :
        (⟨(prefixAt i).val ++ [inputBit i], extension_mem i h⟩ :
          Prefix startWords) = prefixAt ⟨i.val + 1, h⟩ := by
      apply Subtype.ext
      exact extension_eq_take i
    rw [hp] at hs
    simpa only [typedNext, dif_pos h] using hs
  · have hs := start_finish (prefixAt i) (inputBit i)
      (valid_candidate i) (extension_not_mem i h) (valid_written i)
    simpa only [typedNext, dif_neg h] using hs

/-- Wrong START input has no candidate, including at the last position. -/
theorem typed_reject (i : Fin 6) :
    step (.start (prefixAt i)) (!(inputBit i)) =
      (!(inputBit i), .bad) := by
  exact start_reject (prefixAt i) (!(inputBit i)) (reject_candidate i)

/-! The requested D producer. Its only arguments are a START prefix index
and the input bit; it assumes no commuting equation. -/

theorem start_commutes (i : Fin 6) (b : Bool) :
    ((pdelta (numericStart i) b).1,
      sourceState ((pdelta (numericStart i) b).2)) =
    step (sourceState (numericStart i)) b := by
  rw [sourceState_numericStart i]
  by_cases hb : b = inputBit i
  · rw [hb, numeric_good, typed_good]
    exact congrArg (fun s : State => (inputBit i, s))
      (sourceState_numericNext i)
  · have hb' : b = !(inputBit i) := by
      cases b <;> cases hi : inputBit i <;> simp_all
    rw [hb', numeric_reject, typed_reject]
    rfl

/-- Output-bit projection of the same, original numeric transition. -/
theorem start_written (i : Fin 6) (b : Bool) :
    (pdelta (numericStart i) b).1 =
      (step (sourceState (numericStart i)) b).1 :=
  congrArg Prod.fst (start_commutes i b)

/-- Next-state projection of the same, original numeric transition. -/
theorem start_next (i : Fin 6) (b : Bool) :
    sourceState ((pdelta (numericStart i) b).2) =
      (step (sourceState (numericStart i)) b).2 :=
  congrArg Prod.snd (start_commutes i b)

/-! An interface for arbitrary legal START prefixes, without choosing or
searching over numeric states. -/

def numericOfPrefix (p : Prefix startWords) : PState :=
  numericStart (prefixIndex p)

theorem sourceState_numericOfPrefix (p : Prefix startWords) :
    sourceState (numericOfPrefix p) = .start p := by
  unfold numericOfPrefix
  rw [sourceState_numericStart, prefixAt_prefixIndex]

theorem start_commutes_prefix (p : Prefix startWords) (b : Bool) :
    ((pdelta (numericOfPrefix p) b).1,
      sourceState ((pdelta (numericOfPrefix p) b).2)) =
    step (.start p) b := by
  simpa only [numericOfPrefix, sourceState_numericStart,
    prefixAt_prefixIndex] using start_commutes (prefixIndex p) b

/-! Literal endpoint interfaces: the final valid zero does not create a
length-six START state. It enters the first-digit phase. -/

theorem separator_last_numeric :
    pdelta .p_S_b1_seen0_p00010 false =
      (false, .p_P_b1_seen0_p) := rfl

theorem separator_last_typed :
    step (sourceState .p_S_b1_seen0_p00010) false =
      (false, .digits0 Q6StructuralTransition.emptyBit) := by
  exact (start_commutes (5 : Fin 6) false).symm

theorem separator_last_reject :
    step (sourceState .p_S_b1_seen0_p00010) true =
      (true, .bad) := by
  exact (start_commutes (5 : Fin 6) true).symm

#check start_commutes
#check start_commutes_prefix
#print axioms numeric_good
#print axioms numeric_reject
#print axioms typed_good
#print axioms typed_reject
#print axioms start_commutes
#print axioms start_commutes_prefix
#print axioms separator_last_typed
#print axioms separator_last_reject

end Tile.Section4.Round3.ProbeStart
