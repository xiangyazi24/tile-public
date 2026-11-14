/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralTransition

@[expose] public section


/-!
# Successor-state information needed at the odd return-to-LO seam

LO labels retain the successor state, not an injective predecessor encoding.
The trigger distinction is recovered from the causal prefix grammar.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.Q6StructuralReturnLoTransition
open Q6StructuralState Q6StructuralTransition

private theorem symbolStep_normal (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool) (output : Word → Word)
    (cont : Prefix words → State) (finish : Word → State) :
    symbolStep words options p b output cont finish=
      match (options.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => (b,.bad)
      | some w => if h : p.1 ++ [b] ∈ prefixes words then
          ((output w).getD p.1.length b,cont ⟨p.1 ++ [b],h⟩)
        else ((output w).getD p.1.length b,finish w) := rfl

/-- A symbol step fails, extends exactly the observed prefix, or finishes. -/
theorem symbolStep_next_cases (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool) (output : Word → Word)
    (cont : Prefix words → State) (finish : Word → State) :
    (symbolStep words options p b output cont finish).2=.bad ∨
    (∃ h : p.1 ++ [b] ∈ prefixes words,
      (symbolStep words options p b output cont finish).2=cont ⟨p.1 ++ [b],h⟩) ∨
    (∃ w,(symbolStep words options p b output cont finish).2=finish w) := by
  rw [symbolStep_normal]
  split
  · exact Or.inl rfl
  · rename_i w hw
    split_ifs with hp
    · exact Or.inr (Or.inl ⟨hp,rfl⟩)
    · exact Or.inr (Or.inr ⟨w,rfl⟩)

theorem separator_prefix_mem (n : Fin 6) :
    (separatorWord false).take n.val ∈ prefixes bodyWords := by
  apply Finset.mem_biUnion.mpr
  refine ⟨separatorWord false,by simp [bodyWords],?_⟩
  exact Finset.mem_image.mpr ⟨n.val,by simpa using n.isLt,rfl⟩

/-- The causal prefix immediately following the unique backwrite trigger. -/
def entryPrefix : Prefix bodyWords := ⟨[false,false,false],separator_prefix_mem ⟨3,by decide⟩⟩

private theorem emptyBody_ne_entryPrefix : emptyBody ≠ entryPrefix := by
  intro h
  have hv := congrArg Subtype.val h
  simp [emptyBody, entryPrefix] at hv

private theorem append_entry (p : List Bool) (b : Bool)
    (h : p ++ [b]=[false,false,false]) : p=[false,false] ∧ b=false := by
  cases p with
  | nil => simp at h
  | cons a p =>
      cases p with
      | nil => simp at h
      | cons c p =>
          cases p with
          | nil =>
              simp only [List.cons_append,List.nil_append,List.cons.injEq,and_true] at h
              simpa [h.1,h.2.1,h.2.2]
          | cons d p =>
              have hl := congrArg List.length h
              simp at hl

private theorem symbol_entry_cont {words : Finset Word} {options : List Word}
    {p : Prefix words} {b : Bool} {output : Word → Word}
    {cont : Prefix words → State} {finish : Word → State}
    (hn : (symbolStep words options p b output cont finish).2=.body entryPrefix)
    (hf : ∀ w,finish w≠.body entryPrefix) :
    ∃ h : p.1 ++ [b] ∈ prefixes words,cont ⟨p.1 ++ [b],h⟩=.body entryPrefix := by
  rcases symbolStep_next_cases words options p b output cont finish with he | ⟨hp,he⟩ | ⟨w,he⟩
  · rw [hn] at he; cases he
  · exact ⟨hp,he.symm.trans hn⟩
  · exact False.elim (hf w (he.symm.trans hn))

/-- Only the BODY-prefix continuation can enter the nonempty prefix 000.
The proof splits control constructors and inverts symbolStep; no state census. -/
theorem entry_predecessor (s : State) (b : Bool)
    (hnext : (step s b).2=.body entryPrefix) : isTrigger s b=true := by
  cases s <;> simp only [step] at hnext
  all_goals first
    | (solve | cases b <;> cases hnext)
    | (obtain ⟨hp,he⟩ := symbol_entry_cont hnext (by
         intro w
         first | (solve | simp [emptyBody_ne_entryPrefix]) | (split_ifs <;> simp [emptyBody_ne_entryPrefix]))
       first
       | (solve | simp [entryPrefix] at he)
       | (simp only [State.body.injEq] at he
          have hv := congrArg Subtype.val he
          obtain ⟨hprefix,hbit⟩ := append_entry _ _ hv
          simp [isTrigger,hprefix,hbit]))

/-- A trigger's actual source transition enters precisely BODY prefix 000. -/
theorem trigger_next_entry (s : State) (b : Bool) (ht : isTrigger s b=true) :
    (step s b).2=.body entryPrefix := by
  obtain ⟨p,rfl,hp,rfl⟩ := (trigger_iff s b).mp ht
  simp only [step]
  rw [symbolStep_normal]
  have hh : (bodyOptions.filter fun w => p.1 ++ [false] <+: w).head?=
      some (separatorWord false) := by rw [hp]; rfl
  rw [hh]
  have hm : p.1 ++ [false] ∈ prefixes bodyWords := by
    rw [hp]
    exact separator_prefix_mem ⟨3,by decide⟩
  dsimp only
  rw [dif_pos hm]
  apply congrArg State.body
  apply Subtype.ext
  simpa [entryPrefix] using congrArg (fun xs => xs ++ [false]) hp

/-- LO successor equality preserves the trigger patch. No predecessor
injectivity is assumed; both transitions are inverted through the prefix grammar. -/
theorem isTrigger_eq_of_next_eq (s s' : State) (b b' : Bool)
    (hn : (step s b).2=(step s' b').2) : isTrigger s b=isTrigger s' b' := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro ht
    apply entry_predecessor s' b'
    rw [← hn]
    exact trigger_next_entry s b ht
  · intro ht
    apply entry_predecessor s b
    rw [hn]
    exact trigger_next_entry s' b' ht

end Tile.Section4.Round3.Q6StructuralReturnLoTransition
#print axioms Tile.Section4.Round3.Q6StructuralReturnLoTransition.symbolStep_next_cases

#print axioms Tile.Section4.Round3.Q6StructuralReturnLoTransition.entry_predecessor
#print axioms Tile.Section4.Round3.Q6StructuralReturnLoTransition.isTrigger_eq_of_next_eq
