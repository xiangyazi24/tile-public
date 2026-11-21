/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.CBPDescriptor
public import Tile.Construction.Select.StoreSpellingGrammar

@[expose] public section


/-!
# SELECT descriptor cases for the existing spelling arguments

The conclusions here are exactly the structural alternatives formerly
extracted from the four ASCII array checks. Arbitrary descriptor payloads
need not be ASCII: their fixed head already gives the separation used by
the replacement proofs. Store descriptors additionally determine the class,
arity, key mode, parity, read bit, write bit, and tail together.

These theorems concern constructors only. The actual generated-array lookup
adapters are supplied after the descriptor roots are emitted.
-/

set_option autoImplicit false
namespace Tile.Construction.Select.StoreSpelling

open Tile.Checker.CBPDescriptor

/-- Each non-store constructor selects one of the original fourteen heads. -/
theorem descriptor_head_mem (head : Head) : head.text.toList ∈ qHeads := by
  cases head <;> decide

/-- A structured role projected into the existing store-shape vocabulary. -/
def descriptorStoreShape {odd : Bool} (role : StoreRole odd) : Shape :=
  (role.classIndex, role.fields.1.toList,
    if role.fields.2.1 then ['1'] else ['0'],
    if role.fields.2.2.1 then ['1'] else ['0'], role.fields.2.2.2.toList)

/-- Membership is about the twenty fixed grammar alternatives, not the
2110 dictionary entries or their generated positions. -/
theorem descriptor_store_mem {odd : Bool} (role : StoreRole odd) :
    descriptorStoreShape role ∈ storeShapes odd := by
  cases role <;> decide

/-- The same role renders the exact original store fields. -/
theorem descriptor_store_text {odd : Bool} (role : StoreRole odd) :
    role.text.toList =
      shapeChars (descriptorStoreShape role).2.1 (descriptorStoreShape role).2.2.1
        (descriptorStoreShape role).2.2.2.1 (descriptorStoreShape role).2.2.2.2 := by
  cases role <;> decide

/-- The exact old template-case conclusion follows directly from the
constructor shape, without asserting a Boolean ASCII validator. -/
theorem descriptor_template_cases (odd : Bool) (c ar : Nat) (km : Bool) (t : String)
    (h : TemplateShape odd c (ar, km, t)) :
    (∃ qc ∈ qHeads, ∃ R, t = "c43-r1-BF0" ++ String.ofList qc ++ R) ∨
    (∃ sh ∈ storeShapes odd, sh.1 = c ∧ ar = 2 ∧ km = false ∧
      t.toList = shapeChars sh.2.1 sh.2.2.1 sh.2.2.2.1 sh.2.2.2.2) := by
  rcases h with ⟨ar', km', head, body, he⟩ | ⟨role, hi, he⟩
  · refine Or.inl ⟨head.text.toList, descriptor_head_mem head, body, ?_⟩
    have ht := congrArg (fun value : Nat × Bool × String => value.2.2) he
    simpa using ht
  · refine Or.inr ⟨descriptorStoreShape role, descriptor_store_mem role, hi.symm,
      congrArg (fun value : Nat × Bool × String => value.1) he,
      congrArg (fun value : Nat × Bool × String => value.2.1) he, ?_⟩
    have ht := congrArg (fun value : Nat × Bool × String => value.2.2) he
    change t = role.text at ht
    rw [ht]
    exact descriptor_store_text role

/-- The exact old private-case conclusion is independent of payload bytes. -/
theorem descriptor_private_cases (descriptor : Private) :
    (∃ qc ∈ qHeads, ∃ R, descriptor.render = "c43-r1-BF0" ++ String.ofList qc ++ R) ∨
    (∃ R, descriptor.render = "c43-r1-FUP0" ++ R) ∨
    (∃ R, descriptor.render = "c43-r1-n" ++ R) := by
  cases descriptor with
  | nonStore head body =>
      exact Or.inl ⟨head.text.toList, descriptor_head_mem head, body, by simp [Private.render]⟩
  | fup body =>
      refine Or.inr (Or.inl ⟨":" ++ body, ?_⟩)
      change ("c43-r1-FUP0" ++ ":") ++ body = "c43-r1-FUP0" ++ (":" ++ body)
      exact String.append_assoc
  | lft odd =>
      right; right
      cases odd
      · exact ⟨"orth[north17[base,lo[e,e:kLFT1.H,3]]]", rfl⟩
      · exact ⟨"orth[north17[base,lo[o,o:kLFT1.H,3]]]", rfl⟩

end Tile.Construction.Select.StoreSpelling
