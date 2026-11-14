/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralSpellingFields

@[expose] public section


/-! Inversion of the source's control-state names. Decimal phases remain
symbolic; the three Boolean markers are recovered from their separate fields.
No enumeration of control states or operational tile rows is used. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayStructuralControlSpelling
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralSpellingFields

private theorem bitName_inj {a b : Bool} (h : bitName a = bitName b) : a = b := by
  cases a <;> cases b <;> simp_all [bitName]

private theorem bitName_no_s (b : Bool) : 's' ∉ (bitName b).toList := by
  cases b <;> decide

private theorem output_fields_inj (m n : Nat) (f g a b c d : Bool)
    (h : toString m ++ (if f then "F" else "") ++ "p" ++ bitName a ++ "s" ++ bitName b =
      toString n ++ (if g then "F" else "") ++ "p" ++ bitName c ++ "s" ++ bitName d) :
    m = n ∧ f = g ∧ a = c ∧ b = d := by
  simp only [String.append_assoc] at h
  obtain ⟨hnum,htail⟩ := nat_prefix_inj m n _ _
    (by cases f <;> simp [String.toList_append, List.takeWhile])
    (by cases g <;> simp [String.toList_append, List.takeWhile]) h
  have first_char (x y z : Bool) :
      ((if x then "F" else "") ++ ("p" ++ (bitName y ++ ("s" ++ bitName z)))).toList.head? =
        some (if x then 'F' else 'p') := by
    cases x <;> simp only [Bool.false_eq_true, ↓reduceIte, String.empty_append,
      String.toList_append]
    · change (('p' :: _) : List Char).head? = some 'p'
      rfl
    · change (('F' :: _) : List Char).head? = some 'F'
      rfl
  have hhead := congrArg (fun x : String => x.toList.head?) htail
  rw [first_char, first_char] at hhead
  have hflag : f = g := by
    cases f <;> cases g <;> simp_all
  subst g
  simp only [String.append_right_inj] at htail
  have hfields : bitName a ++ String.singleton 's' ++ bitName b =
      bitName c ++ String.singleton 's' ++ bitName d := by
    simpa only [show String.singleton 's' = "s" from by decide,
      String.append_assoc] using htail
  obtain ⟨hfirst,hlast⟩ := string_separator_inj 's' _ _ _ _
    (bitName_no_s a) (bitName_no_s c) hfields
  exact ⟨hnum,rfl,bitName_inj hfirst,bitName_inj hlast⟩

/-- Actual typed state names are injective. Their decimal phase and each
Boolean field are recovered separately from source separators. -/
theorem stateName_injective : Function.Injective stateName := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ h
  apply Subtype.ext
  cases a with
  | idle p =>
      cases b with
      | idle q =>
          simp only [stateName, String.append_right_inj] at h
          have hp := Nat.repr_injective h
          exact congrArg StateView.idle (Fin.ext hp)
      | output q first held seen =>
          have hp := congrArg (fun s : String => s.toList.take 5) h
          simp [stateName, String.toList_append, List.take_append] at hp
  | output p first held seen =>
      cases b with
      | idle q =>
          have hp := congrArg (fun s : String => s.toList.take 5) h
          simp [stateName, String.toList_append, List.take_append] at hp
      | output q first' held' seen' =>
          simp only [stateName, String.append_assoc, String.append_right_inj] at h
          obtain ⟨hp,hf,hh,hs⟩ := output_fields_inj p.val q.val
            first first' held seen held' seen' (by simpa only [String.append_assoc] using h)
          have hpq : p = q := Fin.ext hp
          subst q; subst first'; subst held'; subst seen'
          rfl

/-- Parity-prefixed state fields retain the same state identity. -/
theorem sourceStateName_injective (p : Parity) : Function.Injective (sourceStateName p) := by
  intro s t h
  apply stateName_injective
  simpa only [sourceStateName, String.append_assoc, String.append_right_inj] using h

private theorem bitName_no_comma (b : Bool) : ',' ∉ (bitName b).toList := by
  cases b <;> decide

/-- Control names contain no tuple separator. This is a symbolic character
exclusion, not a finite check over the valid control-state subtype. -/
theorem stateName_no_comma (s : DState) : ',' ∉ (stateName s).toList := by
  rcases s with ⟨s,hs⟩
  cases s with
  | idle p =>
      have hn : ',' ∉ Nat.toDigits 10 p.val := by
        simpa using nat_separator_absent p.val ',' (by decide)
      simp [stateName, String.toList_append, hn]
  | output p f held seen =>
      have hn : ',' ∉ Nat.toDigits 10 p.val := by
        simpa using nat_separator_absent p.val ',' (by decide)
      cases f <;> simp [stateName, String.toList_append, hn, bitName_no_comma]

theorem sourceStateName_no_comma (p : Parity) (s : DState) :
    ',' ∉ (sourceStateName p s).toList := by
  cases p <;> simp [sourceStateName, String.toList_append, stateName_no_comma]

open Tile.Section4.U4.DelayStructuralWestSpelling
open Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralNorthSpelling (transitionTuple)

private theorem paritySpell_inj {p q : Parity} (h : paritySpell p = paritySpell q) : p = q := by
  cases p <;> cases q <;> simp_all [paritySpell]

private theorem paritySpell_no_comma (p : Parity) : ',' ∉ (paritySpell p).toList := by
  cases p <;> decide

private theorem comma_inj (a b c d : String)
    (ha : ',' ∉ a.toList) (hc : ',' ∉ c.toList)
    (h : a ++ ("," ++ b) = c ++ ("," ++ d)) : a = c ∧ b = d := by
  apply string_separator_inj ',' a b c d ha hc
  simpa only [show String.singleton ',' = "," from by decide, String.append_assoc] using h

/-- The five source transition fields are recovered one at a time by commas.
This theorem covers arbitrary typed transitions without enumerating states. -/
theorem transitionTuple_injective : Function.Injective transitionTuple := by
  rintro ⟨p,s,r,w,n⟩ ⟨p',s',r',w',n'⟩ h
  simp only [transitionTuple, String.append_assoc] at h
  obtain ⟨hp,h1⟩ := comma_inj _ _ _ _ (paritySpell_no_comma p) (paritySpell_no_comma p') h
  have hp' := paritySpell_inj hp
  subst p'
  obtain ⟨hs,h2⟩ := comma_inj _ _ _ _ (sourceStateName_no_comma p s) (sourceStateName_no_comma p s') h1
  have hs' := sourceStateName_injective p hs
  subst s'
  obtain ⟨hr,h3⟩ := comma_inj _ _ _ _ (bitName_no_comma r) (bitName_no_comma r') h2
  have hr' := bitName_inj hr
  subst r'
  obtain ⟨hw,hn⟩ := comma_inj _ _ _ _ (bitName_no_comma w) (bitName_no_comma w') h3
  have hw' := bitName_inj hw
  have hn' := sourceStateName_injective p hn
  subst w'; subst n'
  rfl

#print axioms stateName_injective
#print axioms transitionTuple_injective
end Tile.Section4.U4.DelayStructuralControlSpelling
