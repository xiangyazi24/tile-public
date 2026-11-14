/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralSpelling
public import Std.Data.String.ToNat

@[expose] public section


/-! Structural inversion of source serialization fields. Separators determine
field boundaries because decimal digits exclude punctuation. These lemmas
retain arbitrary natural-number fields and do not inspect a stock table. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayStructuralSpellingFields

/-- The first separator uniquely splits a pair of separator-free prefixes. -/
theorem list_separator_inj {A : Type*} [DecidableEq A] (sep : A)
    (a b c d : List A) (ha : sep ∉ a) (hc : sep ∉ c)
    (h : a ++ sep :: b = c ++ sep :: d) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
      cases c with
      | nil => exact ⟨rfl, List.cons.inj h |>.2⟩
      | cons x xs =>
          have he : sep = x := (List.cons.inj h).1
          exact False.elim (hc (by simp [he]))
  | cons x xs ih =>
      cases c with
      | nil =>
          have he : x = sep := (List.cons.inj h).1
          exact False.elim (ha (by simp [he]))
      | cons y ys =>
          obtain ⟨hxy,htail⟩ := List.cons.inj h
          obtain ⟨hprefix,hsuffix⟩ := ih ys
            (fun hm => ha (List.mem_cons_of_mem x hm))
            (fun hm => hc (List.mem_cons_of_mem y hm)) htail
          exact ⟨by rw [hxy,hprefix], hsuffix⟩

/-- Equality of serialized fields reflects equality of both fields when
the delimiter does not occur in the first field. -/
theorem string_separator_inj (sep : Char) (a b c d : String)
    (ha : sep ∉ a.toList) (hc : sep ∉ c.toList)
    (h : a ++ String.singleton sep ++ b = c ++ String.singleton sep ++ d) :
    a = c ∧ b = d := by
  have ht := congrArg String.toList h
  simp only [String.toList_append, String.toList_singleton,
    List.append_assoc, List.cons_append, List.nil_append] at ht
  obtain ⟨hfirst,hrest⟩ := list_separator_inj sep a.toList b.toList c.toList d.toList ha hc ht
  exact ⟨String.toList_injective hfirst, String.toList_injective hrest⟩

/-- A nondigit delimiter cannot occur in a rendered natural number. -/
theorem nat_separator_absent (n : Nat) (sep : Char) (hsep : sep.isDigit = false) :
    sep ∉ (toString n).toList := by
  intro hm
  have hd : sep.isDigit := Nat.isDigit_of_mem_toDigits (b := 10)
    (by omega) (by omega) (by simpa using hm)
  simp [hsep] at hd

/-- Decimal rendering followed by a nondigit delimiter preserves both the
numeric field and its suffix, with no bound or finite check on the number. -/
theorem nat_field_inj (sep : Char) (hsep : sep.isDigit = false)
    (m n : Nat) (s t : String)
    (h : toString m ++ String.singleton sep ++ s =
      toString n ++ String.singleton sep ++ t) : m = n ∧ s = t := by
  obtain ⟨hnum,htail⟩ := string_separator_inj sep _ _ _ _
    (nat_separator_absent m sep hsep) (nat_separator_absent n sep hsep) h
  exact ⟨Nat.repr_injective hnum, htail⟩

/-- Decimal prefixes end precisely at the first nondigit, independently of
which punctuation or optional tag follows the number. -/
theorem nat_prefix_inj (m n : Nat) (s t : String)
    (hs : s.toList.takeWhile Char.isDigit = [])
    (ht : t.toList.takeWhile Char.isDigit = [])
    (h : toString m ++ s = toString n ++ t) : m = n ∧ s = t := by
  have hd (k : Nat) : ∀ c ∈ (toString k).toList, c.isDigit := by
    intro c hc
    exact Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega) (by simpa using hc)
  have hp := congrArg (fun a : String => a.toList.takeWhile Char.isDigit) h
  simp only [String.toList_append, List.takeWhile_append_of_pos (hd m),
    List.takeWhile_append_of_pos (hd n), hs, ht, List.append_nil] at hp
  have hnum := Nat.repr_injective (String.toList_injective hp)
  subst n
  exact ⟨rfl, (String.append_right_inj _).mp h⟩

/-- Fixed-width prefix fields can be recovered without any delimiter. -/
theorem string_fixed_prefix_inj (a b c d : String)
    (hlen : a.toList.length = c.toList.length) (h : a ++ b = c ++ d) :
    a = c ∧ b = d := by
  have ht := congrArg String.toList h
  simp only [String.toList_append] at ht
  obtain ⟨hl,hr⟩ := List.append_inj ht hlen
  exact ⟨String.toList_injective hl, String.toList_injective hr⟩

/-- Fixed-width suffix fields, including mode suffixes, are equally recoverable. -/
theorem string_fixed_suffix_inj (a b c d : String)
    (hlen : b.toList.length = d.toList.length) (h : a ++ b = c ++ d) :
    a = c ∧ b = d := by
  have ht := congrArg String.toList h
  simp only [String.toList_append] at ht
  obtain ⟨hl,hr⟩ := List.append_inj' ht hlen
  exact ⟨String.toList_injective hl, String.toList_injective hr⟩

/-- A decimal prefix cannot begin with a nondigit constructor tag. -/
theorem nat_start_ne (n : Nat) (s t : String) (c : Char)
    (hc : c.isDigit = false) :
    toString n ++ s ≠ String.singleton c ++ t := by
  intro h
  have hp := congrArg (fun x : String => x.toList.takeWhile Char.isDigit) h
  have hd : ∀ d ∈ (toString n).toList, d.isDigit := by
    intro d hh
    exact Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega) (by simpa using hh)
  simp only [String.toList_append, String.toList_singleton,
    List.takeWhile_append_of_pos hd, List.singleton_append, List.takeWhile_cons,
    hc, Bool.false_eq_true, ↓reduceIte] at hp
  have he : (toString n).toList = [] := (List.append_eq_nil_iff.mp hp).1
  have hn : (toString n).toList ≠ [] := by simp
  exact hn he

#print axioms string_separator_inj
#print axioms nat_field_inj
#print axioms nat_prefix_inj
end Tile.Section4.U4.DelayStructuralSpellingFields
