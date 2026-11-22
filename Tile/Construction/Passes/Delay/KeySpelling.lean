/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.SpellingFields

@[expose] public section


/-! Source reset-key names retain phase, bit and optional marker fields.
The proof reads decimal digits and marker membership; phases stay symbolic. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.KeySpelling
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.WestSpelling
open Tile.Construction.Passes.Delay.SpellingFields

private theorem optional_marker_mem (c marker : Char) (b : Bool) :
    c ∈ (if b then String.singleton marker else "").toList ↔ b = true ∧ c = marker := by
  cases b <;> simp [String.toList_singleton]

private theorem flags_inj (f z f' z' : Bool)
    (h : (if f then "F" else "") ++ (if z then "Z" else "") =
      (if f' then "F" else "") ++ (if z' then "Z" else "")) :
    f = f' ∧ z = z' := by
  have hm (c : Char) := congrArg (fun s : String => c ∈ s.toList) h
  have hF := hm 'F'
  have hZ := hm 'Z'
  have hfchar : "F" = String.singleton 'F' := by decide
  have hzchar : "Z" = String.singleton 'Z' := by decide
  simp only [hfchar, hzchar, String.toList_append, List.mem_append,
    optional_marker_mem] at hF hZ
  have hf : (f = true) = (f' = true) := by simpa using hF
  have hz : (z = true) = (z' = true) := by simpa using hZ
  exact ⟨Bool.eq_iff_iff.mpr (Iff.of_eq hf), Bool.eq_iff_iff.mpr (Iff.of_eq hz)⟩

private theorem bitSpell_length (b : Bool) : (bitSpell b).toList.length = 1 := by
  cases b <;> decide

private theorem bitSpell_inj {b c : Bool} (h : bitSpell b = bitSpell c) : b = c := by
  cases b <;> cases c <;> simp_all [bitSpell]

private theorem deposit_inj (n m : Nat) (b f z b' f' z' : Bool)
    (h : toString n ++ "b" ++ bitSpell b ++ (if f then "F" else "") ++ (if z then "Z" else "") =
      toString m ++ "b" ++ bitSpell b' ++ (if f' then "F" else "") ++ (if z' then "Z" else "")) :
    n = m ∧ b = b' ∧ f = f' ∧ z = z' := by
  have hnum : toString n ++ String.singleton 'b' ++
      (bitSpell b ++ ((if f then "F" else "") ++ (if z then "Z" else ""))) =
      toString m ++ String.singleton 'b' ++
      (bitSpell b' ++ ((if f' then "F" else "") ++ (if z' then "Z" else ""))) := by
    simpa only [show String.singleton 'b' = "b" from by decide, String.append_assoc] using h
  obtain ⟨hn,htail⟩ := nat_field_inj 'b' (by decide) n m _ _ hnum
  obtain ⟨hb,hflags⟩ := string_fixed_prefix_inj _ _ _ _
    (by rw [bitSpell_length,bitSpell_length]) htail
  obtain ⟨hf,hz⟩ := flags_inj f z f' z' hflags
  exact ⟨hn,bitSpell_inj hb,hf,hz⟩

/-- Reset-key spelling is injective by its constructor prefix, decimal phase,
one-character bit, and separate F/Z marker membership. -/
theorem keySpell_injective : Function.Injective keySpell := by
  intro a b h
  cases a with
  | idle n =>
      cases b with
      | idle m =>
          simp only [keySpell, String.append_right_inj] at h
          exact congrArg DKey.idle (Nat.repr_injective h)
      | deposit m bit first final =>
          have hp := congrArg (fun s : String => s.toList.take 4) h
          simp [keySpell,String.toList_append,List.take_append] at hp
      | dormant =>
          have hp := congrArg (fun s : String => s.toList.take 4) h
          simp [keySpell,String.toList_append,List.take_append] at hp
  | deposit n bit first final =>
      cases b with
      | idle m =>
          have hp := congrArg (fun s : String => s.toList.take 4) h
          simp [keySpell,String.toList_append,List.take_append] at hp
      | deposit m bit' first' final' =>
          simp only [keySpell,String.append_assoc,String.append_right_inj] at h
          obtain ⟨hn,hb,hf,hz⟩ := deposit_inj n m bit first final bit' first' final'
            (by simpa only [String.append_assoc] using h)
          subst m; subst bit'; subst first'; subst final'
          rfl
      | dormant =>
          have h' : toString n ++ ("b" ++ (bitSpell bit ++
              ((if first then "F" else "") ++ (if final then "Z" else "")))) =
              String.singleton 'o' ++ "rmant" := by
            apply (String.append_right_inj "DLYd").mp
            simpa only [keySpell,String.append_assoc,
              show "DLYd" ++ (String.singleton 'o' ++ "rmant") = "DLYdormant" from by
                  decide] using h
          exact False.elim (nat_start_ne n _ "rmant" 'o' (by decide) h')
  | dormant =>
      cases b with
      | idle m =>
          have hp := congrArg (fun s : String => s.toList.take 4) h
          simp [keySpell,String.toList_append,List.take_append] at hp
      | deposit m bit first final =>
          have h' : toString m ++ ("b" ++ (bitSpell bit ++
              ((if first then "F" else "") ++ (if final then "Z" else "")))) =
              String.singleton 'o' ++ "rmant" := by
            apply (String.append_right_inj "DLYd").mp
            simpa only [keySpell,String.append_assoc,
              show "DLYd" ++ (String.singleton 'o' ++ "rmant") = "DLYdormant" from by
                  decide] using h.symm
          exact False.elim (nat_start_ne m _ "rmant" 'o' (by decide) h')
      | dormant => rfl

#print axioms keySpell_injective
end Tile.Construction.Passes.Delay.KeySpelling
