/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.KeySpelling

@[expose] public section


/-! West-label inversion by constructor tags, fixed-width parity/mode and
key separators. The fields remain symbolic throughout. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.WestSpelling
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.West
open Tile.Construction.Passes.Delay.SpellingFields Tile.Construction.Passes.Delay.KeySpelling

private theorem parity_inj (p q : Parity) (h : paritySpell p = paritySpell q) : p = q := by
  cases p <;> cases q <;> simp_all [paritySpell]

private theorem parity_split (p q : Parity) (a b : String)
    (h : paritySpell p ++ a = paritySpell q ++ b) : p = q ∧ a = b := by
  obtain ⟨hp,hab⟩ := string_fixed_prefix_inj _ _ _ _
    (by cases p <;> cases q <;> rfl) h
  exact ⟨parity_inj p q hp,hab⟩

theorem portSpell_inj (p q : Parity) (a b : WestPort)
    (h : portSpell p a = portSpell q b) : p = q ∧ a = b := by
  have htag := congrArg (fun s : String => s.toList.take 14) h
  cases a <;> cases b <;> dsimp only [portSpell] at htag <;>
        simp [String.toList_append] at htag
  all_goals dsimp only [portSpell] at h <;>
        simp only [String.append_assoc, String.append_right_inj] at h
  case entrance.entrance =>
    exact ⟨parity_inj p q ((String.append_left_inj "]").mp h),rfl⟩
  case edge.edge i j =>
    obtain ⟨hp,hi⟩ := parity_split p q _ _ h
    simp only [String.append_right_inj,String.append_left_inj] at hi
    exact ⟨hp,congrArg WestPort.edge (Fin.ext (Nat.repr_injective hi))⟩
  case arrive.arrive =>
    exact ⟨parity_inj p q ((String.append_left_inj "]").mp h),rfl⟩

theorem portSpell_no_hash (p : Parity) (a : WestPort) : '#' ∉ (portSpell p a).toList := by
  have hp : '#' ∉ (paritySpell p).toList := by cases p <;> decide
  have hn (n : Nat) : '#' ∉ Nat.toDigits 10 n := by
    simpa using nat_separator_absent n '#' (by decide)
  cases a <;> dsimp only [portSpell] <;>
        simp [String.toList_append, hp, hn]

/-- A west spelling identifies all four semantic fields, including its key. -/
theorem spell_injective : Function.Injective spell := by
  rintro ⟨μ,p,k,a⟩ ⟨ν,q,l,b⟩ h
  obtain ⟨hpre,hm⟩ := string_fixed_suffix_inj _ _ _ _
    (by change (modeSpell μ).toList.length = (modeSpell ν).toList.length
        cases μ <;> cases ν <;> decide) h
  have hm' : μ = ν := by cases μ <;> cases ν <;> simp_all [modeSpell]
  have hkey : portSpell p a ++ String.singleton '#' ++ keySpell k =
      portSpell q b ++ String.singleton '#' ++ keySpell l := by
    have ht := (String.append_left_inj "~").mp hpre
    simpa only [show String.singleton '#' = "#" from by decide] using ht
  obtain ⟨hport,hk⟩ := string_separator_inj '#' _ _ _ _
    (portSpell_no_hash p a) (portSpell_no_hash q b) hkey
  obtain ⟨hp,ha⟩ := portSpell_inj p q a b hport
  have hk' := keySpell_injective hk
  subst ν; subst q; subst l; subst b
  rfl

/-- A west query has no preimage in another typed label constructor. -/
theorem west_preimage (g : Tile.Construction.Passes.Delay.Core.Label) (w : WestLabel)
    (h : Tile.Construction.Passes.Delay.Spelling.spell g = spell w) : g = .west w := by
  rcases w with ⟨μ,p,k,a⟩
  have hp := congrArg (fun x : String => x.toList.take 14) h
  cases g with
  | west v => exact congrArg Tile.Construction.Passes.Delay.Core.Label.west (spell_injective h)
  | north ν b =>
      cases b <;> cases a <;>
        dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell,
            Tile.Construction.Passes.Delay.NorthSpelling.spell,
            Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
            Tile.Construction.Passes.Delay.NorthSpelling.northBase] at hp <;>
        simp [String.toList_append] at hp
  | guide ν q t b =>
      cases b <;> cases a <;>
        dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell,
            Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell] at hp <;>
        simp [String.toList_append] at hp
  | excursion ν q l b =>
      cases a <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell]
                      at hp <;>
        simp [String.toList_append] at hp
  | resetStart ν q t =>
      cases a <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell,
                      Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell] at hp <;>
        simp [String.toList_append] at hp
  | route ν q l b =>
      cases b <;> cases a <;>
        dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell,
            Tile.Construction.Passes.Delay.Spelling.routeSpell,
            Tile.Construction.Passes.Delay.Spelling.routePortSpell] at hp <;>
        simp [String.toList_append] at hp
  | gate ν =>
      cases a <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell,
                      Tile.Construction.Passes.Delay.Spelling.gateSpell] at hp <;>
        simp [String.toList_append] at hp

#print axioms west_preimage
#print axioms spell_injective
end Tile.Construction.Passes.Delay.WestSpelling
