/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.SpellingFields
public import Tile.Construction.Passes.Delay.ControlSpelling

@[expose] public section


/-! Guide spelling inversion on its constructor domain. Mode and parity are
fixed-width fields; commas separate the symbolic state name and edge index.
No state, phase or numeric stock rows are enumerated. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.GuideSpelling
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.SpellingFields
open Tile.Construction.Passes.Delay.ControlSpelling
open Tile.Construction.Passes.Delay.WestSpelling
open Tile.Construction.Passes.Delay.NorthSpelling

private def stem (p : Parity) (s : DState) : GuidePort → String
  | .entrance => "c43-r1-guide-in[" ++ ((paritySpell p ++ ("," ++ stateName s)) ++ "]~")
  | .edge i => "c43-r1-edge[guide," ++
      ((paritySpell p ++ ("," ++ (stateName s ++ ("," ++ toString i.val)))) ++ "]~")
  | .fork => "c43-r1-guide-fork[" ++ ((paritySpell p ++ ("," ++ stateName s)) ++ "]~")

private theorem spell_stem (μ : Mode) (p : Parity) (s : DState) (a : GuidePort) :
    guidePortSpell μ p s a = stem p s a ++ modeSpell μ := by
  cases a <;> dsimp only [guidePortSpell,stem] <;> simp only [String.append_assoc]

private theorem parity_fields (p q : Parity) (a b : String)
    (h : paritySpell p ++ ("," ++ a) = paritySpell q ++ ("," ++ b)) :
    p = q ∧ a = b := by
  obtain ⟨hp,hab⟩ := string_fixed_prefix_inj _ _ _ _
    (by cases p <;> cases q <;> rfl) h
  have hp' : p = q := by cases p <;> cases q <;> simp_all [paritySpell]
  exact ⟨hp',(String.append_right_inj ",").mp hab⟩

private theorem stem_injective (p q : Parity) (s t : DState) (a b : GuidePort)
    (h : stem p s a = stem q t b) : p = q ∧ s = t ∧ a = b := by
  cases a <;> cases b
  all_goals try
    have hp := congrArg (fun x : String => x.toList.take 14) h
    dsimp only [stem] at hp
    simp [String.toList_append,List.take_append] at hp
  all_goals dsimp only [stem] at h
  all_goals simp only [String.append_right_inj,String.append_left_inj] at h
  · obtain ⟨hp,hs⟩ := parity_fields p q _ _ h
    exact ⟨hp,stateName_injective hs,rfl⟩
  · rename_i i j
    obtain ⟨hp,hrest⟩ := parity_fields p q _ _ h
    have hh : stateName s ++ String.singleton ',' ++ toString i.val =
        stateName t ++ String.singleton ',' ++ toString j.val := by
      simpa only [show String.singleton ',' = "," from by decide,String.append_assoc] using hrest
    obtain ⟨hs,hi⟩ := string_separator_inj ',' _ _ _ _
      (stateName_no_comma s) (stateName_no_comma t) hh
    exact ⟨hp,stateName_injective hs,congrArg GuidePort.edge (Fin.ext (Nat.repr_injective hi))⟩
  · obtain ⟨hp,hs⟩ := parity_fields p q _ _ h
    exact ⟨hp,stateName_injective hs,rfl⟩

/-- Guide labels have unique typed mode, parity, successor state and port. -/
theorem guidePortSpell_injective (μ ν : Mode) (p q : Parity) (s t : DState)
    (a b : GuidePort) (h : guidePortSpell μ p s a = guidePortSpell ν q t b) :
    μ = ν ∧ p = q ∧ s = t ∧ a = b := by
  rw [spell_stem,spell_stem] at h
  obtain ⟨hs,hm⟩ := string_fixed_suffix_inj _ _ _ _
    (by cases μ <;> cases ν <;> rfl) h
  have hm' : μ = ν := by cases μ <;> cases ν <;> simp_all [modeSpell]
  exact ⟨hm',stem_injective p q s t a b hs⟩

/-- Only the guide constructor can spell a queried guide label. Shared launch,
reset and gate identities remain outside this query-specific assertion. -/
theorem guide_preimage (g : Label) (μ : Mode) (p : Parity) (s : DState) (a : GuidePort)
    (h : Tile.Construction.Passes.Delay.Spelling.spell g = guidePortSpell μ p s a) :
    g = .guide μ p s a := by
  have hp := congrArg (fun x : String => x.toList.take 14) h
  cases g with
  | north ν b =>
      cases b <;> cases a <;>
        dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
            Tile.Construction.Passes.Delay.NorthSpelling.spell,
            Tile.Construction.Passes.Delay.NorthSpelling.portSpell, northBase, guidePortSpell]
            at hp <;>
        simp [String.toList_append] at hp
  | guide ν q t b =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := guidePortSpell_injective ν μ q p t s b a h
      rfl
  | excursion ν q k b =>
      cases a <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, guidePortSpell]
                      at hp <;>
        simp [String.toList_append] at hp
  | resetStart ν q k =>
      cases a <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, resetStartSpell,
                      guidePortSpell] at hp <;>
        simp [String.toList_append] at hp
  | west b =>
      rcases b with ⟨ν,q,k,b⟩
      cases b <;> cases a <;>
        dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
            Tile.Construction.Passes.Delay.WestSpelling.spell,
            Tile.Construction.Passes.Delay.WestSpelling.portSpell, guidePortSpell] at hp <;>
        simp [String.toList_append] at hp
  | route ν q k b =>
      cases b <;> cases a <;>
        dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
            Tile.Construction.Passes.Delay.Spelling.routeSpell,
            Tile.Construction.Passes.Delay.Spelling.routePortSpell, guidePortSpell] at hp <;>
        simp [String.toList_append] at hp
  | gate ν =>
      cases a <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
                      Tile.Construction.Passes.Delay.Spelling.gateSpell, guidePortSpell] at hp <;>
        simp [String.toList_append] at hp

#print axioms guide_preimage

#print axioms guidePortSpell_injective
end Tile.Construction.Passes.Delay.GuideSpelling
