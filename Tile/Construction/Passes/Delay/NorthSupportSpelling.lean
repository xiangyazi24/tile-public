/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.ControlSpelling

@[expose] public section


/-! Constructor discriminants for source north-port spellings. The parser
reads only the fixed source header and stops before symbolic fields; it does
not inspect state ordinals or physical stock rows. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.StructuralNorthSpellingTags
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.NorthSpelling

/-- Source constructor names, excluding all state and transition payloads. -/
def portTag : NorthPort → String
  | .lo .. => "lo" | .ln .. => "ln" | .bi .. => "bi" | .cp .. => "cp"
  | .branch .. => "branch" | .q .. => "q" | .d .. => "d" | .sa .. => "sa"
  | .store .. => "store" | .northPath .. => "np"
  | .evenJog .. => "even-jog" | .evenDrop .. => "even-drop"
  | .oddRepair .. => "odd-repair" | .returnPath .. => "return"
  | .bridge .. => "bridge"

/-- The north17 header is21 characters; a base header contributes five more.
Only the constructor token preceding its opening bracket is read. -/
def spellingTag (s : String) : List Char :=
  let rest := s.toList.drop 21
  if rest.take 4 = "base".toList then
    (rest.drop 5).takeWhile (fun c => c != '[')
  else "bridge".toList

/-- Every symbolic payload is skipped by the fixed constructor-header parser. -/
theorem spellingTag_portSpell (a : NorthPort) :
    spellingTag (portSpell a) = (portTag a).toList := by
  cases a <;> dsimp only [spellingTag,portSpell,northBase,portTag] <;>
    simp [String.toList_append]

/-- Equal north spellings must belong to the same source constructor class. -/
theorem portSpell_tag (a b : NorthPort) (h : portSpell a = portSpell b) :
    portTag a = portTag b := by
  have ht := congrArg spellingTag h
  rw [spellingTag_portSpell,spellingTag_portSpell] at ht
  exact String.toList_injective ht

#print axioms spellingTag_portSpell
#print axioms portSpell_tag
end Tile.Construction.Passes.Delay.StructuralNorthSpellingTags

/-! Symbolic comma-field inversion for north state and transition payloads.
The numeric phase and edge fields are never enumerated. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.StructuralNorthSpellingFields
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.NorthSpelling
open Tile.Construction.Passes.Delay.WestSpelling (paritySpell bitSpell)
open Tile.Construction.Passes.Delay.SpellingFields
open Tile.Construction.Passes.Delay.ControlSpelling

private theorem comma_fields (a b c d : String)
    (ha : ',' ∉ a.toList) (hc : ',' ∉ c.toList)
    (h : a ++ ("," ++ b) = c ++ ("," ++ d)) : a = c ∧ b = d := by
  apply string_separator_inj ',' a b c d ha hc
  simpa only [show String.singleton ',' = "," from by decide,String.append_assoc] using h

private theorem parity_no_comma (p : Parity) : ',' ∉ (paritySpell p).toList := by
  cases p <;> decide

private theorem parity_inj {p q : Parity} (h : paritySpell p = paritySpell q) : p = q := by
  cases p <;> cases q <;> simp_all [paritySpell]

private theorem bit_no_comma (b : Bool) : ',' ∉ (bitSpell b).toList := by
  cases b <;> decide

theorem bit_inj {a b : Bool} (h : bitSpell a = bitSpell b) : a = b := by
  cases a <;> cases b <;> simp_all [bitSpell]

/-- State payloads recover parity and the complete source state. -/
theorem state_only_inj (p q : Parity) (s t : DState)
    (h : paritySpell p ++ ("," ++ sourceStateName p s) =
      paritySpell q ++ ("," ++ sourceStateName q t)) : p = q ∧ s = t := by
  obtain ⟨hp,hs⟩ := comma_fields _ _ _ _ (parity_no_comma p) (parity_no_comma q) h
  have hp' := parity_inj hp
  subst q
  exact ⟨rfl,sourceStateName_injective p hs⟩

/-- A state payload followed by an arbitrary extra field has a unique split. -/
theorem state_fields_inj (p q : Parity) (s t : DState) (a b : String)
    (h : paritySpell p ++ ("," ++ (sourceStateName p s ++ ("," ++ a))) =
      paritySpell q ++ ("," ++ (sourceStateName q t ++ ("," ++ b)))) :
    p = q ∧ s = t ∧ a = b := by
  obtain ⟨hp,hs⟩ := comma_fields _ _ _ _ (parity_no_comma p) (parity_no_comma q) h
  have hp' := parity_inj hp
  subst q
  obtain ⟨hs,hab⟩ := comma_fields _ _ _ _
    (sourceStateName_no_comma p s) (sourceStateName_no_comma p t) hs
  exact ⟨rfl,sourceStateName_injective p hs,hab⟩

/-- All five transition fields and a following field split uniquely. This
extends the existing transitionTuple inversion without changing its domain. -/
theorem transition_fields_inj (tr tr' : Transition) (a b : String)
    (h : transitionTuple tr ++ ("," ++ a) = transitionTuple tr' ++ ("," ++ b)) :
    tr = tr' ∧ a = b := by
  rcases tr with ⟨p,s,r,w,n⟩
  rcases tr' with ⟨p',s',r',w',n'⟩
  simp only [transitionTuple,String.append_assoc] at h
  obtain ⟨hp,h1⟩ := comma_fields _ _ _ _ (parity_no_comma p) (parity_no_comma p') h
  have hp' := parity_inj hp
  subst p'
  obtain ⟨hs,h2⟩ := comma_fields _ _ _ _
    (sourceStateName_no_comma p s) (sourceStateName_no_comma p s') h1
  have hs' := sourceStateName_injective p hs
  subst s'
  obtain ⟨hr,h3⟩ := comma_fields _ _ _ _ (bit_no_comma r) (bit_no_comma r') h2
  have hr' := bit_inj hr
  subst r'
  obtain ⟨hw,h4⟩ := comma_fields _ _ _ _ (bit_no_comma w) (bit_no_comma w') h3
  have hw' := bit_inj hw
  subst w'
  obtain ⟨hn,hab⟩ := comma_fields _ _ _ _
    (sourceStateName_no_comma p n) (sourceStateName_no_comma p n') h4
  have hn' := sourceStateName_injective p hn
  subst n'
  exact ⟨rfl,hab⟩

#print axioms state_fields_inj
#print axioms transition_fields_inj
end Tile.Construction.Passes.Delay.StructuralNorthSpellingFields

/-! North-port spelling inversion by source constructor tags and symbolic
payload fields. This is a constructor-domain theorem, not global Label
spelling injectivity or a claim about cross-family origins. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.StructuralNorthSpellingInj
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.NorthSpelling
open Tile.Construction.Passes.Delay.StructuralNorthSpellingTags
open Tile.Construction.Passes.Delay.StructuralNorthSpellingFields
open Tile.Construction.Passes.Delay.SpellingFields

theorem portSpell_injective : Function.Injective portSpell := by
  intro a b h
  have ht := portSpell_tag a b h
  cases a <;> cases b <;> simp [portTag] at ht
  all_goals dsimp only [portSpell,northBase] at h
  all_goals simp only [String.append_left_inj,String.append_right_inj] at h
  all_goals simp only [String.append_assoc,String.append_right_inj] at h
  case lo.lo p s n q t m =>
    obtain ⟨rfl,rfl,hn⟩ := state_fields_inj p q s t _ _ h
    exact congrArg (NorthPort.lo p s) (Nat.repr_injective hn)
  case ln.ln p s n q t m =>
    obtain ⟨rfl,rfl,hn⟩ := state_fields_inj p q s t _ _ h
    exact congrArg (NorthPort.ln p s) (Fin.ext (Nat.repr_injective hn))
  case bi.bi p s q t =>
    obtain ⟨rfl,rfl⟩ := state_only_inj p q s t h
    rfl
  case cp.cp p s q t =>
    obtain ⟨rfl,rfl⟩ := state_only_inj p q s t h
    rfl
  case branch.branch p s r q t u =>
    obtain ⟨rfl,rfl,hr⟩ := state_fields_inj p q s t _ _ h
    exact congrArg (NorthPort.branch p s) (bit_inj hr)
  case q.q p s r q t u =>
    obtain ⟨rfl,rfl,hr⟩ := state_fields_inj p q s t _ _ h
    exact congrArg (NorthPort.q p s) (bit_inj hr)
  case d.d p s r q t u =>
    obtain ⟨rfl,rfl,hr⟩ := state_fields_inj p q s t _ _ h
    exact congrArg (NorthPort.d p s) (bit_inj hr)
  case sa.sa p s r q t u =>
    obtain ⟨rfl,rfl,hr⟩ := state_fields_inj p q s t _ _ h
    exact congrArg (NorthPort.sa p s) (bit_inj hr)
  case store.store tr e tr' e' =>
    obtain ⟨rfl,he⟩ := transition_fields_inj tr tr' _ _ h
    have he' : e = e' := by cases e <;> cases e' <;> simp_all [storeEdgeSpell]
    exact congrArg (NorthPort.store tr) he'
  case northPath.northPath tr n tr' m =>
    obtain ⟨rfl,hn⟩ := transition_fields_inj tr tr' _ _ h
    exact congrArg (NorthPort.northPath tr) (Nat.repr_injective hn)
  case evenJog.evenJog tr n tr' m =>
    obtain ⟨rfl,hn⟩ := transition_fields_inj tr tr' _ _ h
    exact congrArg (NorthPort.evenJog tr) (Fin.ext (Nat.repr_injective hn))
  case evenDrop.evenDrop tr n tr' m =>
    obtain ⟨rfl,hn⟩ := transition_fields_inj tr tr' _ _ h
    exact congrArg (NorthPort.evenDrop tr) (Fin.ext (Nat.repr_injective hn))
  case oddRepair.oddRepair tr n tr' m =>
    obtain ⟨rfl,hn⟩ := transition_fields_inj tr tr' _ _ h
    exact congrArg (NorthPort.oddRepair tr) (Nat.repr_injective hn)
  case returnPath.returnPath tr n tr' m =>
    obtain ⟨rfl,hn⟩ := transition_fields_inj tr tr' _ _ h
    exact congrArg (NorthPort.returnPath tr) (Nat.repr_injective hn)
  case bridge.bridge tr n out tr' m out' =>
    obtain ⟨rfl,hn⟩ := transition_fields_inj tr tr' _ _ h
    have hh : toString n.val ++ String.singleton ',' ++ (if out then "out" else "in") =
        toString m.val ++ String.singleton ',' ++ (if out' then "out" else "in") := by
      simpa only [show String.singleton ',' = "," from by decide,String.append_assoc] using hn
    obtain ⟨hi,hout⟩ := nat_field_inj ',' (by decide) n.val m.val _ _ hh
    have hi' : n = m := Fin.ext hi
    have ho : out = out' := by cases out <;> cases out' <;> simp_all
    subst m; subst out'
    rfl

/-- The mode suffix is disjoint from the constructor payload and has fixed width. -/
theorem spell_inj (μ ν : Mode) (a b : NorthPort) (h : spell μ a = spell ν b) :
    μ = ν ∧ a = b := by
  obtain ⟨hp,hm⟩ := string_fixed_suffix_inj _ _ _ _
    (by cases μ <;> cases ν <;> rfl) h
  have hm' : μ = ν := by
    cases μ <;> cases ν <;> simp_all [Tile.Construction.Passes.Delay.WestSpelling.modeSpell]
  have hp' : portSpell a = portSpell b := (String.append_left_inj "~").mp hp
  exact ⟨hm',portSpell_injective hp'⟩

#print axioms portSpell_injective
#print axioms spell_inj
end Tile.Construction.Passes.Delay.StructuralNorthSpellingInj

/-! Query-specific north spelling inversion. Constructor prefixes exclude
other operational labels; the terminal mode character separates the external
TRV gate launch from DELAY north wires. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.StructuralNorthSpellingInj
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.NorthSpelling

private theorem north_prefix (μ : Mode) (a : NorthPort) :
    (spell μ a).toList.take 13 = "c43-r1-north[".toList := by
  cases a <;> dsimp only [spell,portSpell,northBase] <;>
    simp [String.toList_append]

/-- A north query has only its corresponding typed north preimage. This is
not a global inverse for the full label alphabet. -/
theorem north_preimage (g : Label) (μ : Mode) (a : NorthPort)
    (h : Tile.Construction.Passes.Delay.Spelling.spell g = spell μ a) : g = .north μ a := by
  have hp := congrArg (fun x : String => x.toList.take 13) h
  rw [north_prefix] at hp
  cases g with
  | north ν b =>
      obtain ⟨rfl,rfl⟩ := spell_inj ν μ b a h
      rfl
  | guide ν p s b =>
      cases b <;>
        dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell, northBase,
            guidePortSpell] at hp <;>
        simp [String.toList_append] at hp
  | excursion ν p k b =>
      dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell, northBase]
          at hp <;>
        simp [String.toList_append] at hp
  | resetStart ν p k =>
      dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell, northBase,
          resetStartSpell] at hp <;>
        simp [String.toList_append] at hp
  | west b =>
      rcases b with ⟨ν,p,k,b⟩
      cases b <;>
        dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell, northBase,
            Tile.Construction.Passes.Delay.WestSpelling.spell,
            Tile.Construction.Passes.Delay.WestSpelling.portSpell] at hp <;>
        simp [String.toList_append] at hp
  | route ν p k b =>
      cases b <;>
        dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell, northBase,
            Tile.Construction.Passes.Delay.Spelling.routeSpell,
            Tile.Construction.Passes.Delay.Spelling.routePortSpell] at hp <;>
        simp [String.toList_append] at hp
  | gate ν =>
      have hs := congrArg (fun x : String => x.toList.reverse.head?) h
      cases μ <;> cases ν <;>
        dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell,
            Tile.Construction.Passes.Delay.Spelling.gateSpell,
            Tile.Construction.Passes.Delay.WestSpelling.modeSpell] at hs <;>
        simp [String.toList_append, List.reverse_append] at hs

#print axioms north_preimage
end Tile.Construction.Passes.Delay.StructuralNorthSpellingInj