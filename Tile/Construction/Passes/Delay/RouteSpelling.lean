/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.KeySpelling

@[expose] public section


/-! Injectivity on keyed route queries, proved by constructor discriminants
and separated source fields. This is not an inverse on the full alphabet. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.RouteSpelling
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.WestSpelling (modeSpell paritySpell keySpell)
open Tile.Construction.Passes.Delay.Spelling
open Tile.Construction.Passes.Delay.SpellingFields
open Tile.Construction.Passes.Delay.KeySpelling

private theorem parity_inj {p q : Parity} (h : paritySpell p = paritySpell q) : p = q := by
  cases p <;> cases q <;> simp_all [paritySpell]

private theorem parity_no_comma (p : Parity) : ',' ∉ (paritySpell p).toList := by
  cases p <;> decide

private theorem parity_split (p q : Parity) (a b : String)
    (h : paritySpell p ++ ("," ++ a) = paritySpell q ++ ("," ++ b)) : p = q ∧ a = b := by
  have h' : paritySpell p ++ String.singleton ',' ++ a =
      paritySpell q ++ String.singleton ',' ++ b := by
    simpa only [show String.singleton ',' = "," from by decide,String.append_assoc] using h
  obtain ⟨hp,ht⟩ := string_separator_inj ',' _ _ _ _ (parity_no_comma p) (parity_no_comma q) h'
  exact ⟨parity_inj hp,ht⟩

private def lowerName (first : Bool) : String := if first then "first" else "middle"

private theorem lower_inj {f g : Bool} (h : lowerName f = lowerName g) : f = g := by
  cases f <;> cases g <;> simp_all [lowerName]

private theorem lower_split (f g : Bool) (a b : String)
    (h : lowerName f ++ ("," ++ a) = lowerName g ++ ("," ++ b)) : f = g ∧ a = b := by
  have ha : ',' ∉ (lowerName f).toList := by cases f <;> decide
  have hb : ',' ∉ (lowerName g).toList := by cases g <;> decide
  have h' : lowerName f ++ String.singleton ',' ++ a =
      lowerName g ++ String.singleton ',' ++ b := by
    simpa only [show String.singleton ',' = "," from by decide,String.append_assoc] using h
  obtain ⟨hf,ht⟩ := string_separator_inj ',' _ _ _ _ ha hb h'
  exact ⟨lower_inj hf,ht⟩

/-- The route-port discriminants select one constructor; its parity, optional
lower-part tag and symbolic edge number then have unique renderings. -/
theorem routePortSpell_inj (p q : Parity) (a b : RoutePort)
    (h : routePortSpell p a = routePortSpell q b) : p = q ∧ a = b := by
  have htag := congrArg (fun s : String => s.toList.take 14) h
  cases a <;> cases b <;>
    dsimp only [routePortSpell] at htag <;>
        simp [String.toList_append, List.take_append] at htag
  all_goals dsimp only [routePortSpell] at h <;>
        simp only [String.append_assoc, String.append_right_inj] at h
  case tailEdge.tailEdge i j =>
    obtain ⟨hp,hi⟩ := parity_split p q _ _ h
    have hij := Nat.repr_injective ((String.append_left_inj "]").mp hi)
    exact ⟨hp,congrArg RoutePort.tailEdge hij⟩
  case tailFork.tailFork =>
    exact ⟨parity_inj ((String.append_left_inj "]").mp h),rfl⟩
  case lowerStart.lowerStart f g =>
    obtain ⟨hp,hf⟩ := parity_split p q _ _ h
    exact ⟨hp,congrArg RoutePort.lowerStart (lower_inj ((String.append_left_inj "]").mp hf))⟩
  case upperStart.upperStart =>
    exact ⟨parity_inj ((String.append_left_inj "]").mp h),rfl⟩
  case lowerEdge.lowerEdge f i g j =>
    obtain ⟨hp,ht⟩ := parity_split p q _ _ h
    obtain ⟨hf,hi⟩ := lower_split f g _ _ ht
    have hij := Nat.repr_injective ((String.append_left_inj "]").mp hi)
    subst g; subst j
    exact ⟨hp,rfl⟩
  case headEdge.headEdge i j =>
    obtain ⟨hp,hi⟩ := parity_split p q _ _ h
    have hij := Nat.repr_injective ((String.append_left_inj "]").mp hi)
    exact ⟨hp,congrArg RoutePort.headEdge hij⟩
  case excursionEdge.excursionEdge i j =>
    obtain ⟨hp,hi⟩ := parity_split p q _ _ h
    have hij := Nat.repr_injective ((String.append_left_inj "]").mp hi)
    exact ⟨hp,congrArg RoutePort.excursionEdge hij⟩

private theorem parity_no_hash (p : Parity) : '#' ∉ (paritySpell p).toList := by
  cases p <;> decide

private theorem lower_no_hash (f : Bool) : '#' ∉ (if f then "first" else "middle").toList := by
  cases f <;> decide

/-- Route-port fields contain no key separator, regardless of edge number. -/
theorem routePortSpell_no_hash (p : Parity) (a : RoutePort) :
    '#' ∉ (routePortSpell p a).toList := by
  have hn (n : Nat) : '#' ∉ Nat.toDigits 10 n := by
    simpa using nat_separator_absent n '#' (by decide)
  cases a <;> dsimp only [routePortSpell] <;>
        simp [String.toList_append, parity_no_hash, lower_no_hash, hn]

private theorem mode_length (μ : Mode) : (modeSpell μ).toList.length = 1 := by
  cases μ <;> decide

private theorem mode_inj {μ ν : Mode} (h : modeSpell μ = modeSpell ν) : μ = ν := by
  cases μ <;> cases ν <;> simp_all [modeSpell]

/-- Exact equality of route query spellings reflects each typed address
field. The theorem is restricted to the source route constructor. -/
theorem routeSpell_inj (μ ν : Mode) (p q : Parity) (k l : DKey) (a b : RoutePort)
    (h : routeSpell μ p k a = routeSpell ν q l b) :
    μ = ν ∧ p = q ∧ k = l ∧ a = b := by
  obtain ⟨hpre,hm⟩ := string_fixed_suffix_inj _ _ _ _
    (by rw [mode_length,mode_length]) h
  have hm' := mode_inj hm
  have hkey : routePortSpell p a ++ String.singleton '#' ++ keySpell k =
      routePortSpell q b ++ String.singleton '#' ++ keySpell l := by
    have ht := (String.append_left_inj "~").mp hpre
    simpa only [show String.singleton '#' = "#" from by decide] using ht
  obtain ⟨hport,hk⟩ := string_separator_inj '#' _ _ _ _
    (routePortSpell_no_hash p a) (routePortSpell_no_hash q b) hkey
  obtain ⟨hp,ha⟩ := routePortSpell_inj p q a b hport
  exact ⟨hm',hp,keySpell_injective hk,ha⟩

private theorem north_prefix (μ : Mode) (p : NorthPort) :
    (Tile.Construction.Passes.Delay.NorthSpelling.spell μ p).toList.take 8 = "c43-r1-n".toList := by
  cases p <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
                  Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
                  Tile.Construction.Passes.Delay.NorthSpelling.northBase] <;>
        simp [String.toList_append, List.take_append]

/-- A route query has a unique typed preimage even when other label
constructors are allowed. This makes no claim about pairs of unused or
dormant labels away from the queried route image. -/
theorem route_preimage (g : Label) (μ : Mode) (p : Parity) (k : DKey) (a : RoutePort)
    (h : spell g = routeSpell μ p k a) : g = .route μ p k a := by
  have h8 := congrArg (fun s : String => s.toList.take 8) h
  have h14 := congrArg (fun s : String => s.toList.take 14) h
  cases g with
  | north ν port =>
      dsimp only [spell] at h8 <;>
        simp only [north_prefix] at h8
      cases a <;> dsimp only [routeSpell, routePortSpell] at h8 <;>
        simp [String.toList_append, List.take_append] at h8
  | guide ν q next port =>
      cases port <;> cases a <;>
        dsimp only [spell, Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell, routeSpell,
            routePortSpell] at h14 <;>
        simp [String.toList_append, List.take_append] at h14
  | excursion ν q l port =>
      cases a <;> dsimp only [spell, routeSpell, routePortSpell] at h8 <;>
        simp [String.toList_append, List.take_append] at h8
  | resetStart ν q token =>
      cases a <;> dsimp only [spell, Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
                      routeSpell, routePortSpell] at h14 <;>
        simp [String.toList_append, List.take_append] at h14
  | west g =>
      rcases g with ⟨ν,q,l,port⟩
      cases port <;> cases a <;>
        dsimp only [spell, Tile.Construction.Passes.Delay.WestSpelling.spell,
            Tile.Construction.Passes.Delay.WestSpelling.portSpell, routeSpell, routePortSpell]
            at h14 <;>
        simp [String.toList_append, List.take_append] at h14
  | route ν q l port =>
      obtain ⟨hm,hp,hk,ha⟩ := routeSpell_inj ν μ q p l k port a h
      subst ν; subst q; subst l; subst port
      rfl
  | gate ν =>
      cases a <;> dsimp only [spell, gateSpell, routeSpell, routePortSpell] at h8 <;>
        simp [String.toList_append, List.take_append] at h8

#print axioms routePortSpell_inj
#print axioms routeSpell_inj
#print axioms route_preimage
end Tile.Construction.Passes.Delay.RouteSpelling
