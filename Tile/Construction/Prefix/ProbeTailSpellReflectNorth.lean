/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields

@[expose] public section


/-!
# Injectivity of the north-port spelling

`north_inj`: `northPortChars g = northPortChars g'` forces `g = g'`. Different constructors
are told apart by `northKey`, a `Nat`-valued function of four fixed character positions of
the literal head (`base,`/`bridge,` and the port word), evaluated once per constructor by the
kernel. Equal constructors are separated field by field (`Tile.Construction.Family.OwnedSpellInjFields`).
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailSpellReflectNorth

open Tile.Construction.Prefix.ProbeState
open Tile.Construction.Prefix.ProbeReader
open Tile.Construction.Passes.Lift.SpellChars
open Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields
open Tile.Construction.Family.OwnedSpellInjFields (nth nat_sep parity_sep bool_sep dir_inj)

/-- Constructor key of a north-port spelling: position 22 separates `base,` from `bridge,`;
positions 26, 27 and 31 read the port word. -/
def northKey (l : List Char) : Nat :=
  if nth l 22 = 'r' then 14
  else if nth l 26 = 'l' then (if nth l 27 = 'o' then 0 else 1)
  else if nth l 26 = 'b' then (if nth l 27 = 'i' then 2 else 4)
  else if nth l 26 = 'c' then 3
  else if nth l 26 = 'q' then 5
  else if nth l 26 = 'd' then 6
  else if nth l 26 = 's' then (if nth l 27 = 'a' then 7 else 8)
  else if nth l 26 = 'n' then 9
  else if nth l 26 = 'e' then (if nth l 31 = 'j' then 10 else 11)
  else if nth l 26 = 'o' then 12
  else 13

def northIdx : NorthPort → Nat
  | .lo _ _ _ => 0
  | .ln _ _ _ => 1
  | .bi _ _ => 2
  | .cp _ _ => 3
  | .branch _ _ _ => 4
  | .q _ _ _ => 5
  | .d _ _ _ => 6
  | .sa _ _ _ => 7
  | .store _ _ => 8
  | .northPath _ _ => 9
  | .evenJog _ _ => 10
  | .evenDrop _ _ => 11
  | .oddRepair _ _ => 12
  | .returnPath _ _ => 13
  | .bridge _ _ _ => 14

theorem northKey_eq (g : NorthPort) : northKey (northPortChars g) = northIdx g := by
  cases g <;> kernel_rfl

/-- Unfold a north-port equation, right-nest the appends and strip the common literal
head. -/
macro "p5_nf" "at" h:ident : tactic => `(tactic|
  (dsimp only [northPortChars, northBaseChars] at $h:ident
   simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
     true_and] at $h:ident))

/-- **The north-port spelling is injective.** -/
theorem north_inj {g g' : NorthPort} (h : northPortChars g = northPortChars g') : g = g' := by
  have hk := congrArg northKey h
  rw [northKey_eq, northKey_eq] at hk
  cases g with
  | lo p s n =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' n'
      p5_nf at h
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hn, -⟩ := nat_sep (by decide) h
      subst hp hs hn
      rfl
  | ln p s n =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' n'
      p5_nf at h
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hn, -⟩ := nat_sep (by decide) h
      obtain rfl : n = n' := Fin.ext hn
      subst hp hs
      rfl
  | bi p s =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s'
      p5_nf at h
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, -⟩ := state_sep (by decide) h
      subst hp hs
      rfl
  | cp p s =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s'
      p5_nf at h
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, -⟩ := state_sep (by decide) h
      subst hp hs
      rfl
  | branch p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      p5_nf at h
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | q p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      p5_nf at h
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | d p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      p5_nf at h
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | sa p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      p5_nf at h
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | store tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      p5_nf at h
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := storeEdge_sep h
      subst ht he
      rfl
  | northPath tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      p5_nf at h
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | evenJog tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      p5_nf at h
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      obtain rfl : edge = edge' := Fin.ext he
      subst ht
      rfl
  | evenDrop tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      p5_nf at h
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      obtain rfl : edge = edge' := Fin.ext he
      subst ht
      rfl
  | oddRepair tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      p5_nf at h
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | returnPath tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      p5_nf at h
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | bridge tr number outgoing =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' number' outgoing'
      p5_nf at h
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨hn, h⟩ := nat_sep (by decide) h
      have ho := dir_inj h
      obtain rfl : number = number' := Fin.ext hn
      subst ht ho
      rfl

end Tile.Construction.Prefix.ProbeTailSpellReflectNorth

#print axioms Tile.Construction.Prefix.ProbeTailSpellReflectNorth.north_inj
