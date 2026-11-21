/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.SpellChars
public import Tile.Construction.Family.OwnedSpellInjFields

@[expose] public section


/-!
# PROBE spelling: separator-free fields and state-name reflection

This adapts the checked Q6SER field argument in `Tile.Construction.Family.OwnedSpellInjFields` to
PROBE's seven state constructors. Generic decimal, bit, parity and separator
lemmas are reused. No prefix inhabitant, transition or station row is enumerated.
-/
set_option autoImplicit false
namespace Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields
open Tile.Construction.Prefix.ProbeState
open Tile.Construction.Prefix.ProbeReader
open Tile.Construction.Passes.Lift.SpellChars
open Tile.Construction.Family.OwnedSpellInjFree
  (Free fldB free_append free_of_all free_bool)
open Tile.Construction.Family.OwnedSpellInjFields
  (nth field_sep nat_sep parity_sep bool_sep dir_inj)

/-- The two source grammars use the same recursive bit-word encoding. -/
theorem bitsChars_eq : ∀ w : List Bool,
    bitsChars w = Tile.Construction.Family.OwnedSpellInjChars.bitsChars w
  | [] => rfl
  | false :: xs => by
      change '0' :: bitsChars xs = '0' :: Tile.Construction.Family.OwnedSpellInjChars.bitsChars xs
      rw [bitsChars_eq xs]
  | true :: xs => by
      change '1' :: bitsChars xs = '1' :: Tile.Construction.Family.OwnedSpellInjChars.bitsChars xs
      rw [bitsChars_eq xs]

theorem free_probe_bits (w : List Bool) : Free (bitsChars w) := by
  rw [bitsChars_eq]
  exact Tile.Construction.Family.OwnedSpellInjFree.free_bits w

theorem bits_inj (w w' : List Bool) (h : bitsChars w = bitsChars w') : w = w' := by
  rw [bitsChars_eq, bitsChars_eq] at h
  exact Tile.Construction.Family.OwnedSpellInjFields.bitsChars_inj w w' h

/-- PROBE names consist entirely of characters outside the field delimiters. -/
theorem free_name (s : State) : Free (nameChars s) := by
  cases s <;> dsimp only [nameChars] <;>
    repeat (first
      | exact free_probe_bits _
      | exact free_bool _
      | apply free_append
      | exact free_of_all (by decide))

/-- The constructor is read from the phase letter and the fixed seen-bit position. -/
def nameKey (l : List Char) : Nat :=
  if nth l 7 = 'H' then 0
  else if nth l 7 = 'B' then 1
  else if nth l 7 = 'S' then 2
  else if nth l 7 = 'P' then (if nth l 16 = '0' then 3 else 4)
  else if nth l 7 = 'E' then 5
  else 6

def nameIdx : State → Nat
  | .head => 0 | .bad => 1 | .start _ => 2 | .digits0 _ => 3
  | .digits1 _ _ => 4 | .ending _ _ => 5 | .done _ => 6

theorem nameKey_eq (s : State) : nameKey (nameChars s) = nameIdx s := by
  cases s with
  | digits1 b p => cases b <;> kernel_rfl
  | ending b p => cases b <;> kernel_rfl
  | done b => cases b <;> kernel_rfl
  | _ => kernel_rfl

/-- PROBE source names determine the full semantic state, including borrow and prefix. -/
theorem name_inj {s s' : State} (h : nameChars s = nameChars s') : s = s' := by
  have hk := congrArg nameKey h
  rw [nameKey_eq, nameKey_eq] at hk
  cases s with
  | head =>
      cases s' <;> simp [nameIdx] at hk
      rfl
  | bad =>
      cases s' <;> simp [nameIdx] at hk
      rfl
  | start p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.start (Subtype.ext (bits_inj _ _ (List.append_cancel_left h)))
  | digits0 p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.digits0 (Subtype.ext (bits_inj _ _ (List.append_cancel_left h)))
  | digits1 b p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i b' p'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      obtain ⟨hb, h⟩ := bool_sep h
      simp only [List.cons.injEq, true_and] at h
      have hp : p = p' := Subtype.ext (bits_inj _ _ h)
      subst hb hp
      rfl
  | ending b p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i b' p'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      obtain ⟨hb, h⟩ := bool_sep h
      simp only [List.cons.injEq, true_and] at h
      have hp : p = p' := Subtype.ext (bits_inj _ _ h)
      subst hb hp
      rfl
  | done b =>
      cases s' <;> simp [nameIdx] at hk
      rename_i b'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      exact congrArg State.done (bool_sep h).1

theorem name_sep {s s' : State} {d : Char} {r r' : List Char} (hd : fldB d = false)
    (h : nameChars s ++ d :: r = nameChars s' ++ d :: r') : s = s' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := field_sep (free_name s) (free_name s') hd h
  exact ⟨name_inj h1, h2⟩

/-! ## Composite fields -/

theorem state_sep {p p' : Parity} {s s' : State} {d : Char} {r r' : List Char}
    (hd : fldB d = false)
    (h : stateChars p s ++ d :: r = stateChars p' s' ++ d :: r') :
    p = p' ∧ s = s' ∧ r = r' := by
  dsimp only [stateChars] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hp, h⟩ := parity_sep h
  obtain ⟨hs, h⟩ := name_sep hd (List.cons.inj h).2
  exact ⟨hp, hs, h⟩

/-- A transition key followed by `,` determines the transition. -/
theorem transition_sep {tr tr' : Transition} {r r' : List Char}
    (h : transitionChars tr ++ ',' :: r = transitionChars tr' ++ ',' :: r') :
    tr = tr' ∧ r = r' := by
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨p', c', rb', wb', n'⟩ := tr'
  dsimp only [transitionChars] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hp, h⟩ := parity_sep h
  obtain ⟨-, hc, h⟩ := state_sep (by decide) h
  obtain ⟨hr, h⟩ := bool_sep h
  obtain ⟨hw, h⟩ := bool_sep h
  obtain ⟨-, hn, hfin⟩ := state_sep (by decide) h
  subst hp hc hr hw hn
  exact ⟨rfl, hfin⟩

/-- Key of a store-edge name, read at positions 1 and 4. -/
def storeKey (l : List Char) : Nat :=
  if nth l 1 = 'b' then 2 else if nth l 4 = 'a' then 0 else 1

def storeIdx : StoreEdge → Nat
  | .saSa2 => 0
  | .saSb => 1
  | .sbSc => 2

theorem storeKey_eq (e : StoreEdge) (r : List Char) :
    storeKey (storeEdgeChars e ++ r) = storeIdx e := by
  cases e <;> kernel_rfl

theorem storeEdge_sep {e e' : StoreEdge} {r r' : List Char}
    (h : storeEdgeChars e ++ r = storeEdgeChars e' ++ r') : e = e' ∧ r = r' := by
  have hk := congrArg storeKey h
  rw [storeKey_eq, storeKey_eq] at hk
  cases e <;> cases e' <;> simp [storeIdx] at hk <;>
    exact ⟨rfl, List.append_cancel_left h⟩

/-- Constructor tags of the three reset-start keys. -/
def resetKeyKey (l : List Char) : Nat :=
  if nth l 0 = 'c' then 0 else if nth l 0 = 't' then 1 else 2

def resetKeyIdx : ResetKey → Nat
  | .continueKey => 0 | .terminalKey => 1 | .dormant _ => 2

theorem resetKeyKey_eq (k : ResetKey) (r : List Char) :
    resetKeyKey (resetKeyChars k ++ r) = resetKeyIdx k := by
  cases k <;> kernel_rfl

/-- Reset-start key equality separates its semantic key from the following field. -/
theorem resetKey_sep {k k' : ResetKey} {d : Char} {r r' : List Char}
    (hd : fldB d = false)
    (h : resetKeyChars k ++ d :: r = resetKeyChars k' ++ d :: r') :
    k = k' ∧ r = r' := by
  have hk := congrArg resetKeyKey h
  rw [resetKeyKey_eq, resetKeyKey_eq] at hk
  cases k with
  | continueKey =>
      cases k' <;> simp [resetKeyIdx] at hk
      exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  | terminalKey =>
      cases k' <;> simp [resetKeyIdx] at hk
      exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  | dormant s =>
      cases k' <;> simp [resetKeyIdx] at hk
      rename_i s'
      dsimp only [resetKeyChars] at h
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      obtain ⟨hs, h⟩ := name_sep hd h
      exact ⟨congrArg ResetKey.dormant hs, h⟩

end Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields
#print axioms Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields.name_inj
#print axioms Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields.transition_sep
