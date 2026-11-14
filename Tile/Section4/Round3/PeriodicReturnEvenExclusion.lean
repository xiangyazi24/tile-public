/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Cross-parity exclusion for the actual periodic-return production family.
No enumeration of roles, physical tiles or source-port natural indices.
-/
module
public import Tile.Section4.Round3.PeriodicReturnFibres

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4 Tile.Section4.Round3.Q6StructuralIndex
open Tile.Section4.Round3.Q6StructuralReturn

theorem prefix_char (head tail : String) (i : Nat) (h : i < head.toList.length) :
    (head ++ tail).toList[i]? = head.toList[i]? := by
  rw [String.toList_append]
  exact List.getElem?_append_left h

/-- Both private odd namespaces have S at the Q6SER constructor marker. -/
theorem spell_char9 (p : Port) : (spell p).toList[9]? = some 'S' := by
  cases p with
  | entrance n =>
      have hs : spell (.entrance n) =
          ("c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ ",") ++
            (toString n ++ "]") := String.append_assoc
      rw [hs]
      exact prefix_char _ _ _ (by decide)
  | middle n =>
      have hs : spell (.middle n) =
          ("c43-r1-Q6SER-periodic-return[" ++ "middle" ++ ",") ++
            (toString n ++ "]") := String.append_assoc
      rw [hs]
      exact prefix_char _ _ _ (by decide)
  | terminal n =>
      have hs : spell (.terminal n) =
          ("c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ ",") ++
            (toString n ++ "]") := String.append_assoc
      rw [hs]
      exact prefix_char _ _ _ (by decide)
  | forkIn => rfl
  | continuePort => rfl
  | stopPort => rfl
  | fromHead => rfl
  | toQ0 => rfl

def mark26 : Port → Char
  | .fromHead | .toQ0 => '['
  | _ => 'r'

/-- Odd direct-return has '[' where even direct-return has its '-even' suffix. -/
theorem spell_char26 (p : Port) : (spell p).toList[26]? = some (mark26 p) := by
  cases p with
  | entrance n =>
      have hs : spell (.entrance n) =
          ("c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ ",") ++
            (toString n ++ "]") := String.append_assoc
      rw [hs]
      exact prefix_char _ _ _ (by decide)
  | middle n =>
      have hs : spell (.middle n) =
          ("c43-r1-Q6SER-periodic-return[" ++ "middle" ++ ",") ++
            (toString n ++ "]") := String.append_assoc
      rw [hs]
      exact prefix_char _ _ _ (by decide)
  | terminal n =>
      have hs : spell (.terminal n) =
          ("c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ ",") ++
            (toString n ++ "]") := String.append_assoc
      rw [hs]
      exact prefix_char _ _ _ (by decide)
  | forkIn => rfl
  | continuePort => rfl
  | stopPort => rfl
  | fromHead => rfl
  | toQ0 => rfl

theorem even_internal_ne_odd (a : String) (q : Port) :
    "c43-r1-Q6RET-even[" ++ a ++ "]" ≠ spell q := by
  intro h
  have hc := congrArg (fun t : String => t.toList[9]?) h
  have hl : ("c43-r1-Q6RET-even[" ++ a ++ "]").toList[9]? = some 'R' := by
    rw [String.append_assoc]
    exact prefix_char _ _ _ (by decide)
  rw [hl, spell_char9] at hc
  cases hc

/-- No even source port spelling equals any odd source port spelling.
This explicitly includes direct-return-even, not merely Q6RET-even. -/
theorem spellEven_ne_spell (p q : Port) : spellEven p ≠ spell q := by
  cases p with
  | entrance n => exact even_internal_ne_odd _ q
  | middle n => exact even_internal_ne_odd _ q
  | terminal n => exact even_internal_ne_odd _ q
  | forkIn => exact even_internal_ne_odd _ q
  | continuePort => exact even_internal_ne_odd _ q
  | stopPort => exact even_internal_ne_odd _ q
  | fromHead =>
      intro h
      have hc := congrArg (fun t : String => t.toList[26]?) h
      rw [spell_char26] at hc
      have hl : (spellEven .fromHead).toList[26]? = some '-' := rfl
      rw [hl] at hc
      cases q <;> cases hc
  | toQ0 =>
      intro h
      have hc := congrArg (fun t : String => t.toList[26]?) h
      rw [spell_char26] at hc
      have hl : (spellEven .toQ0).toList[26]? = some '-' := rfl
      rw [hl] at hc
      cases q <;> cases hc

/-- The whole actual even recipe contributes no receiver of an odd private port. -/
theorem even_stock_odd_fibre_empty (e : Direction 3) (p : Port) :
    evenRecipe.stock.filter (fun t => t e = some (spell p)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
  obtain ⟨r, rfl⟩ := (mem_evenStock_iff t).mp ht
  change (typedFaces r e).map spellEven = some (spell p) at he
  obtain ⟨q, _, hq⟩ := Option.map_eq_some_iff.mp he
  exact spellEven_ne_spell q p hq

/-- Direct adapter to the production family-fibre API. -/
theorem family_fibre_eq (e : Direction 3) (p : Port) :
    family.fibre e (some (spell p)) =
      recipe.stock.filter (fun t => t e = some (spell p)) := by
  simp only [family, Family.fibre, Recipe.family_stock]

theorem even_family_odd_fibre_empty (e : Direction 3) (p : Port) :
    evenRecipe.family.fibre e (some (spell p)) = ∅ := by
  simpa only [Family.fibre, Recipe.family_stock] using even_stock_odd_fibre_empty e p

theorem family_entrance_fibre (i : Fin 34) :
    family.fibre (entranceNextInDir i) (some (spell (.entrance (i.val + 1)))) =
      {faces (.entrance ⟨i.val + 1, by omega⟩)} := by
  rw [family_fibre_eq]
  exact entrance_stock_fibre i

theorem family_reverse_merge_fibre :
    family.fibre zp (some (spell .forkIn)) =
      {faces (.entrance ⟨34, by decide⟩), faces (.middle ⟨34, by decide⟩)} := by
  rw [family_fibre_eq]
  exact fork_reverse_stock_fibre

end Tile.Section4.Round3.PeriodicReturnFibres

#print axioms Tile.Section4.Round3.PeriodicReturnFibres.spellEven_ne_spell
#print axioms Tile.Section4.Round3.PeriodicReturnFibres.even_family_odd_fibre_empty
#print axioms Tile.Section4.Round3.PeriodicReturnFibres.family_entrance_fibre
#print axioms Tile.Section4.Round3.PeriodicReturnFibres.family_reverse_merge_fibre
