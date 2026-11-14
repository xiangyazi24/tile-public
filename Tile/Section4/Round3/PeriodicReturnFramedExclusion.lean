/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
All-frame label exclusion for the actual even periodic-return source family.
The checked map uses production Family.map and actual SourceSpell.frame.
The final FrozenFrames/seamRepairAll installation adapter is a separate obligation.
-/
module
public import Tile.Section4.Round3.PeriodicReturnEvenExclusion
public import Tile.Section4.U4.SourceLabelGrammar

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4 Tile.Section4.Round3.Q6StructuralIndex
open Tile.Section4.Round3.Q6StructuralReturn
open Tile.Section4.U4.SourceLabelGrammar

/-- Closed is proved from the final literal; no restriction on the decimal index. -/
theorem lab_closed (phase : String) (n : Nat) : Closed (lab phase n) :=
  lastChar_append ("c43-r1-Q6SER-periodic-return[" ++ phase ++ "," ++ toString n)
    (b := "]") (by decide)

theorem spell_closed (p : Port) : Closed (spell p) := by
  cases p with
  | entrance n => exact lab_closed _ _
  | middle n => exact lab_closed _ _
  | terminal n => exact lab_closed _ _
  | forkIn => rfl
  | continuePort => rfl
  | stopPort => rfl
  | fromHead => rfl
  | toQ0 => rfl

theorem even_internal_closed (a : String) :
    Closed ("c43-r1-Q6RET-even[" ++ a ++ "]") :=
  lastChar_append ("c43-r1-Q6RET-even[" ++ a) (b := "]") (by decide)

theorem spellEven_closed (p : Port) : Closed (spellEven p) := by
  cases p with
  | entrance n => exact even_internal_closed _
  | middle n => exact even_internal_closed _
  | terminal n => exact even_internal_closed _
  | forkIn => exact even_internal_closed _
  | continuePort => exact even_internal_closed _
  | stopPort => exact even_internal_closed _
  | fromHead => rfl
  | toQ0 => rfl

/-- Every pair of frames is excluded, including unequal and zero frames. -/
theorem framed_even_ne_framed_odd (p q : Port) (j k : Fin 4) :
    SourceSpell.frame (spellEven p) j ≠ SourceSpell.frame (spell q) k := by
  intro h
  have hbase := (frame_eq_of_unframed (Closed.unframed (spellEven_closed p))
    (Closed.unframed (spell_closed q)) h).2
  exact spellEven_ne_spell p q hbase

/-- Arbitrary face reindexing covers the actual horizontal rotation once its
production adapter is applied. No hypothesis about the target stock is used. -/
theorem even_rotated_framed_family_fibre_empty
    (σ : Direction 3 → Direction 3) (j k : Fin 4) (e : Direction 3) (p : Port) :
    (evenRecipe.family.map (fun t d =>
      (t (σ d)).map (fun l => SourceSpell.frame l j))).fibre e
      (some (SourceSpell.frame (spell p) k)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht, he⟩ := Family.mem_fibre.mp ht
  rw [Family.stock_map] at ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  rw [Recipe.family_stock] at hu
  obtain ⟨r, rfl⟩ := (mem_evenStock_iff u).mp hu
  change ((typedFaces r (σ e)).map spellEven).map
    (fun l => SourceSpell.frame l j) = some (SourceSpell.frame (spell p) k) at he
  obtain ⟨l, hl, heq⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨q, _, hq⟩ := Option.map_eq_some_iff.mp hl
  subst l
  exact framed_even_ne_framed_odd q p j k heq

end Tile.Section4.Round3.PeriodicReturnFibres

#print axioms Tile.Section4.Round3.PeriodicReturnFibres.framed_even_ne_framed_odd
#print axioms Tile.Section4.Round3.PeriodicReturnFibres.even_rotated_framed_family_fibre_empty
