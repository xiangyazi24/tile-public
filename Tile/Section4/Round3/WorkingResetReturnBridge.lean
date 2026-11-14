/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Actual adjacent-family exclusions and the WorkingReset → Return head seam.
   These statements concern the two production families, not global stock. -/
module
public import Tile.Section4.Round3.WorkingResetBoundaryFibres
public import Tile.Section4.Round3.WorkingResetEdgeFibres
public import Tile.Section4.Round3.PeriodicReturnEvenExclusion

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.WorkingResetFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4 Tile.Section4.Round3.Q6StructuralIndex
open Tile.Section4.Round3.Q6StructuralStitch (ResetPhase points)
open Tile.Section4.Round3.Q6StructuralWorkingReset
open Tile.Section4.Round3.Q6StructuralReturn (xm xp ym yp zm zp)

private theorem regroup (a b c d e : String) :
    a ++ b ++ c ++ d ++ e = a ++ (b ++ c ++ d ++ e) := by
  simp only [String.append_assoc]

private theorem return_lab_char13 (phase : String) (n : Nat) :
    (Q6StructuralReturn.lab phase n).toList[13]? = some 'p' := by
  have hs : Q6StructuralReturn.lab phase n = "c43-r1-Q6SER-periodic-return[" ++
      (phase ++ "," ++ toString n ++ "]") := regroup _ _ _ _ _
  rw [hs]
  exact PeriodicReturnFibres.prefix_char _ _ _ (by decide)

private theorem return_spell_not_w (p : Q6StructuralReturn.Port) :
    (Q6StructuralReturn.spell p).toList[13]? ≠ some 'w' := by
  cases p with
  | entrance n | middle n | terminal n =>
      rw [Q6StructuralReturn.spell, return_lab_char13]
      decide
  | forkIn | continuePort | stopPort | fromHead | toQ0 => decide

/-- Entire private working-reset namespace, not a finite label list. -/
theorem return_spell_ne_namespace (p : Q6StructuralReturn.Port) (l : String) :
    Q6StructuralReturn.spell p ≠ namespaceReset l := by
  intro h
  apply return_spell_not_w p
  rw [h]
  have hs : namespaceReset l = "c43-r1-Q6SER-working-reset[" ++ (l ++ "]") :=
    String.append_assoc
  rw [hs]
  exact PeriodicReturnFibres.prefix_char _ _ _ (by decide)

/-- The actual adjacent return source contributes no private reset receiver,
regardless of the queried face or decimal phase index. -/
theorem return_namespace_fibre_empty (d : Direction 3) (l : String) :
    Q6StructuralReturn.family.fibre d (some (namespaceReset l)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, he⟩ := Family.mem_fibre.mp ht
  change t ∈ Q6StructuralReturn.recipe.family.stock at hs
  rw [Recipe.family_stock] at hs
  obtain ⟨r, rfl⟩ := (Q6StructuralReturn.mem_stock_iff t).mp hs
  change (Q6StructuralReturn.typedFaces r d).map Q6StructuralReturn.spell = _ at he
  obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp he
  exact return_spell_ne_namespace p l hp

/-- All internal edge singletons persist in the actual two-family union. -/
theorem reset_return_edge_fibre
    (p : ResetPhase) (i : Fin (points p).length)
    (hi : i.val + 1 < (points p).length) :
    (family.union Q6StructuralReturn.family).fibre
      (Q6StructuralNativeReturn.toward ((points p)[i.val])
        ((points p)[i.val + 1]'hi)).opposite
      (some (edge p i.val)) = {resetTile p ⟨i.val + 1, hi⟩} := by
  rw [Family.fibre_union, edge_family_fibre p i hi]
  have he := return_namespace_fibre_empty
    (Q6StructuralNativeReturn.toward ((points p)[i.val])
      ((points p)[i.val + 1]'hi)).opposite
    ("c43-r1-edge[" ++ edgeStem p ++ "," ++ toString i.val ++ "]")
  change Q6StructuralReturn.family.fibre _ (some (edge p i.val)) = ∅ at he
  rw [he, Finset.union_empty]

/-- The final working-reset head has exactly the actual Return entrance0 as
receiver in the adjoining union. No arbitrary remainder-family premise. -/
theorem reset_return_head_fibre :
    (family.union Q6StructuralReturn.family).fibre zp (some returnEntry) =
      {Q6StructuralReturn.faces (.entrance ⟨0, by decide⟩)} := by
  rw [Family.fibre_union, returnEntry_family_fibre_empty, Finset.empty_union]
  change Q6StructuralReturn.family.fibre zp
    (some (Q6StructuralReturn.spell .fromHead)) = _
  rw [PeriodicReturnFibres.family_fibre_eq]
  exact PeriodicReturnFibres.fromHead_stock_fibre

end Tile.Section4.Round3.WorkingResetFibres

#print axioms Tile.Section4.Round3.WorkingResetFibres.return_namespace_fibre_empty
#print axioms Tile.Section4.Round3.WorkingResetFibres.reset_return_edge_fibre
#print axioms Tile.Section4.Round3.WorkingResetFibres.reset_return_head_fibre
