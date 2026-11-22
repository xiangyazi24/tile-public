/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Actual adjacent-family exclusions and the WorkingReset → Return head seam.
   These statements concern the two production families, not global stock. -/
module
public import Tile.Construction.Reset.WorkingResetBoundaryFibres
public import Tile.Construction.Reset.WorkingResetEdgeFibres
public import Tile.Construction.Return.PeriodicReturnEvenExclusion

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Reset.WorkingResetFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Index
open Tile.Construction.Prefix.Stitch (ResetPhase points)
open Tile.Construction.Prefix.WorkingReset
open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

private theorem regroup (a b c d e : String) :
    a ++ b ++ c ++ d ++ e = a ++ (b ++ c ++ d ++ e) := by
  simp only [String.append_assoc]

private theorem return_lab_char13 (phase : String) (n : Nat) :
    (Tile.Construction.Prefix.Return.lab phase n).toList[13]? = some 'p' := by
  have hs : Tile.Construction.Prefix.Return.lab phase n = "c43-r1-Q6SER-periodic-return[" ++
      (phase ++ "," ++ toString n ++ "]") := regroup _ _ _ _ _
  rw [hs]
  exact Tile.Construction.Return.PeriodicReturnFibres.prefix_char _ _ _ (by decide)

private theorem return_spell_not_w (p : Tile.Construction.Prefix.Return.Port) :
    (Tile.Construction.Prefix.Return.spell p).toList[13]? ≠ some 'w' := by
  cases p with
  | entrance n | middle n | terminal n =>
      rw [Tile.Construction.Prefix.Return.spell, return_lab_char13]
      decide
  | forkIn | continuePort | stopPort | fromHead | toQ0 => decide

/-- Entire private working-reset namespace, not a finite label list. -/
theorem return_spell_ne_namespace (p : Tile.Construction.Prefix.Return.Port) (l : String) :
    Tile.Construction.Prefix.Return.spell p ≠ namespaceReset l := by
  intro h
  apply return_spell_not_w p
  rw [h]
  have hs : namespaceReset l = "c43-r1-Q6SER-working-reset[" ++ (l ++ "]") :=
    String.append_assoc
  rw [hs]
  exact Tile.Construction.Return.PeriodicReturnFibres.prefix_char _ _ _ (by decide)

/-- The final working-reset head has exactly the actual Return entrance0 as
receiver in the adjoining union. No arbitrary remainder-family premise. -/
theorem reset_return_head_fibre :
    (family.union Tile.Construction.Prefix.Return.family).fibre zp (some returnEntry) =
      {Tile.Construction.Prefix.Return.faces (.entrance ⟨0, by decide⟩)} := by
  rw [Tile.Construction.Family.Family.fibre_union, returnEntry_family_fibre_empty,
      Finset.empty_union]
  change Tile.Construction.Prefix.Return.family.fibre zp
    (some (Tile.Construction.Prefix.Return.spell .fromHead)) = _
  rw [Tile.Construction.Return.PeriodicReturnFibres.family_fibre_eq]
  exact Tile.Construction.Return.PeriodicReturnFibres.fromHead_stock_fibre

end Tile.Construction.Reset.WorkingResetFibres

#print axioms Tile.Construction.Reset.WorkingResetFibres.reset_return_head_fibre
