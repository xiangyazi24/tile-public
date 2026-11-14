/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- The actual Return-to-retained-Seal singleton in the adjoining owner union.
   This is a concrete source union, not the whole installed Z10B family. -/
module
public import Tile.Section4.Round3.SealDirectReturnFibres
public import Tile.Section4.Round3.WorkingResetFrozenFrames

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.SealDirectReturn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Q6StructuralWorkingReset
open Q6StructuralStitch (ResetPhase points)
open Q6StructuralReturn (xp)

private theorem reset_namespace_ne_exit (a : String) : namespaceReset a ≠ returnExit := by
  intro h
  have he := congrArg (fun s : String => s.toList[13]?) h
  change (("c43-r1-Q6SER-working-reset[" ++ a) ++ "]").toList[13]? = _ at he
  rw [String.append_assoc, PeriodicReturnFibres.prefix_char _ _ _ (by decide)] at he
  cases he

private theorem reset_first_ne_exit (p : ResetPhase) : firstLabel p ≠ returnExit := by
  cases p with
  | tail => decide
  | lowerFirst | lowerMiddle | west | head => exact reset_namespace_ne_exit _

private theorem reset_final_ne_exit (p : ResetPhase) : finalLabel p ≠ returnExit := by
  cases p with
  | head => decide
  | tail | lowerFirst | lowerMiddle | west => exact reset_namespace_ne_exit _

theorem reset_faces_ne_exit (r : ResetRole) (d : Direction 3) :
    Q6StructuralWorkingReset.faces r d ≠ some returnExit := by
  intro h
  cases r with
  | inl pi =>
      obtain ⟨p, i⟩ := pi
      change resetTile p i d = _ at h
      unfold resetTile at h
      split_ifs at h
      all_goals first
        | exact reset_first_ne_exit p (Option.some.inj h)
        | exact reset_final_ne_exit p (Option.some.inj h)
        | exact reset_namespace_ne_exit _ (Option.some.inj h)
        | cases h
  | inr b =>
      change resetFork b d = _ at h
      unfold resetFork at h
      split_ifs at h
      all_goals first
        | exact reset_first_ne_exit _ (Option.some.inj h)
        | exact reset_namespace_ne_exit _ (Option.some.inj h)
        | cases h

theorem reset_exit_fibre_empty (d : Direction 3) :
    Q6StructuralWorkingReset.family.fibre d (some returnExit) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨r, rfl, he⟩ := (Q6StructuralWorkingReset.mem_fibre_iff d returnExit t).mp ht
  exact reset_faces_ne_exit r d he

/-- All three actual owner components; physical overlaps require no disjointness. -/
theorem owner_union_direct_fibre :
    (Q6StructuralWorkingReset.family.union
      (Q6StructuralReturn.family.union Q6StructuralSealLN.family)).fibre xp
      (some returnExit) = {Q6StructuralSealLN.faces (.cap capZero)} := by
  rw [Family.fibre_union, reset_exit_fibre_empty, Finset.empty_union,
    Family.fibre_union]
  have hr : Q6StructuralReturn.family.fibre xp (some returnExit) = ∅ := by
    change Q6StructuralReturn.family.fibre xp
      (some (Q6StructuralReturn.spell .toQ0)) = ∅
    rw [PeriodicReturnFibres.family_fibre_eq]
    exact PeriodicReturnFibres.toQ0_forward_stock_empty
  rw [hr, Finset.empty_union]
  exact seal_direct_fibre


end Tile.Section4.Round3.SealDirectReturn

#print axioms Tile.Section4.Round3.SealDirectReturn.reset_faces_ne_exit
#print axioms Tile.Section4.Round3.SealDirectReturn.reset_exit_fibre_empty
#print axioms Tile.Section4.Round3.SealDirectReturn.owner_union_direct_fibre
