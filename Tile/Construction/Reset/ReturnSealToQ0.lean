/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- The actual Return-to-retained-Seal singleton in the adjoining owner union.
   This is a concrete source union, not the whole installed Z10B family. -/
module
public import Tile.Construction.Reset.SealDirectReturnFibres
public import Tile.Construction.Reset.WorkingResetFrozenFrames

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Reset.SealDirectReturn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.WorkingReset
open Tile.Construction.Prefix.Stitch (ResetPhase points)
open Tile.Construction.Prefix.Return (xp)

private theorem reset_namespace_ne_exit (a : String) : namespaceReset a ≠ returnExit := by
  intro h
  have he := congrArg (fun s : String => s.toList[13]?) h
  change (("c43-r1-Q6SER-working-reset[" ++ a) ++ "]").toList[13]? = _ at he
  rw [String.append_assoc, Tile.Construction.Return.PeriodicReturnFibres.prefix_char _ _ _
      (by decide)] at he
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
    Tile.Construction.Prefix.WorkingReset.faces r d ≠ some returnExit := by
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
    Tile.Construction.Prefix.WorkingReset.family.fibre d (some returnExit) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨r, rfl, he⟩ := (Tile.Construction.Prefix.WorkingReset.mem_fibre_iff d returnExit t).mp ht
  exact reset_faces_ne_exit r d he

end Tile.Construction.Reset.SealDirectReturn

#print axioms Tile.Construction.Reset.SealDirectReturn.reset_faces_ne_exit
#print axioms Tile.Construction.Reset.SealDirectReturn.reset_exit_fibre_empty
