/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Exact source-family singleton receivers for every actual WorkingReset
   private serial edge. Geometry and label provenance are separate lemmas. -/
module
public import Tile.Section4.Round3.WorkingResetEdgeSources
public import Tile.Section4.Round3.P5TWorkingResetGeometryCompat

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.WorkingResetFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6StructuralNativeReturn (toward)
open Tile.Section4.Round3.Q6StructuralStitch (ResetPhase points)
open Tile.Section4.Round3.Q6StructuralWorkingReset

/-- Source-role uniqueness at the opposite face of an actual internal edge.
The current producer cannot receive on its own opposite output face. -/
theorem edge_forward_unique
    (p : ResetPhase) (i : Fin (points p).length)
    (hi : i.val + 1 < (points p).length) (r : ResetRole)
    (h : faces r
      (toward ((points p)[i.val]) ((points p)[i.val + 1]'hi)).opposite =
      some (edge p i.val)) :
    r = .inl ⟨p, ⟨i.val + 1, hi⟩⟩ := by
  obtain ⟨j, rfl, hj⟩ := faces_edge_source r p i.val _ h
  rcases hj with hj | ⟨hj, hn, hd⟩
  · have hj' : j = ⟨i.val + 1, hi⟩ := Fin.ext hj
    subst j
    rfl
  · have hj' : j = i := Fin.ext hj
    subst j
    exact False.elim (Direction.opposite_ne_self _ hd)

/-- Physical-set singleton, including any deduplication of source images.
This covers all five phases and every one of their internal source edges. -/
theorem edge_family_fibre
    (p : ResetPhase) (i : Fin (points p).length)
    (hi : i.val + 1 < (points p).length) :
    family.fibre
      (toward ((points p)[i.val]) ((points p)[i.val + 1]'hi)).opposite
      (some (edge p i.val)) = {resetTile p ⟨i.val + 1, hi⟩} := by
  ext t
  rw [mem_fibre_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨r, rfl, he⟩
    exact congrArg faces (edge_forward_unique p i hi r he)
  · rintro rfl
    exact ⟨.inl ⟨p, ⟨i.val + 1, hi⟩⟩, rfl,
      WorkingResetGeometry.resetTile_next_receives_toward p i hi⟩

end Tile.Section4.Round3.WorkingResetFibres

#print axioms Tile.Section4.Round3.WorkingResetFibres.edge_forward_unique
#print axioms Tile.Section4.Round3.WorkingResetFibres.edge_family_fibre
