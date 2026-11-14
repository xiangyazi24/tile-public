/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Concrete production frame transport for the WorkingReset/Return component.
   Cross-frame source exclusion is proved for every pair of frames. -/
module
public import Tile.Section4.Round3.WorkingResetReturnBridge
public import Tile.Section4.Round3.PeriodicReturnFramedExclusion
public import Tile.Section4.U4.FrozenFrames

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.WorkingResetFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4 Tile.Section4.Round3.Q6StructuralIndex
open Tile.Section4.U4.SourceLabelGrammar
open Tile.Section4.Round3.Q6StructuralStitch (ResetPhase points)
open Tile.Section4.Round3.Q6StructuralWorkingReset
open Tile.Section4.Round3.Q6StructuralReturn (xm xp ym yp zm zp)

theorem namespaceReset_closed (l : String) : Closed (namespaceReset l) :=
  lastChar_append ("c43-r1-Q6SER-working-reset[" ++ l) (b := "]") (by decide)

/-- Any source frame of the adjacent Return excludes any queried frame of
an actual private reset label, not merely its own fixed frame. -/
theorem return_framed_ne_namespace (p : Q6StructuralReturn.Port) (l : String)
    (j k : Fin 4) :
    FrozenFrames.label j (Q6StructuralReturn.spell p) ≠
      FrozenFrames.label k (namespaceReset l) := by
  intro h
  have he := (frame_eq_of_unframed
    (Closed.unframed (PeriodicReturnFibres.spell_closed p))
    (Closed.unframed (namespaceReset_closed l)) h).2
  exact return_spell_ne_namespace p l he

theorem return_frozen_namespace_fibre_empty
    (j k : Fin 4) (d : Direction 3) (l : String) :
    (FrozenFrames.family j Q6StructuralReturn.family).fibre d
      (some (FrozenFrames.label k (namespaceReset l))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht, he⟩ := Family.mem_fibre.mp ht
  rw [FrozenFrames.stock_family] at ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  change u ∈ Q6StructuralReturn.recipe.family.stock at hu
  rw [Recipe.family_stock] at hu
  obtain ⟨r, rfl⟩ := (Q6StructuralReturn.mem_stock_iff u).mp hu
  change ((Q6StructuralReturn.typedFaces r
      ((FrameAction.dirPerm (QT.rhoPow j.val)).symm d)).map Q6StructuralReturn.spell).map
      (FrozenFrames.label j) = some (FrozenFrames.label k (namespaceReset l)) at he
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp ha
  subst a
  exact return_framed_ne_namespace p l j k he

private theorem frozen_fibre_of_singleton (F : Family String) (e : Direction 3)
    (l : String) (t : PhysicalTile 3 String) (j : Fin 4)
    (h : F.fibre e (some l) = {t}) :
    (FrozenFrames.family j F).fibre ((FrameAction.dirPerm (QT.rhoPow j.val)) e)
      (some (FrozenFrames.label j l)) = {FrozenFrames.tile j t} := by
  have he := FrozenFrames.fibre_family j F ((FrameAction.dirPerm (QT.rhoPow j.val)) e)
    (some l)
  simp only [Option.map_some, Equiv.symm_apply_apply] at he
  rw [he, h, Finset.image_singleton]

/-- Exact framed physical singleton for every one of the internal source
edges in the real adjoining two-family component. -/
theorem reset_return_frozen_edge_fibre
    (p : ResetPhase) (i : Fin (points p).length)
    (hi : i.val + 1 < (points p).length) (j : Fin 4) :
    (FrozenFrames.family j (family.union Q6StructuralReturn.family)).fibre
      ((FrameAction.dirPerm (QT.rhoPow j.val))
        (Q6StructuralNativeReturn.toward ((points p)[i.val])
          ((points p)[i.val + 1]'hi)).opposite)
      (some (FrozenFrames.label j (edge p i.val))) =
      {FrozenFrames.tile j (resetTile p ⟨i.val + 1, hi⟩)} :=
  frozen_fibre_of_singleton _ _ _ _ j (reset_return_edge_fibre p i hi)

/-- Exact complete-tile head seam transported by the production frame map. -/
theorem reset_return_frozen_head_fibre (j : Fin 4) :
    (FrozenFrames.family j (family.union Q6StructuralReturn.family)).fibre
      ((FrameAction.dirPerm (QT.rhoPow j.val)) zp)
      (some (FrozenFrames.label j returnEntry)) =
      {FrozenFrames.tile j (Q6StructuralReturn.faces (.entrance ⟨0, by decide⟩))} :=
  frozen_fibre_of_singleton _ _ _ _ j reset_return_head_fibre

end Tile.Section4.Round3.WorkingResetFibres

#print axioms Tile.Section4.Round3.WorkingResetFibres.return_frozen_namespace_fibre_empty
#print axioms Tile.Section4.Round3.WorkingResetFibres.reset_return_frozen_edge_fibre
#print axioms Tile.Section4.Round3.WorkingResetFibres.reset_return_frozen_head_fibre
