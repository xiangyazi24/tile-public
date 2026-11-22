/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Concrete production frame transport for the WorkingReset/Return component.
   Cross-frame source exclusion is proved for every pair of frames. -/
module
public import Tile.Construction.Reset.WorkingResetReturnBridge
public import Tile.Construction.Return.PeriodicReturnFramedExclusion
public import Tile.Construction.Frames.Frozen

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Reset.WorkingResetFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Index
open Tile.Construction.Labels.SourceLabelGrammar
open Tile.Construction.Prefix.Stitch (ResetPhase points)
open Tile.Construction.Prefix.WorkingReset
open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

theorem namespaceReset_closed (l : String) : Closed (namespaceReset l) :=
  lastChar_append ("c43-r1-Q6SER-working-reset[" ++ l) (b := "]") (by decide)

/-- Any source frame of the adjacent Return excludes any queried frame of
an actual private reset label, not merely its own fixed frame. -/
theorem return_framed_ne_namespace (p : Tile.Construction.Prefix.Return.Port) (l : String)
    (j k : Fin 4) :
    Tile.Construction.Frames.Frozen.label j (Tile.Construction.Prefix.Return.spell p) ≠
      Tile.Construction.Frames.Frozen.label k (namespaceReset l) := by
  intro h
  have he := (frame_eq_of_unframed
    (Closed.unframed (Tile.Construction.Return.PeriodicReturnFibres.spell_closed p))
    (Closed.unframed (namespaceReset_closed l)) h).2
  exact return_spell_ne_namespace p l he

theorem return_frozen_namespace_fibre_empty
    (j k : Fin 4) (d : Direction 3) (l : String) :
    (Tile.Construction.Frames.Frozen.family j Tile.Construction.Prefix.Return.family).fibre d
      (some (Tile.Construction.Frames.Frozen.label k (namespaceReset l))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht, he⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  rw [Tile.Construction.Frames.Frozen.stock_family] at ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  change u ∈ Tile.Construction.Prefix.Return.recipe.family.stock at hu
  rw [Recipe.family_stock] at hu
  obtain ⟨r, rfl⟩ := (Tile.Construction.Prefix.Return.mem_stock_iff u).mp hu
  change ((Tile.Construction.Prefix.Return.typedFaces r
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm d)).map Tile.Construction.Prefix.Return.spell).map
      (Tile.Construction.Frames.Frozen.label j) = some (Tile.Construction.Frames.Frozen.label k
          (namespaceReset l)) at he
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp ha
  subst a
  exact return_framed_ne_namespace p l j k he

end Tile.Construction.Reset.WorkingResetFibres

#print axioms Tile.Construction.Reset.WorkingResetFibres.return_frozen_namespace_fibre_empty
