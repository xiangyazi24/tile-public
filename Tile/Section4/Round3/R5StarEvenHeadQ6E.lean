/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarEvenHeadStation
public import Tile.Section4.Round3.R5StarEvenHeadExtras
public import Tile.Section4.U4.R5PartialCatalog

@[expose] public section


/-!
# Full even HEAD LN0 receiver fibre in the source-primary Q6E family

The union is exactly R5Q6Lo3Q6EStructural.sourceBase: direct-even stations,
retained even seal, repaired PROBE stations, and retained PROBE reset roles.
The query and singleton receiver are source constructors. There is no numeric
Q6EvenString equality assumption and no claim about foreign inventory rows.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarEvenHeadQ6E

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open R5StarEvenHeadStation

attribute [local irreducible] Family.stock Inventory.stock

private theorem fibre_empty_of_no_query (F : Family String)
    (h : ∀ (t : PhysicalTile 3 String), t ∈ F.stock → t xm ≠ some query) :
    F.fibre xm (some query) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hm,hf⟩ := Family.mem_fibre.mp ht
  exact h t hm hf

theorem seal_fibre_empty :
    R5Q6Lo3Q6EStructural.sealFamily.fibre xm (some query) = ∅ :=
  fibre_empty_of_no_query _ (fun t ht => R5StarEvenHeadExtras.seal_no_q t ht xm)

theorem probe_station_fibre_empty :
    Z10BStructuralProbe.stationFamily.fibre xm (some query) = ∅ :=
  fibre_empty_of_no_query _
    (fun t ht => R5StarEvenHeadExtras.probe_station_no_q t ht xm)

theorem probe_reset_fibre_empty :
    Z10BStructuralProbe.resetFamily.fibre xm (some query) = ∅ :=
  fibre_empty_of_no_query _
    (fun t ht => R5StarEvenHeadExtras.probe_reset_no_q t ht xm)

/-- Exact full local receiver fibre, including every actual source summand. -/
theorem sourceBase_fibre :
    R5Q6Lo3Q6EStructural.sourceBase.fibre xm (some query) = {receiver} := by
  simp only [R5Q6Lo3Q6EStructural.sourceBase, Family.fibre_union,
    station_fibre, seal_fibre_empty, probe_station_fibre_empty,
    probe_reset_fibre_empty, Finset.union_empty]

theorem sourceBase_receiver_unique (t : PhysicalTile 3 String)
    (ht : t ∈ R5Q6Lo3Q6EStructural.sourceBase.stock)
    (hf : t xm = some query) : t = receiver := by
  have hm : t ∈ R5Q6Lo3Q6EStructural.sourceBase.fibre xm (some query) :=
    Family.mem_fibre.mpr ⟨ht,hf⟩
  rw [sourceBase_fibre] at hm
  exact Finset.mem_singleton.mp hm

/-- The witness is installed through the direct-even source component. -/
theorem receiver_member_sourceBase :
    receiver ∈ R5Q6Lo3Q6EStructural.sourceBase.stock := by
  simp only [R5Q6Lo3Q6EStructural.sourceBase, Family.stock_union, Finset.mem_union]
  exact Or.inl receiver_member

/-- The exact physical frame map carries the complete local fibre. -/
theorem sourceFamily_fibre (turn : Fin 4) :
    (R5Q6Lo3Q6EStructural.sourceFamily turn).fibre
      ((FrameAction.dirPerm (QT.rhoPow turn.val)) xm)
      (some (FrozenFrames.label turn query)) =
        {FrozenFrames.tile turn receiver} := by
  change (FrozenFrames.family turn R5Q6Lo3Q6EStructural.sourceBase).fibre
    ((FrameAction.dirPerm (QT.rhoPow turn.val)) xm)
    ((some query).map (FrozenFrames.label turn)) = _
  rw [FrozenFrames.fibre_family, Equiv.symm_apply_apply, sourceBase_fibre,
    Finset.image_singleton]

/-- This is the actual catalog's source-primary Q6E row, in every frame. -/
theorem catalog_fibre (turn : Fin 4) :
    (R5Inventory.r5Inventory.family (.q6e turn)).fibre
      ((FrameAction.dirPerm (QT.rhoPow turn.val)) xm)
      (some (FrozenFrames.label turn query)) =
        {FrozenFrames.tile turn receiver} := by
  change (R5Q6Lo3Q6EStructural.sourceFamily turn).fibre _ _ = _
  exact sourceFamily_fibre turn

end Tile.Section4.Round3.R5StarEvenHeadQ6E

#check Tile.Section4.Round3.R5StarEvenHeadQ6E.sourceBase_fibre
#check Tile.Section4.Round3.R5StarEvenHeadQ6E.catalog_fibre
#print axioms Tile.Section4.Round3.R5StarEvenHeadQ6E.sourceBase_fibre
#print axioms Tile.Section4.Round3.R5StarEvenHeadQ6E.catalog_fibre
