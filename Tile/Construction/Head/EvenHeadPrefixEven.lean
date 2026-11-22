/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Head.EvenHeadStation
public import Tile.Construction.Head.EvenHeadExtras
public import Tile.Construction.Labels.PartialCatalog

@[expose] public section


/-!
# Full even HEAD LN0 receiver fibre in the source-primary Q6E family

The union is exactly Tile.Construction.Prefix.Lo3PrefixEven.sourceBase: direct-even stations,
retained even seal, repaired PROBE stations, and retained PROBE reset roles.
The query and singleton receiver are source constructors. There is no numeric
Q6EvenString equality assumption and no claim about foreign inventory rows.
-/
set_option autoImplicit false

namespace Tile.Construction.Head.EvenHeadPrefixEven

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Head.EvenHeadStation

attribute [local irreducible] Tile.Construction.Family.Family.stock
    Tile.Construction.Family.Inventory.stock

private theorem fibre_empty_of_no_query (F : Tile.Construction.Family.Family String)
    (h : ∀ (t : PhysicalTile 3 String), t ∈ F.stock → t xm ≠ some query) :
    F.fibre xm (some query) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hm,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  exact h t hm hf

theorem seal_fibre_empty :
    Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.fibre xm (some query) = ∅ :=
  fibre_empty_of_no_query _ (fun t ht => Tile.Construction.Head.EvenHeadExtras.seal_no_q t ht xm)

theorem probe_station_fibre_empty :
    Tile.Construction.FrameZero.Probe.stationFamily.fibre xm (some query) = ∅ :=
  fibre_empty_of_no_query _
    (fun t ht => Tile.Construction.Head.EvenHeadExtras.probe_station_no_q t ht xm)

theorem probe_reset_fibre_empty :
    Tile.Construction.FrameZero.Probe.resetFamily.fibre xm (some query) = ∅ :=
  fibre_empty_of_no_query _
    (fun t ht => Tile.Construction.Head.EvenHeadExtras.probe_reset_no_q t ht xm)

/-- Exact full local receiver fibre, including every actual source summand. -/
theorem sourceBase_fibre :
    Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.fibre xm (some query) = {receiver} := by
  simp only [Tile.Construction.Prefix.Lo3PrefixEven.sourceBase,
      Tile.Construction.Family.Family.fibre_union,
    station_fibre, seal_fibre_empty, probe_station_fibre_empty,
    probe_reset_fibre_empty, Finset.union_empty]

end Tile.Construction.Head.EvenHeadPrefixEven

#check Tile.Construction.Head.EvenHeadPrefixEven.sourceBase_fibre
#print axioms Tile.Construction.Head.EvenHeadPrefixEven.sourceBase_fibre
