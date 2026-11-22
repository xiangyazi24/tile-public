/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib
import Tile.Construction.Probe.SpellFaithful3
import Tile.Construction.Native.KeyParams
import Tile.Construction.Travel.J
import Tile.Construction.Labels.PartialCatalog
import Tile.Construction.Travel.TrvFamily
import Tile.Construction.Passes.Lift.CopyFamily
import Tile.Construction.Family.F0Four

/-!
# `Installed` for the uniform TDN maps, and the TRAVEL / LIFT_1 station entries

Source identification into the installed R5 inventory (proof bodies from an earlier analysis,
compiled here; every list membership is turned into an actual generator index, no membership
test on a stock):

* TDN station: `tdn_context_mem` (every station tile of every context is a
  `Tile.Construction.Family.F0Tdn.componentFamily` tile, through `stationBaseFamily`,
  `stationBridgeFamily`, `guideFamily`, `forkFamily`); route roles `tdn_framed_role_mem`,
  route head `tdn_routeHead_mem`, route body for every `n ≥ 1` `tdn_routeBody_installed`.
* **`installed_fnU`**: `Installed globSys (fnU s)` — the uniform station map sends every
  reference tile to the platform (stand-in `t0Tile j p` ↦ its route head).
* **`installed_fRnU`**: `Installed routeSys (fRnU s)` for the uniform route map, given the
  Q6SER landing LU (the `TDN.12` exit patch) is installed (`Q6Installed`; Q6SER is not an
  F0 family).
* TRAVEL / LIFT_1 station entries: `trv_context_installed`, `lift1_context_installed`;
  TRAVEL route pieces `trv_source_route_installed`; LIFT copies `copy_generator_installed`.

## The one-face reference stand-ins (the source analysis §5)

The reference stocks contain one-face stand-ins that no installed generator produces as such:
TRAVEL / LIFT_1 `t0Tile p x` (only the `ym` reset input), the keyed return's `standTile`
(only the `zp` `tailEdge 0` output) and `luTile` / TDN `luTileR` (only the `zm` launch).  They
are halves of real seam tiles (`trv_t0_ne_full_tail0`, `trv_stand_ne_full_tail0`: each differs
from the full reset-tail head).  Decision: **they are patched, not exempted and not looked up**.
Each stand-in is the only reference partner of a producer face that cannot be exempt (the fork's
`yp` toward the route head, the last head cell's launch face toward the next LU: both look at a
cell that is vacant when the producer is placed), and in the world that face's partner is the
real seam tile; so the receiver law itself forces `f (stand-in) = real seam tile`, exactly as
for TDN (`R5UniformPatch.fnU`, `R5UniformRoute.fRnU`).  Whether a literal one-face tile also
occurs somewhere in the 101-family inventory is then irrelevant: the patched image is the real
tile, installed by the receiving / producing family.  (The `standTile` partner face, the first
tail cell's `zm`, is exempt in `R5ExemptOut.XB`; patching `standTile` to the head keeps
`Installed`.)
-/

set_option autoImplicit false

namespace Tile.Construction.Family.InstalledTdn

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Side)
open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

noncomputable section


/-- The native stock: the platform tile set after the six-key seam repair. -/
abbrev NativeStock : Finset (PhysicalTile 3 String) :=
  Tile.Construction.Platform.TileNumbering.platform.tileSet

theorem tdn_station_summand {t : PhysicalTile 3 String}
    (ht : t ∈ Tile.Construction.Passes.Tdn.Station.shearedStationFamily.stock) :
    t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  rw [Tile.Construction.Family.F0Tdn.component_stock]
  exact Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ ht))

theorem tdn_guide_summand {t : PhysicalTile 3 String}
    (ht : t ∈ Tile.Construction.Passes.Tdn.GuideFork.guideFamily.stock) :
    t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  rw [Tile.Construction.Family.F0Tdn.component_stock]
  exact Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ ht))

theorem tdn_fork_summand {t : PhysicalTile 3 String}
    (ht : t ∈ Tile.Construction.Passes.Tdn.GuideFork.forkFamily.stock) :
    t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  rw [Tile.Construction.Family.F0Tdn.component_stock]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ ht)

theorem tdn_role_mem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (r : Tile.Construction.Passes.Tdn.Route.ShearedRole) :
    Tile.Construction.Passes.Tdn.Route.shearedRoleTile j p r ∈
      Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  rw [Tile.Construction.Family.F0Tdn.component_stock]
  exact Finset.mem_union_right _
    (Tile.Construction.Family.Family.mem_stock.mpr ⟨((j, p), r), rfl⟩)

theorem tdn_outerBase_mem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (hm : m ∈ Tile.Construction.Passes.Tdn.Station.nativeStation j p b) :
    (Tile.Construction.Passes.Tdn.Station.outerBaseMove j p b m).2 ∈
      Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  have hmove : Tile.Construction.Passes.Tdn.Station.outerBaseMove j p b m ∈
      Tile.Construction.Passes.Tdn.Station.outerBaseMoves j p b :=
    List.mem_map_of_mem hm
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmove
  have hbase : (Tile.Construction.Passes.Tdn.Station.outerBaseMove j p b m).2 ∈
      Tile.Construction.Passes.Tdn.Station.stationBaseFamily.stock :=
    Tile.Construction.Family.Family.mem_stock.mpr
      ⟨⟨((j, p), b), i⟩, congrArg Prod.snd hi⟩
  apply tdn_station_summand
  rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union]
  exact Finset.mem_union_left _ hbase

theorem tdn_bridge_mem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (c : Tile.Construction.Passes.Tdn.Station.Crossing) (k : Fin 7) :
    Tile.Construction.Passes.Tdn.Station.bridgeTile j p b c k ∈
      Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  apply tdn_station_summand
  rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union]
  exact Finset.mem_union_right _
    (Tile.Construction.Family.Family.mem_stock.mpr ⟨(((j, p), b), c, k), rfl⟩)

theorem tdn_srcOrdered_mem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (hm : m ∈ Tile.Construction.Passes.Tdn.StructJ.srcOrderedStation j p b) :
    m.2 ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  obtain ⟨v, hv, hm⟩ := List.mem_flatMap.mp hm
  have hb := tdn_outerBase_mem j p b v hv
  dsimp only at hm
  split_ifs at hm with hN hR
  · rcases List.mem_append.mp hm with hm | hm
    · change m ∈ List.ofFn (fun k : Fin 7 =>
        (Tile.Checker.TreeStock.pos
          (Tile.Construction.Passes.Tdm.North.storeX p) 13 (2 - (k.val : Int)),
          Tile.Construction.Passes.Tdn.Station.bridgeTile j p b .north k)) at hm
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hm
      exact tdn_bridge_mem j p b .north k
    · have h := List.mem_singleton.mp hm
      subst m
      exact hb
  · rcases List.mem_append.mp hm with hm | hm
    · change m ∈ List.ofFn (fun k : Fin 7 =>
        (Tile.Checker.TreeStock.pos
          (Tile.Construction.Passes.Tdn.Station.returnX p) 12 (-4 + (k.val : Int)),
          Tile.Construction.Passes.Tdn.Station.bridgeTile j p b .returning k)) at hm
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hm
      exact tdn_bridge_mem j p b .returning k
    · have h := List.mem_singleton.mp hm
      subst m
      exact hb
  · have h := List.mem_singleton.mp hm
    subst m
    exact hb

theorem tdn_srcGuide_mem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (hm : m ∈ Tile.Construction.Passes.Tdn.StructJ.srcGuide j p) :
    m.2 ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
  apply tdn_guide_summand
  rw [Tile.Construction.Passes.Tdn.GuideFork.guideFamily_stock]
  refine Finset.mem_biUnion.mpr ⟨(j, p), Finset.mem_univ _, ?_⟩
  exact Finset.mem_image.mpr
    ⟨Tile.Construction.Passes.Tdm.GuideFamily.baseTile i,
      Tile.Construction.Family.Family.mem_stock.mpr ⟨i, rfl⟩, rfl⟩

theorem tdn_srcStation_mem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (hm : m ∈ Tile.Construction.Passes.Tdn.StructJ.srcStation j p b) :
    m.2 ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  have h : m ∈ Tile.Construction.Passes.Tdn.StructJ.srcOrderedStation j p b ∨
      m ∈ Tile.Construction.Passes.Tdn.StructJ.srcGuide j p ∨
      m = (Tile.Checker.TreeStock.pos 31 1 0,
        Tile.Construction.Passes.Tdn.GuideFork.forkTile j p) := by
    simpa only [Tile.Construction.Passes.Tdn.StructJ.srcStation, List.mem_append,
      List.mem_singleton, or_assoc] using hm
  rcases h with ho | hg | rfl
  · exact tdn_srcOrdered_mem j p b m ho
  · exact tdn_srcGuide_mem j p m hg
  · exact tdn_fork_summand
      (Tile.Construction.Family.Family.mem_stock.mpr ⟨(j, p), rfl⟩)

theorem tdn_context_mem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent) (hen : en ∈
        Tile.Construction.Passes.Tdn.StructJ.entsN p b) :
    relabel Tile.Construction.Passes.Tdn.StructJ.spellG
      (relabel (Tile.Construction.Passes.Tdn.StructJ.tag j p b) en.t) ∈
        Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  have hp : (Tile.Construction.Passes.Out.BtermLiftJ.P en.c, en.t) ∈
      Tile.Construction.Passes.Tdn.StructJ.stationN p b := by
    rw [← Tile.Construction.Passes.Tdn.StructJ.entsN_map]
    exact List.mem_map_of_mem hen
  have hm : relabelMove (Tile.Construction.Passes.Tdn.StructJ.spellN j p b)
      (Tile.Construction.Passes.Out.BtermLiftJ.P en.c, en.t) ∈
        Tile.Construction.Passes.Tdn.StructJ.srcStation j p b := by
    rw [Tile.Construction.Passes.Tdn.StructJ.srcStation_eq]
    exact List.mem_map_of_mem hp
  simpa only [relabelMove, Tile.Construction.Passes.Lift.Lift1J.relabel_relabel,
    Tile.Construction.Passes.Tdn.StructJ.spellG_comp_tag] using
      tdn_srcStation_mem j p b _ hm

/-- A tagged frame-zero source tile installs in every frame once its frame image is not one of
the six deleted terminal-fork keys. The callers supply that exclusion per component
(`Tile.Construction.Family.ApexSeamF0GuideFree`). -/
theorem frame_of_plain_tagged_mem (s : Side) (t : PhysicalTile 3 String)
    (ht : GlueLift.liftTile (FrameAction.tag0 String) t ∈
      Tile.Construction.Family.F0.taggedFamily.stock)
    (hnd : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        (Tile.Construction.Native.KeyParams.frameTile s t)) :
    Tile.Construction.Native.KeyParams.frameTile s t ∈ NativeStock := by
  have hb : Tile.Construction.Native.KeyParams.frameTile s t ∈
      (Tile.Construction.Family.F0.baseFamily s).stock :=
    (Tile.Construction.Family.F0.mem_stock_baseFamily_iff s _).mpr ⟨_, ht, rfl⟩
  have hf : Tile.Construction.Native.KeyParams.frameTile s t ∈
      (Tile.Construction.Labels.Inventory.r5Inventory.family (.f s)).stock := by
    change Tile.Construction.Native.KeyParams.frameTile s t ∈
      (Tile.Construction.Family.F0.family s).stock
    exact Tile.Construction.Family.F0.base_stock_subset s hb
  have hm : Tile.Construction.Native.KeyParams.frameTile s t ∈
      Tile.Construction.Labels.Inventory.r5Inventory.stock :=
    Tile.Construction.Family.Inventory.mem_stock.mpr ⟨Tile.Construction.Labels.Inventory.Fam.f s,
        hf⟩
  exact Tile.Construction.Platform.TileNumbering.mem_platform_of_mem_old_stock _ hm hnd

theorem frame_trv_mem (s : Side) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock) :
    Tile.Construction.Native.KeyParams.frameTile s t ∈ NativeStock := by
  refine frame_of_plain_tagged_mem s t ?_
      (Tile.Construction.Family.ApexSeamF0GuideFree.trv_frameTile_not_delete6 s t ht)
  rw [Tile.Construction.Family.F0.tagged_stock]
  apply Finset.mem_union_left
  apply (Tile.Construction.Family.F0Four.mem_stock_iff _).mpr
  exact Or.inl
    ((Tile.Construction.Family.F0TaggedCore.mem_plainTagged_iff _ _).mpr ⟨t, ht, rfl⟩)

theorem frame_lft_mem (s : Side) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) :
    Tile.Construction.Native.KeyParams.frameTile s t ∈ NativeStock := by
  refine frame_of_plain_tagged_mem s t ?_
      (Tile.Construction.Family.ApexSeamF0GuideFree.lft_frameTile_not_delete6 s t ht)
  rw [Tile.Construction.Family.F0.tagged_stock]
  apply Finset.mem_union_left
  apply (Tile.Construction.Family.F0Four.mem_stock_iff _).mpr
  exact Or.inr (Or.inr (Or.inl
    ((Tile.Construction.Family.F0TaggedCore.mem_plainTagged_iff _ _).mpr ⟨t, ht, rfl⟩)))

end

end Tile.Construction.Family.InstalledTdn

#print axioms Tile.Construction.Family.InstalledTdn.tdn_context_mem
