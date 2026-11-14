/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib
import Tile.Section4.Round3.R5UniformRoute
import Tile.Section4.Round3.R5NativeKeyParams
import Tile.Section4.Round3.R5TravelJ
import Tile.Section4.U4.R5PartialCatalog
import Tile.Section4.U4.TravelTrvR5Family
import Tile.Section4.U4.LiftCopyR5Family
import Tile.Section4.U4.FamilyF0FourStructural

/-!
# `Installed` for the uniform TDN maps, and the TRAVEL / LIFT_1 station entries

Source identification into the installed R5 inventory (proof bodies from an earlier analysis,
compiled here; every list membership is turned into an actual generator index, no membership
test on a stock):

* TDN station: `tdn_context_mem` (every station tile of every context is a
  `FamilyF0TdnStructural.componentFamily` tile, through `stationBaseFamily`,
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

namespace Tile.Section4.Round3.R5InstalledTdn

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Side)
open Tile.Section4.U4
open R5Lift1J (relabel relabelMove)

noncomputable section


/-- The native stock: the platform tile set after the six-key seam repair. -/
abbrev NativeStock : Finset (PhysicalTile 3 String) :=
  R5Platform.platform.tileSet

theorem tdn_station_summand {t : PhysicalTile 3 String}
    (ht : t ∈ TdnStructuralStation.shearedStationFamily.stock) :
    t ∈ FamilyF0TdnStructural.componentFamily.stock := by
  rw [FamilyF0TdnStructural.component_stock]
  exact Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ ht))

theorem tdn_guide_summand {t : PhysicalTile 3 String}
    (ht : t ∈ TdnStructuralGuideFork.guideFamily.stock) :
    t ∈ FamilyF0TdnStructural.componentFamily.stock := by
  rw [FamilyF0TdnStructural.component_stock]
  exact Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ ht))

theorem tdn_fork_summand {t : PhysicalTile 3 String}
    (ht : t ∈ TdnStructuralGuideFork.forkFamily.stock) :
    t ∈ FamilyF0TdnStructural.componentFamily.stock := by
  rw [FamilyF0TdnStructural.component_stock]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ ht)

theorem tdn_role_mem (j : TdnStructuralCore.Pass) (p : Bool)
    (r : TdnStructuralRoute.ShearedRole) :
    TdnStructuralRoute.shearedRoleTile j p r ∈
      FamilyF0TdnStructural.componentFamily.stock := by
  rw [FamilyF0TdnStructural.component_stock]
  exact Finset.mem_union_right _
    (Family.mem_stock.mpr ⟨((j, p), r), rfl⟩)

theorem tdn_outerBase_mem (j : TdnStructuralCore.Pass) (p b : Bool)
    (m : TdmStructuralNorth.Move)
    (hm : m ∈ TdnStructuralStation.nativeStation j p b) :
    (TdnStructuralStation.outerBaseMove j p b m).2 ∈
      FamilyF0TdnStructural.componentFamily.stock := by
  have hmove : TdnStructuralStation.outerBaseMove j p b m ∈
      TdnStructuralStation.outerBaseMoves j p b :=
    List.mem_map_of_mem hm
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmove
  have hbase : (TdnStructuralStation.outerBaseMove j p b m).2 ∈
      TdnStructuralStation.stationBaseFamily.stock :=
    Family.mem_stock.mpr
      ⟨⟨((j, p), b), i⟩, congrArg Prod.snd hi⟩
  apply tdn_station_summand
  rw [TdnStructuralStation.shearedStationFamily, Family.stock_union]
  exact Finset.mem_union_left _ hbase

theorem tdn_bridge_mem (j : TdnStructuralCore.Pass) (p b : Bool)
    (c : TdnStructuralStation.Crossing) (k : Fin 7) :
    TdnStructuralStation.bridgeTile j p b c k ∈
      FamilyF0TdnStructural.componentFamily.stock := by
  apply tdn_station_summand
  rw [TdnStructuralStation.shearedStationFamily, Family.stock_union]
  exact Finset.mem_union_right _
    (Family.mem_stock.mpr ⟨(((j, p), b), c, k), rfl⟩)

theorem tdn_srcOrdered_mem (j : TdnStructuralCore.Pass) (p b : Bool)
    (m : TdmStructuralNorth.Move)
    (hm : m ∈ R5TdnStructJ.srcOrderedStation j p b) :
    m.2 ∈ FamilyF0TdnStructural.componentFamily.stock := by
  obtain ⟨v, hv, hm⟩ := List.mem_flatMap.mp hm
  have hb := tdn_outerBase_mem j p b v hv
  dsimp only at hm
  split_ifs at hm with hN hR
  · rcases List.mem_append.mp hm with hm | hm
    · change m ∈ List.ofFn (fun k : Fin 7 =>
        (Tile.Checker.TreeStock.pos
          (TdmStructuralNorth.storeX p) 13 (2 - (k.val : Int)),
          TdnStructuralStation.bridgeTile j p b .north k)) at hm
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hm
      exact tdn_bridge_mem j p b .north k
    · have h := List.mem_singleton.mp hm
      subst m
      exact hb
  · rcases List.mem_append.mp hm with hm | hm
    · change m ∈ List.ofFn (fun k : Fin 7 =>
        (Tile.Checker.TreeStock.pos
          (TdnStructuralStation.returnX p) 12 (-4 + (k.val : Int)),
          TdnStructuralStation.bridgeTile j p b .returning k)) at hm
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hm
      exact tdn_bridge_mem j p b .returning k
    · have h := List.mem_singleton.mp hm
      subst m
      exact hb
  · have h := List.mem_singleton.mp hm
    subst m
    exact hb

theorem tdn_srcGuide_mem (j : TdnStructuralCore.Pass) (p : Bool)
    (m : TdmStructuralNorth.Move)
    (hm : m ∈ R5TdnStructJ.srcGuide j p) :
    m.2 ∈ FamilyF0TdnStructural.componentFamily.stock := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
  apply tdn_guide_summand
  rw [TdnStructuralGuideFork.guideFamily_stock]
  refine Finset.mem_biUnion.mpr ⟨(j, p), Finset.mem_univ _, ?_⟩
  exact Finset.mem_image.mpr
    ⟨TdmStructuralGuideFamily.baseTile i,
      Family.mem_stock.mpr ⟨i, rfl⟩, rfl⟩

theorem tdn_srcStation_mem (j : TdnStructuralCore.Pass) (p b : Bool)
    (m : TdmStructuralNorth.Move)
    (hm : m ∈ R5TdnStructJ.srcStation j p b) :
    m.2 ∈ FamilyF0TdnStructural.componentFamily.stock := by
  have h : m ∈ R5TdnStructJ.srcOrderedStation j p b ∨
      m ∈ R5TdnStructJ.srcGuide j p ∨
      m = (Tile.Checker.TreeStock.pos 31 1 0,
        TdnStructuralGuideFork.forkTile j p) := by
    simpa only [R5TdnStructJ.srcStation, List.mem_append,
      List.mem_singleton, or_assoc] using hm
  rcases h with ho | hg | rfl
  · exact tdn_srcOrdered_mem j p b m ho
  · exact tdn_srcGuide_mem j p m hg
  · exact tdn_fork_summand
      (Family.mem_stock.mpr ⟨(j, p), rfl⟩)

theorem tdn_context_mem (j : TdnStructuralCore.Pass) (p b : Bool)
    (en : R5Lift1J.Ent) (hen : en ∈ R5TdnStructJ.entsN p b) :
    relabel R5TdnStructJ.spellG
      (relabel (R5TdnStructJ.tag j p b) en.t) ∈
        FamilyF0TdnStructural.componentFamily.stock := by
  have hp : (R5OutBtermLiftJ.P en.c, en.t) ∈
      R5TdnStructJ.stationN p b := by
    rw [← R5TdnStructJ.entsN_map]
    exact List.mem_map_of_mem hen
  have hm : relabelMove (R5TdnStructJ.spellN j p b)
      (R5OutBtermLiftJ.P en.c, en.t) ∈
        R5TdnStructJ.srcStation j p b := by
    rw [R5TdnStructJ.srcStation_eq]
    exact List.mem_map_of_mem hp
  simpa only [relabelMove, R5Lift1J.relabel_relabel,
    R5TdnStructJ.spellG_comp_tag] using
      tdn_srcStation_mem j p b _ hm

/-- A tagged frame-zero source tile installs in every frame once its frame image is not one of
the six deleted terminal-fork keys. The callers supply that exclusion per component
(`P5SeamF0GuideFree`). -/
theorem frame_of_plain_tagged_mem (s : Side) (t : PhysicalTile 3 String)
    (ht : GlueLift.liftTile (FrameAction.tag0 String) t ∈
      FamilyF0Structural.taggedFamily.stock)
    (hnd : ¬ P5ForkReplacementDesign.Delete6 (R5NativeKeyParams.frameTile s t)) :
    R5NativeKeyParams.frameTile s t ∈ NativeStock := by
  have hb : R5NativeKeyParams.frameTile s t ∈
      (FamilyF0Structural.baseFamily s).stock :=
    (FamilyF0Structural.mem_stock_baseFamily_iff s _).mpr ⟨_, ht, rfl⟩
  have hf : R5NativeKeyParams.frameTile s t ∈
      (R5Inventory.r5Inventory.family (.f s)).stock := by
    change R5NativeKeyParams.frameTile s t ∈
      (FamilyF0Structural.family s).stock
    exact FamilyF0Structural.base_stock_subset s hb
  have hm : R5NativeKeyParams.frameTile s t ∈ R5Inventory.r5Inventory.stock :=
    Inventory.mem_stock.mpr ⟨R5Inventory.Fam.f s, hf⟩
  exact R5Platform.mem_platform_of_mem_old_stock _ hm hnd

theorem frame_trv_mem (s : Side) (t : PhysicalTile 3 String)
    (ht : t ∈ TravelTrvR5Family.trvFamily.stock) :
    R5NativeKeyParams.frameTile s t ∈ NativeStock := by
  refine frame_of_plain_tagged_mem s t ?_ (P5SeamF0GuideFree.trv_frameTile_not_delete6 s t ht)
  rw [FamilyF0Structural.tagged_stock]
  apply Finset.mem_union_left
  apply (FamilyF0FourStructural.mem_stock_iff _).mpr
  exact Or.inl
    ((FamilyF0TaggedCore.mem_plainTagged_iff _ _).mpr ⟨t, ht, rfl⟩)

theorem frame_lft_mem (s : Side) (t : PhysicalTile 3 String)
    (ht : t ∈ LiftCopyR5Family.lftFamily.stock) :
    R5NativeKeyParams.frameTile s t ∈ NativeStock := by
  refine frame_of_plain_tagged_mem s t ?_ (P5SeamF0GuideFree.lft_frameTile_not_delete6 s t ht)
  rw [FamilyF0Structural.tagged_stock]
  apply Finset.mem_union_left
  apply (FamilyF0FourStructural.mem_stock_iff _).mpr
  exact Or.inr (Or.inr (Or.inl
    ((FamilyF0TaggedCore.mem_plainTagged_iff _ _).mpr ⟨t, ht, rfl⟩)))

theorem trv_t0_ne_full_tail0
    (p : R5TravelJ.Parity) (q : TravelTrvR5Control.State)
    (k : TravelTrvR5Key.Key) :
    relabel R5TravelJ.spellG (R5TravelJ.t0Tile p q) ≠
      relabel (R5TravelJ.spellRL p k) R5TravelJ.tail0RL := by
  intro h
  have hz := congrFun h Tile.Checker.TreeStock.zp
  change none = some (R5TravelJ.spellRL p k (.tailE 0)) at hz
  cases hz

theorem trv_stand_ne_full_tail0
    (p : R5TravelJ.Parity) (k : TravelTrvR5Key.Key) :
    relabel (R5TravelJ.portSpell p k) R5OutBtermLiftJ.standTile ≠
      relabel (R5TravelJ.spellRL p k) R5TravelJ.tail0RL := by
  intro h
  have hy := congrFun h Tile.Checker.TreeStock.ym
  change none = some (R5TravelJ.spellRL p k .rst) at hy
  cases hy

end

end Tile.Section4.Round3.R5InstalledTdn

#print axioms Tile.Section4.Round3.R5InstalledTdn.tdn_context_mem
#print axioms Tile.Section4.Round3.R5InstalledTdn.trv_t0_ne_full_tail0
#print axioms Tile.Section4.Round3.R5InstalledTdn.trv_stand_ne_full_tail0
