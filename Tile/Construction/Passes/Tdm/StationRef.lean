/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Tdn.StationOrient
import Tile.Construction.Passes.Tdm.PassFamily

/-!
# The TDM stations are the TDN local stations, TDM-spelled

The TDM source station (`Tile.Construction.Passes.Tdm.North.nativeStation j μ p b`, the outer shear
`Tile.Construction.Passes.Tdm.StationShear.outerBaseMove`, its bridge chains, the guide
`Tile.Construction.Passes.Tdm.PassFamily.Guide.family` and the fork
`Tile.Construction.Passes.Tdm.ForkFamily.forkTile`) has the geometry of the TDN station: it is the
local station `Tile.Construction.Passes.Tdn.StructJ.stationN p b` spelled by the TDM spelling
`spellM j μ p b` (`nativeStation_eq`, `outerBaseMove_relabel`, `bridgeTile_relabel`, `guide_tile`,
`fork_eq`).  Hence (**`mem_station_cases`**) every TDM station, bridge, guide and fork tile is
`strTileM j μ p b en = relabel (spellM j μ p b) en.t` for an entry `en ∈
Tile.Construction.Passes.Tdn.StructJ.entsN p b`.

The proofs are those of `Tile.Construction.Passes.Tdn.StructJ` §2 with the TDM spellings.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationRef

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdm.Core (Pass Mode modeSpell guidePortSpell)
open Tile.Construction.Passes.Tdm.North (sourceStartY sourceStoreY storeX northRunCount
  returnPoints toward northShift point)
open Tile.Construction.Passes.Tdn.StructJ (readerN storeN returningN returnTileN loTailN rawNativeN
  patchLo3N bridge0N bridge1N nativeStationN outerBaseMoveN bridgeTileN shearBridgeTileN
  northCrossedN returnCrossedN orderedStationN northBridgeMovesN returnBridgeMovesN stationN entsN
  entsN_map relabel_tile2N relabel_tile3N relabel_setFace)
open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove tile2L setFaceL MoveL Ent
    guidePieceL
  guideTileL forkTileL)

/-! ## The TDM spelling of the local labels -/

/-- The TDM source spelling of the non-shear local labels of pass `j`, mode `μ`, parity `p`,
bit `b`. -/
def spellBaseM (j : Pass) (μ : Mode) (p b : Bool) : LL → String
  | .lo _ n => Tile.Construction.Passes.Tdm.North.lo j μ p n
  | .ln e => Tile.Construction.Passes.Tdm.North.localLab j μ p "ln" [toString e.val]
  | .bi => Tile.Construction.Passes.Tdm.North.localLab j μ p "bi" []
  | .cp => Tile.Construction.Passes.Tdm.North.localLab j μ p "cp" []
  | .branch v => Tile.Construction.Passes.Tdm.North.localLab j μ p "branch"
                  [Tile.Construction.Passes.Tdm.North.bitName v]
  | .q v => Tile.Construction.Passes.Tdm.North.localLab j μ p "q"
              [Tile.Construction.Passes.Tdm.North.bitName v]
  | .d v => Tile.Construction.Passes.Tdm.North.localLab j μ p "d"
              [Tile.Construction.Passes.Tdm.North.bitName v]
  | .sa v => Tile.Construction.Passes.Tdm.North.sa j μ p v
  | .store e => Tile.Construction.Passes.Tdm.North.transitionLab j μ p b "store"
      [Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e]
  | .northPath k => Tile.Construction.Passes.Tdm.North.transitionLab j μ p b "np" [toString k]
  | .evenJog e => Tile.Construction.Passes.Tdm.North.transitionLab j μ p b "even-jog"
                      [toString e.val]
  | .evenDrop e => Tile.Construction.Passes.Tdm.North.transitionLab j μ p b "even-drop"
                      [toString e.val]
  | .oddRepair k => Tile.Construction.Passes.Tdm.North.transitionLab j μ p b "odd-repair"
                      [toString k]
  | .returnPath k => Tile.Construction.Passes.Tdm.North.transitionLab j μ p b "return" [toString k]
  | .bridge k o => Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b k o
  | .guide .entrance => modeSpell μ (guidePortSpell j p .entrance)
  | .guide (.edge i) => modeSpell μ (guidePortSpell j p (.edge i))
  | .guide .fork => modeSpell μ (guidePortSpell j p .fork)
  | .reset => Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling j μ p
  | .shear _ _ => ""
  | .missing => ""

/-- **The TDM source spelling of a local label**, with the TDM shear labels. -/
def spellM (j : Pass) (μ : Mode) (p b : Bool) : LL → String
  | .shear l k => Tile.Construction.Family.F0Tdm.shearSpelling (spellM j μ p b l) k
  | .missing => "<missing-crossing>"
  | l => spellBaseM j μ p b l

/-! ## The TDM source station is the local station spelled -/

theorem reader_eq (j : Pass) (μ : Mode) (p b : Bool) :
    Tile.Construction.Passes.Tdm.North.reader j μ p b =
        (readerN b).map (relabelMove (spellM j μ p b)) := by
  cases b <;>
    simp [Tile.Construction.Passes.Tdm.North.reader, readerN, relabelMove, relabel_tile2N,
        relabel_tile3N,
      spellM, spellBaseM, Tile.Construction.Passes.Tdm.North.sa] <;> rfl

theorem store_eq (j : Pass) (μ : Mode) (p b : Bool) :
    Tile.Construction.Passes.Tdm.North.store j μ p b =
        (storeN p b).map (relabelMove (spellM j μ p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdm.North.store, storeN, relabelMove, relabel_tile2N,
      spellM, spellBaseM, Tile.Construction.Passes.Tdm.North.sa,
          Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell,
      Function.comp_def] <;> rfl

theorem returning_eq (j : Pass) (μ : Mode) (p b : Bool) :
    Tile.Construction.Passes.Tdm.North.returning j μ p b =
      (returningN p b).map (relabelMove (spellM j μ p b)) := by
  simp only [Tile.Construction.Passes.Tdm.North.returning, returningN, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  simp only [Tile.Construction.Passes.Tdm.North.returnTile, returnTileN, relabel_tile2N]
  congr 1
  rw [apply_ite (spellM j μ p b)]
  rfl

theorem loTail_eq (j : Pass) (μ : Mode) (p : Bool) :
    Tile.Construction.Passes.Tdm.North.loTail j μ p = (loTailN p).map
        (relabelMove (spellM j μ p false)) := by
  cases p <;> simp [Tile.Construction.Passes.Tdm.North.loTail, loTailN, relabelMove, relabel_tile2N,
    spellM, spellBaseM] <;> rfl

theorem loTail_eq' (j : Pass) (μ : Mode) (p b : Bool) :
    (loTailN p).map (relabelMove (spellM j μ p b)) =
      (loTailN p).map (relabelMove (spellM j μ p false)) := by
  cases p <;> simp [loTailN, relabelMove, relabel_tile2N, spellM, spellBaseM]

theorem rawNative_eq (j : Pass) (μ : Mode) (p b : Bool) :
    Tile.Construction.Passes.Tdm.North.rawNative j μ p b =
      (rawNativeN p b).map (relabelMove (spellM j μ p b)) := by
  rw [Tile.Construction.Passes.Tdm.North.rawNative, rawNativeN, reader_eq, store_eq, returning_eq,
    loTail_eq, ← loTail_eq' j μ p b]
  simp only [List.map_append]

theorem patchLo3_relabel (j : Pass) (μ : Mode) (p b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q (relabel (spellM j μ p b) t) =
      relabel (spellM j μ p b) (patchLo3N q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3 patchLo3N
  split_ifs
  · rw [relabel_setFace, relabel_setFace]
    rfl
  · rfl

theorem withFace_bridge (j : Pass) (μ : Mode) (p b : Bool) (t : PhysicalTile 3 LL)
    (d : Direction 3) (k : Fin 2) (o : Bool) :
    Tile.Construction.Family.F0Tdm.withFace (relabel (spellM j μ p b) t) d
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b k o)) =
      relabel (spellM j μ p b) (setFaceL t d (some (.bridge k o))) := by
  rw [relabel_setFace]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem nativeStation_eq (j : Pass) (μ : Mode) (p b : Bool) :
    Tile.Construction.Passes.Tdm.North.nativeStation j μ p b =
      (nativeStationN p b).map (relabelMove (spellM j μ p b)) := by
  rw [Tile.Construction.Passes.Tdm.North.nativeStation, rawNative_eq, nativeStationN,
      List.flatMap_map,
    List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [Function.comp_apply, relabelMove]
  split_ifs <;>
    simp [relabelMove, withFace_bridge, patchLo3_relabel,
        Tile.Construction.Passes.Tdm.North.bridge0,
      Tile.Construction.Passes.Tdm.North.bridge1, bridge0N, bridge1N, relabel_tile2N, spellM,
          spellBaseM] <;>
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem outerBaseMove_relabel (j : Pass) (μ : Mode) (p b : Bool) (m : MoveL) :
    Tile.Construction.Passes.Tdm.StationShear.outerBaseMove j μ p b
        (relabelMove (spellM j μ p b) m) =
      relabelMove (spellM j μ p b) (outerBaseMoveN p b m) := by
  obtain ⟨q, t⟩ := m
  simp only [Tile.Construction.Passes.Tdm.StationShear.outerBaseMove, outerBaseMoveN, relabelMove]
  rw [show Tile.Construction.Passes.Tdm.StationShear.northBefore =
      Tile.Construction.Passes.Tdn.Station.northBefore from rfl,
    show Tile.Construction.Passes.Tdm.StationShear.northAfter =
        Tile.Construction.Passes.Tdn.Station.northAfter from rfl,
    show Tile.Construction.Passes.Tdm.StationShear.returnBefore =
        Tile.Construction.Passes.Tdn.Station.returnBefore from rfl,
    show Tile.Construction.Passes.Tdm.StationShear.returnAfter =
        Tile.Construction.Passes.Tdn.Station.returnAfter from rfl,
    show Tile.Construction.Passes.Tdm.StationShear.outerShift =
        Tile.Construction.Passes.Tdn.Station.outerShift from rfl]
  congr 1
  split_ifs <;> simp only [relabel_setFace] <;> rfl

theorem shearBridge_relabel (j : Pass) (μ : Mode) (p b : Bool) (crossed : LL) (k : ℕ)
    (i o : Direction 3) :
    relabel (spellM j μ p b) (shearBridgeTileN crossed k i o) =
      Tile.Construction.Family.F0Tdm.shearBridgeTile (spellM j μ p b crossed) k i o := by
  funext e
  simp only [relabel, shearBridgeTileN, tile2L, Tile.Construction.Family.F0Tdm.shearBridgeTile]
  split_ifs <;> rfl

theorem bridgeTile_north (j : Pass) (μ : Mode) (p b : Bool) (k : Fin 7) :
    relabel (spellM j μ p b) (bridgeTileN p b .north k) =
      Tile.Construction.Passes.Tdm.StationShear.bridgeTile j μ p b .north k := by
  simp only [bridgeTileN, Tile.Construction.Passes.Tdm.StationShear.bridgeTile]
  split_ifs <;> rw [shearBridge_relabel] <;> rfl

theorem bridgeTile_return (j : Pass) (μ : Mode) (p b : Bool) (k : Fin 7) :
    relabel (spellM j μ p b) (bridgeTileN p b .returning k) =
      Tile.Construction.Passes.Tdm.StationShear.bridgeTile j μ p b .returning k := by
  simp only [bridgeTileN, Tile.Construction.Passes.Tdm.StationShear.bridgeTile]
  split_ifs <;> rw [shearBridge_relabel] <;> rfl

/-! ## The TDM tiles are the entry tiles -/

/-- The String tile of a TDM station entry. -/
def strTileM (j : Pass) (μ : Mode) (p b : Bool) (en : Ent) : PhysicalTile 3 String :=
  relabel (spellM j μ p b) en.t

theorem stationN_ent (j : Pass) (μ : Mode) (p b : Bool) (m : MoveL) (hm : m ∈ stationN p b) :
    ∃ en ∈ entsN p b, relabel (spellM j μ p b) m.2 = strTileM j μ p b en := by
  rw [← entsN_map] at hm
  obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hm
  exact ⟨en, hen, rfl⟩

theorem base_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.stationBaseFamily.stock) :
    ∃ j μ p b en, en ∈ entsN p b ∧ t = strTileM j μ p b en := by
  obtain ⟨⟨⟨⟨j, μ, p⟩, b⟩, i⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  have hm := List.getElem_mem i.isLt
  change _ ∈ (Tile.Construction.Passes.Tdm.North.nativeStation j μ p b).map
    (Tile.Construction.Passes.Tdm.StationShear.outerBaseMove j μ p b) at hm
  obtain ⟨m', hm', he⟩ := List.mem_map.mp hm
  rw [nativeStation_eq] at hm'
  obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'
  rw [outerBaseMove_relabel] at he
  obtain ⟨en, hen, hen'⟩ := stationN_ent j μ p b _
    (Tile.Construction.Passes.Tdn.StationOrient.ordered_sub p b _
        (Tile.Construction.Passes.Tdn.StationOrient.moved_mem p b m0 hm0))
  refine ⟨j, μ, p, b, en, hen, ?_⟩
  change ((Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves j μ p b)[i.val]'i.isLt).2 = _
  rw [← hen', ← he]
  rfl

theorem bridge_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.stationBridgeFamily.stock) :
    ∃ j μ p b en, en ∈ entsN p b ∧ t = strTileM j μ p b en := by
  obtain ⟨⟨⟨⟨j, μ, p⟩, b⟩, c, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change ∃ j' μ' p' b' en, en ∈ entsN p' b' ∧
    Tile.Construction.Passes.Tdm.StationShear.bridgeTile j μ p b c k = strTileM j' μ' p' b' en
  cases c with
  | north =>
    obtain ⟨m, hm, hmt⟩ := Tile.Construction.Passes.Tdn.StationOrient.bridge_mem p b .north k
    obtain ⟨en, hen, hen'⟩ := stationN_ent j μ p b m hm
    refine ⟨j, μ, p, b, en, hen, ?_⟩
    rw [← hen', hmt, bridgeTile_north]
  | returning =>
    obtain ⟨m, hm, hmt⟩ := Tile.Construction.Passes.Tdn.StationOrient.bridge_mem p b .returning k
    obtain ⟨en, hen, hen'⟩ := stationN_ent j μ p b m hm
    refine ⟨j, μ, p, b, en, hen, ?_⟩
    rw [← hen', hmt, bridgeTile_return]

theorem guide_tile (j : Pass) (μ : Mode) (p b : Bool) (i : Fin 63) :
    GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel (j, μ, p))
        (Tile.Construction.Passes.Tdm.GuideFamily.baseTile i) =
      relabel (spellM j μ p b) (guideTileL i) := by
  funext e
  simp only [GlueLift.liftTile_apply, Tile.Construction.Passes.Tdm.GuideFamily.baseTile, relabel,
      guideTileL]
  split_ifs
  · simp only [Option.map_some, Tile.Construction.Passes.Tdm.GuideFamily.inputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming]
    split_ifs <;> rfl
  · simp only [Option.map_some, Tile.Construction.Passes.Tdm.GuideFamily.outputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.outgoing]
    split_ifs <;> rfl
  · rfl

theorem guide_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock) :
    ∃ j μ p b en, en ∈ entsN p b ∧ t = strTileM j μ p b en := by
  rw [Tile.Construction.Passes.Tdm.PassFamily.Guide.stock] at ht
  obtain ⟨⟨j, μ, p⟩, -, ht⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
  have hm : ((pos (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i).1
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i).2.1
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i).2.2 : Position 3), guideTileL i) ∈
          stationN p false := by
    unfold stationN
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  obtain ⟨en, hen, hen'⟩ := stationN_ent j μ p false _ hm
  refine ⟨j, μ, p, false, en, hen, ?_⟩
  change GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel (j, μ, p))
    (Tile.Construction.Passes.Tdm.GuideFamily.baseFamily.gen i) = _
  rw [← hen']
  exact guide_tile j μ p false i

theorem fork_eq (j : Pass) (μ : Mode) (p b : Bool) :
    Tile.Construction.Passes.Tdm.ForkFamily.forkTile j μ p =
        relabel (spellM j μ p b) forkTileL := by
  funext e
  simp only [Tile.Construction.Passes.Tdm.ForkFamily.forkTile,
      Tile.Construction.Passes.Tdm.North.tile3, relabel, forkTileL,
    Tile.Construction.Passes.Tdm.ForkFamily.incomingDir_eq_xm]
  split_ifs <;> rfl

theorem fork_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) :
    ∃ j μ p b en, en ∈ entsN p b ∧ t = strTileM j μ p b en := by
  obtain ⟨⟨j, μ, p⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  have hm : ((pos 31 1 0 : Position 3), forkTileL) ∈ stationN p false := by
    unfold stationN
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨en, hen, hen'⟩ := stationN_ent j μ p false _ hm
  refine ⟨j, μ, p, false, en, hen, ?_⟩
  change Tile.Construction.Passes.Tdm.ForkFamily.forkTile j μ p = _
  rw [← hen', fork_eq j μ p false]

/-- **Every TDM station, bridge, guide and fork tile is a station entry tile.** -/
theorem mem_station_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily.stock ∨
      t ∈ Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock ∨
      t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) :
    ∃ j μ p b en, en ∈ entsN p b ∧ t = strTileM j μ p b en := by
  rcases ht with ht | ht | ht
  · rw [Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at ht
    rcases ht with ht | ht
    · exact base_cases t ht
    · exact bridge_cases t ht
  · exact guide_cases t ht
  · exact fork_cases t ht

end Tile.Construction.Passes.Tdm.StationRef

#print axioms Tile.Construction.Passes.Tdm.StationRef.nativeStation_eq
#print axioms Tile.Construction.Passes.Tdm.StationRef.mem_station_cases
