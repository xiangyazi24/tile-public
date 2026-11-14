/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarOutgoingSource
public import Tile.Section4.Round3.G10PaintChain

@[expose] public section


/-!
# Positive bonds of the complete original TDM station

The context-free TDN station grammar is spelled into the original TDM
native order, both outer bridges, guide and fork. The existing reference
GoodRoute then provides positive bonds; only its appended exit witness
is discarded. No future source registration or joint receiver law is used.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTdmStationParents
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4

abbrev LL := R5Lift1J.LL
private abbrev MoveL := R5Lift1J.MoveL
abbrev Pass := TdmStructuralCore.Pass

/-! Exact TDM spelling on the TDN reference's context-free LL grammar. -/
def tdmBase (j : Pass) (mu p b : Bool) : LL → String
  | .lo _ n => TdmStructuralNorth.lo j mu p n
  | .ln e => TdmStructuralNorth.localLab j mu p "ln" [toString e.val]
  | .bi => TdmStructuralNorth.localLab j mu p "bi" []
  | .cp => TdmStructuralNorth.localLab j mu p "cp" []
  | .branch v =>
      TdmStructuralNorth.localLab j mu p "branch" [TdmStructuralNorth.bitName v]
  | .q v => TdmStructuralNorth.localLab j mu p "q" [TdmStructuralNorth.bitName v]
  | .d v => TdmStructuralNorth.localLab j mu p "d" [TdmStructuralNorth.bitName v]
  | .sa v => TdmStructuralNorth.sa j mu p v
  | .store e => TdmStructuralNorth.transitionLab j mu p b "store"
      [LiftLft1R5Spelling.storeEdgeSpell e]
  | .northPath n =>
      TdmStructuralNorth.transitionLab j mu p b "np" [toString n]
  | .evenJog e =>
      TdmStructuralNorth.transitionLab j mu p b "even-jog" [toString e.val]
  | .evenDrop e =>
      TdmStructuralNorth.transitionLab j mu p b "even-drop" [toString e.val]
  | .oddRepair n =>
      TdmStructuralNorth.transitionLab j mu p b "odd-repair" [toString n]
  | .returnPath n =>
      TdmStructuralNorth.transitionLab j mu p b "return" [toString n]
  | .bridge k o => TdmStructuralNorth.bridgeLab j mu p b k o
  | .guide .entrance =>
      TdmStructuralCore.modeSpell mu (TdmStructuralCore.guidePortSpell j p .entrance)
  | .guide (.edge k) =>
      TdmStructuralCore.modeSpell mu (TdmStructuralCore.guidePortSpell j p (.edge k))
  | .guide .fork =>
      TdmStructuralCore.modeSpell mu (TdmStructuralCore.guidePortSpell j p .fork)
  | .reset => TdmStructuralForkFamily.resetStartForkSpelling j mu p
  | .shear _ _ => ""
  | .missing => ""

def tdmSpell (j : Pass) (mu p b : Bool) : LL → String
  | .shear l k => FamilyF0TdmStructural.shearSpelling (tdmSpell j mu p b l) k
  | .missing => "<missing-crossing>"
  | l => tdmBase j mu p b l

private theorem tdm_reader (j : Pass) (mu p b : Bool) :
    TdmStructuralNorth.reader j mu p b =
      (R5TdnStructJ.readerN b).map (R5Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases b <;>
    simp [TdmStructuralNorth.reader, R5TdnStructJ.readerN,
      R5Lift1J.relabelMove, R5TdnStructJ.relabel_tile2N,
      R5TdnStructJ.relabel_tile3N, tdmSpell, tdmBase,
      TdmStructuralNorth.sa] <;> rfl

private theorem tdm_store (j : Pass) (mu p b : Bool) :
    TdmStructuralNorth.store j mu p b =
      (R5TdnStructJ.storeN p b).map (R5Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases p <;>
    simp [TdmStructuralNorth.store, R5TdnStructJ.storeN,
      R5Lift1J.relabelMove, R5TdnStructJ.relabel_tile2N,
      tdmSpell, tdmBase, TdmStructuralNorth.sa,
      LiftLft1R5Spelling.storeEdgeSpell, Function.comp_def] <;> rfl

private theorem tdm_returning (j : Pass) (mu p b : Bool) :
    TdmStructuralNorth.returning j mu p b =
      (R5TdnStructJ.returningN p b).map
        (R5Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [TdmStructuralNorth.returning, R5TdnStructJ.returningN, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, R5Lift1J.relabelMove, Prod.mk.injEq, true_and]
  simp only [TdmStructuralNorth.returnTile, R5TdnStructJ.returnTileN,
    R5TdnStructJ.relabel_tile2N]
  congr 1
  split_ifs <;> rfl

private theorem tdm_loTail (j : Pass) (mu p b : Bool) :
    TdmStructuralNorth.loTail j mu p =
      (R5TdnStructJ.loTailN p).map
        (R5Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases p <;>
    simp [TdmStructuralNorth.loTail, R5TdnStructJ.loTailN,
      R5Lift1J.relabelMove, R5TdnStructJ.relabel_tile2N,
      tdmSpell, tdmBase] <;> rfl

private theorem tdm_raw (j : Pass) (mu p b : Bool) :
    TdmStructuralNorth.rawNative j mu p b =
      (R5TdnStructJ.rawNativeN p b).map
        (R5Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [TdmStructuralNorth.rawNative, R5TdnStructJ.rawNativeN,
    tdm_reader j mu p b, tdm_store j mu p b, tdm_returning j mu p b, tdm_loTail j mu p b]
  simp only [List.map_append]

private theorem tdm_patch (j : Pass) (mu p b : Bool)
    (q : Position 3) (t : PhysicalTile 3 LL) :
    TdmStructuralNorth.patchLo3 j mu p q
      (R5Lift1J.relabel (tdmSpell j mu p b) t) =
    R5Lift1J.relabel (tdmSpell j mu p b) (R5TdnStructJ.patchLo3N q t) := by
  unfold TdmStructuralNorth.patchLo3 R5TdnStructJ.patchLo3N
  split_ifs
  · rw [R5TdnStructJ.relabel_setFace, R5TdnStructJ.relabel_setFace]
    rfl
  · rfl

private theorem tdm_withFace_bridge (j : Pass) (mu p b : Bool)
    (t : PhysicalTile 3 LL) (d : Direction 3)
    (k : Fin 2) (o : Bool) :
    FamilyF0TdmStructural.withFace
      (R5Lift1J.relabel (tdmSpell j mu p b) t) d
      (some (TdmStructuralNorth.bridgeLab j mu p b k o)) =
    R5Lift1J.relabel (tdmSpell j mu p b)
      (R5Lift1J.setFaceL t d (some (.bridge k o))) := by
  rw [R5TdnStructJ.relabel_setFace]
  rfl

private def nativePatchN (p b : Bool) (q : Position 3) (t : PhysicalTile 3 LL) :
    PhysicalTile 3 LL :=
  let y := TdmStructuralNorth.sourceStoreY b
  let x0 := TdmStructuralNorth.storeX p
  let x1 : Int := if p then 5 else 3
  if q = pos x0 (y-1) 2 then R5Lift1J.setFaceL t yp (some (.bridge 0 false))
  else if q = pos x0 y 2 then R5Lift1J.setFaceL t ym (some (.bridge 0 true))
  else if q = pos x1 y 3 then R5Lift1J.setFaceL t ym (some (.bridge 1 false))
  else if q = pos x1 (y-1) 3 then R5Lift1J.setFaceL t yp (some (.bridge 1 true))
  else t

private theorem tdm_nativePatch (j : Pass) (mu p b : Bool)
    (q : Position 3) (t : PhysicalTile 3 LL) :
    (let y := TdmStructuralNorth.sourceStoreY b
     let x0 := TdmStructuralNorth.storeX p
     let x1 : Int := if p then 5 else 3
     if q = pos x0 (y-1) 2 then FamilyF0TdmStructural.withFace
       (R5Lift1J.relabel (tdmSpell j mu p b) t) yp (some (TdmStructuralNorth.bridgeLab j mu p b 0 false))
     else if q = pos x0 y 2 then FamilyF0TdmStructural.withFace
       (R5Lift1J.relabel (tdmSpell j mu p b) t) ym (some (TdmStructuralNorth.bridgeLab j mu p b 0 true))
     else if q = pos x1 y 3 then FamilyF0TdmStructural.withFace
       (R5Lift1J.relabel (tdmSpell j mu p b) t) ym (some (TdmStructuralNorth.bridgeLab j mu p b 1 false))
     else if q = pos x1 (y-1) 3 then FamilyF0TdmStructural.withFace
       (R5Lift1J.relabel (tdmSpell j mu p b) t) yp (some (TdmStructuralNorth.bridgeLab j mu p b 1 true))
     else R5Lift1J.relabel (tdmSpell j mu p b) t)=
      R5Lift1J.relabel (tdmSpell j mu p b) (nativePatchN p b q t) := by
  dsimp only [nativePatchN]
  split_ifs <;> simp only [tdm_withFace_bridge]

private theorem tdm_native (j : Pass) (mu p b : Bool) :
    TdmStructuralNorth.nativeStation j mu p b =
      (R5TdnStructJ.nativeStationN p b).map
        (R5Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [TdmStructuralNorth.nativeStation, tdm_raw,
    R5TdnStructJ.nativeStationN, List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  let patched :=
    if q = pos (TdmStructuralNorth.storeX p) (TdmStructuralNorth.sourceStoreY b-1) 2 then
      FamilyF0TdmStructural.withFace (R5Lift1J.relabel (tdmSpell j mu p b) t) yp
        (some (TdmStructuralNorth.bridgeLab j mu p b 0 false))
    else if q = pos (TdmStructuralNorth.storeX p) (TdmStructuralNorth.sourceStoreY b) 2 then
      FamilyF0TdmStructural.withFace (R5Lift1J.relabel (tdmSpell j mu p b) t) ym
        (some (TdmStructuralNorth.bridgeLab j mu p b 0 true))
    else if q = pos (if p then 5 else 3) (TdmStructuralNorth.sourceStoreY b) 3 then
      FamilyF0TdmStructural.withFace (R5Lift1J.relabel (tdmSpell j mu p b) t) ym
        (some (TdmStructuralNorth.bridgeLab j mu p b 1 false))
    else if q = pos (if p then 5 else 3) (TdmStructuralNorth.sourceStoreY b-1) 3 then
      FamilyF0TdmStructural.withFace (R5Lift1J.relabel (tdmSpell j mu p b) t) yp
        (some (TdmStructuralNorth.bridgeLab j mu p b 1 true))
    else R5Lift1J.relabel (tdmSpell j mu p b) t
  have hp : patched=R5Lift1J.relabel (tdmSpell j mu p b) (nativePatchN p b q t) :=
    tdm_nativePatch j mu p b q t
  change
    (if q = pos (TdmStructuralNorth.storeX p) (TdmStructuralNorth.sourceStoreY b) 2 then
      [TdmStructuralNorth.bridge0 j mu p b,
        (TdmStructuralNorth.northShift (TdmStructuralNorth.sourceStoreY b) q,
          TdmStructuralNorth.patchLo3 j mu p q patched)]
    else if q = pos (if p then 5 else 3) (TdmStructuralNorth.sourceStoreY b) 3 then
      [(TdmStructuralNorth.northShift (TdmStructuralNorth.sourceStoreY b) q,
          TdmStructuralNorth.patchLo3 j mu p q patched),TdmStructuralNorth.bridge1 j mu p b]
    else [(TdmStructuralNorth.northShift (TdmStructuralNorth.sourceStoreY b) q,
      TdmStructuralNorth.patchLo3 j mu p q patched)])=
    (if q = pos (TdmStructuralNorth.storeX p) (TdmStructuralNorth.sourceStoreY b) 2 then
      [R5TdnStructJ.bridge0N p b,
        (TdmStructuralNorth.northShift (TdmStructuralNorth.sourceStoreY b) q,
          R5TdnStructJ.patchLo3N q (nativePatchN p b q t))]
    else if q = pos (if p then 5 else 3) (TdmStructuralNorth.sourceStoreY b) 3 then
      [(TdmStructuralNorth.northShift (TdmStructuralNorth.sourceStoreY b) q,
          R5TdnStructJ.patchLo3N q (nativePatchN p b q t)),R5TdnStructJ.bridge1N p b]
    else [(TdmStructuralNorth.northShift (TdmStructuralNorth.sourceStoreY b) q,
      R5TdnStructJ.patchLo3N q (nativePatchN p b q t))]).map
        (R5Lift1J.relabelMove (tdmSpell j mu p b))
  simp_rw [hp,tdm_patch j mu p b q (nativePatchN p b q t)]
  by_cases h0 : q=pos (TdmStructuralNorth.storeX p) (TdmStructuralNorth.sourceStoreY b) 2
  · simp only [if_pos h0,List.map_cons,List.map_nil,R5Lift1J.relabelMove,
      TdmStructuralNorth.bridge0,R5TdnStructJ.bridge0N,R5TdnStructJ.relabel_tile2N] <;> rfl
  · by_cases h1 : q=pos (if p then 5 else 3) (TdmStructuralNorth.sourceStoreY b) 3
    · simp only [if_neg h0,if_pos h1,List.map_cons,List.map_nil,R5Lift1J.relabelMove,
        TdmStructuralNorth.bridge1,R5TdnStructJ.bridge1N,R5TdnStructJ.relabel_tile2N] <;> rfl
    · simp only [if_neg h0,if_neg h1,List.map_cons,List.map_nil,R5Lift1J.relabelMove] <;> rfl

private theorem tdm_outer (j : Pass) (mu p b : Bool) (m : MoveL) :
    TdmStructuralStationShear.outerBaseMove j mu p b
      (R5Lift1J.relabelMove (tdmSpell j mu p b) m) =
    R5Lift1J.relabelMove (tdmSpell j mu p b)
      (R5TdnStructJ.outerBaseMoveN p b m) := by
  obtain ⟨q, t⟩ := m
  apply Prod.ext
  · rfl
  · change
      (if q = TdmStructuralStationShear.northBefore p then
        FamilyF0TdmStructural.withFace (R5Lift1J.relabel (tdmSpell j mu p b) t) yp
          (some (FamilyF0TdmStructural.shearSpelling (TdmStructuralStationShear.northCrossed j mu p b) 0))
      else if q = TdmStructuralStationShear.northAfter p then
        FamilyF0TdmStructural.withFace
          (FamilyF0TdmStructural.withFace (R5Lift1J.relabel (tdmSpell j mu p b) t) ym none) zp
          (some (FamilyF0TdmStructural.shearSpelling (TdmStructuralStationShear.northCrossed j mu p b) 7))
      else if q = TdmStructuralStationShear.returnBefore p then
        FamilyF0TdmStructural.withFace (R5Lift1J.relabel (tdmSpell j mu p b) t) ym
          (some (FamilyF0TdmStructural.shearSpelling (TdmStructuralStationShear.returnCrossed j mu p b) 0))
      else if q = TdmStructuralStationShear.returnAfter p then
        FamilyF0TdmStructural.withFace
          (FamilyF0TdmStructural.withFace (R5Lift1J.relabel (tdmSpell j mu p b) t) yp none) zm
          (some (FamilyF0TdmStructural.shearSpelling (TdmStructuralStationShear.returnCrossed j mu p b) 7))
      else R5Lift1J.relabel (tdmSpell j mu p b) t)=
      R5Lift1J.relabel (tdmSpell j mu p b)
        (if q = TdmStructuralStationShear.northBefore p then
          R5Lift1J.setFaceL t yp (some (.shear (R5TdnStructJ.northCrossedN b) 0))
        else if q = TdmStructuralStationShear.northAfter p then
          R5Lift1J.setFaceL (R5Lift1J.setFaceL t ym none) zp
            (some (.shear (R5TdnStructJ.northCrossedN b) 7))
        else if q = TdmStructuralStationShear.returnBefore p then
          R5Lift1J.setFaceL t ym (some (.shear (R5TdnStructJ.returnCrossedN p b) 0))
        else if q = TdmStructuralStationShear.returnAfter p then
          R5Lift1J.setFaceL (R5Lift1J.setFaceL t yp none) zm
            (some (.shear (R5TdnStructJ.returnCrossedN p b) 7))
        else t)
    split_ifs <;> try simp only [R5TdnStructJ.relabel_setFace]
    all_goals rfl

private def asTdnCrossing : TdmStructuralStationShear.Crossing →
    TdnStructuralStation.Crossing
  | .north => .north
  | .returning => .returning

private theorem tdm_bridgeTile (j : Pass) (mu p b : Bool)
    (cross : TdmStructuralStationShear.Crossing) (k : Fin 7) :
    TdmStructuralStationShear.bridgeTile j mu p b cross k =
      R5Lift1J.relabel (tdmSpell j mu p b)
        (R5TdnStructJ.bridgeTileN p b (asTdnCrossing cross) k) := by
  cases cross <;>
    simp only [asTdnCrossing, TdmStructuralStationShear.bridgeTile,
      TdmStructuralStationShear.crossed, R5TdnStructJ.bridgeTileN] <;>
    split_ifs <;>
    simp only [R5TdnStructJ.shearBridgeTileN,
      FamilyF0TdmStructural.shearBridgeTile,
      R5TdnStructJ.relabel_tile2N] <;> rfl

private def ordered (j : Pass) (mu p b : Bool) :
    List TdmStructuralNorth.Move :=
  (TdmStructuralNorth.nativeStation j mu p b).flatMap fun m =>
    let moved := TdmStructuralStationShear.outerBaseMove j mu p b m
    if m.1 = TdmStructuralStationShear.northAfter p then
      R5StarOutgoingSource.tdmNorthBridge j mu p b ++ [moved]
    else if m.1 = TdmStructuralStationShear.returnAfter p then
      R5StarOutgoingSource.tdmReturnBridge j mu p b ++ [moved]
    else [moved]

private theorem tdm_northBridges (j : Pass) (mu p b : Bool) :
    R5StarOutgoingSource.tdmNorthBridge j mu p b=
      (R5TdnStructJ.northBridgeMovesN p b).map
        (R5Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [R5StarOutgoingSource.tdmNorthBridge,R5TdnStructJ.northBridgeMovesN,List.map_ofFn]
  congr 1
  funext k
  exact Prod.ext rfl (tdm_bridgeTile j mu p b .north k)

private theorem tdm_returnBridges (j : Pass) (mu p b : Bool) :
    R5StarOutgoingSource.tdmReturnBridge j mu p b=
      (R5TdnStructJ.returnBridgeMovesN p b).map
        (R5Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [R5StarOutgoingSource.tdmReturnBridge,R5TdnStructJ.returnBridgeMovesN,List.map_ofFn]
  congr 1
  funext k
  exact Prod.ext rfl (tdm_bridgeTile j mu p b .returning k)

private theorem tdm_ordered (j : Pass) (mu p b : Bool) :
    ordered j mu p b =
      (R5TdnStructJ.orderedStationN p b).map
        (R5Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [ordered, tdm_native, R5TdnStructJ.orderedStationN,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  simp only [Function.comp_apply, tdm_outer]
  have hpos : (R5Lift1J.relabelMove (tdmSpell j mu p b) m).1 = m.1 := rfl
  rw [hpos]
  have hn : TdnStructuralStation.northAfter p=TdmStructuralStationShear.northAfter p := rfl
  have hr : TdnStructuralStation.returnAfter p=TdmStructuralStationShear.returnAfter p := rfl
  rw [hn,hr]
  split_ifs <;> simp only [tdm_northBridges j mu p b,tdm_returnBridges j mu p b,
    List.map_append,List.map_cons,List.map_nil]

private def guide (j : Pass) (mu p : Bool) : List TdmStructuralNorth.Move :=
  (List.finRange 63).map fun i =>
    (TdmStructuralNorth.point (FanStructuralGuide.thisPoint i),
     GlueLift.liftTile (TdmStructuralPassFamily.Guide.relabel (j,mu,p))
       (TdmStructuralGuideFamily.baseTile i))

private theorem tdm_guide (j : Pass) (mu p b : Bool) :
    guide j mu p =
      R5Lift1J.guidePieceL.map
        (R5Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [guide, R5Lift1J.guidePieceL, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, R5Lift1J.relabelMove, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext e
  simp only [GlueLift.liftTile_apply, TdmStructuralGuideFamily.baseTile,
    R5Lift1J.relabel, R5Lift1J.guideTileL]
  split_ifs
  · simp [TdmStructuralPassFamily.Guide.relabel,
      TdmStructuralGuideFamily.inputPort,
      LiftLft1R5Guide.incoming, tdmSpell, tdmBase]
    split_ifs <;> rfl
  · simp [TdmStructuralPassFamily.Guide.relabel,
      TdmStructuralGuideFamily.outputPort,
      LiftLft1R5Guide.outgoing, tdmSpell, tdmBase]
    split_ifs <;> rfl
  · rfl

private theorem tdm_fork (j : Pass) (mu p b : Bool) :
    TdmStructuralForkFamily.forkTile j mu p =
      R5Lift1J.relabel (tdmSpell j mu p b) R5Lift1J.forkTileL := by
  funext e
  simp only [TdmStructuralForkFamily.forkTile,
    TdmStructuralForkFamily.incomingDir_eq_xm,
    TdmStructuralNorth.tile3, R5Lift1J.relabel, R5Lift1J.forkTileL]
  split_ifs <;> rfl

/-- Exact full position-and-six-face identity with the ORIGINAL TDM order. -/
theorem actual_tdmStation_eq (j : Pass) (mu p b : Bool) :
    R5StarOutgoingSource.tdmStation j mu p b =
      (R5TdnStructJ.stationN p b).map
        (R5Lift1J.relabelMove (tdmSpell j mu p b)) := by
  change ordered j mu p b ++ guide j mu p ++
    [(Tile.Checker.TreeStock.pos 31 1 0,
      TdmStructuralForkFamily.forkTile j mu p)] = _
  rw [R5TdnStructJ.stationN, List.map_append, List.map_append,
    tdm_ordered j mu p b, tdm_guide j mu p b, tdm_fork j mu p b]
  simp [List.map_singleton, R5Lift1J.relabelMove]

/-! Map the checked TDN reference's positive bonds to the exact TDM labels.
The reference tag is used to prove positivity, not to identify the source
as a TDN pass. All outputs use the fixed original j, mu, p and read bit. -/
private def referenceSpell (j : Pass) (mu p b : Bool) :
    R5TdnStructJ.GLab → String
  | .rdr _ _ l => tdmSpell j mu p b l
  | .prv _ _ _ l => tdmSpell j mu p b l

private theorem referenceSpell_tag (j : Pass) (mu p b : Bool)
    (l : LL) :
    referenceSpell j mu p b
        (R5TdnStructJ.tag
          (⟨j.val, by omega⟩ : TdnStructuralCore.Pass) p b l) =
      tdmSpell j mu p b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

/-- Requested positive-chain leaf: arbitrary original TDM pass/mode/parity/bit. -/
theorem tdm_station_chain (j : TdmStructuralCore.Pass)
    (mu p b : Bool) :
    G10PaintChain.BondChain (R5StarOutgoingSource.tdmStation j mu p b) := by
  let jj : TdnStructuralCore.Pass := ⟨j.val, by omega⟩
  let F : G10PaintChain.MoveMap R5TdnStructJ.globSys.glue :=
    G10PaintChain.MoveMap.relabel (G := R5TdnStructJ.globSys.glue)
      (referenceSpell j mu p b)
  have hroute : G10PaintChain.BondChain
      ((R5TdnStructJ.routeG jj p b false).map F.apply) :=
    G10PaintChain.goodRoute_bondChain R5TdnStructJ.globSys F
      (R5OutBtermLiftJ.P R5Lift1J.parentC)
      (R5TdnStructJ.routeG jj p b false)
      (R5TdnStructJ.good_glob R5TdnStructJ.allShapesN jj p b false)
  have hstation :
      (((R5TdnStructJ.entsN p b).map fun en =>
        (R5OutBtermLiftJ.P en.c,
          R5Lift1J.relabel (R5TdnStructJ.tag jj p b) en.t)).map F.apply) =
        R5StarOutgoingSource.tdmStation j mu p b := by
    calc
      _ = (R5TdnStructJ.stationN p b).map
            (R5Lift1J.relabelMove (tdmSpell j mu p b)) := by
        rw [← R5TdnStructJ.entsN_map]
        simp only [List.map_map]
        apply List.map_congr_left
        intro en hen
        change (R5OutBtermLiftJ.P en.c,
          GlueLift.liftTile (referenceSpell j mu p b) (R5Lift1J.relabel (R5TdnStructJ.tag jj p b) en.t))=
          (R5OutBtermLiftJ.P en.c,R5Lift1J.relabel (tdmSpell j mu p b) en.t)
        apply Prod.ext
        · rfl
        · funext e
          simp only [R5Lift1J.relabel,GlueLift.liftTile_apply,Option.map_map]
          apply congrArg (fun h : LL → String => (en.t e).map h)
          funext l
          exact referenceSpell_tag j mu p b l
      _ = R5StarOutgoingSource.tdmStation j mu p b :=
        (actual_tdmStation_eq j mu p b).symm
  have hwhole :
      G10PaintChain.BondChain
        (R5StarOutgoingSource.tdmStation j mu p b ++
          [F.apply (R5OutBtermLiftJ.P (R5Lift1J.exitCell false),
            R5TdnStructJ.exitTile jj p b false)]) := by
    simpa only [R5TdnStructJ.routeG, List.map_append,
      List.map_singleton, hstation] using hroute
  exact G10PaintChain.BondChain.of_append_left
    [F.apply (R5OutBtermLiftJ.P (R5Lift1J.exitCell false),
      R5TdnStructJ.exitTile jj p b false)]
    _ hwhole

#check @actual_tdmStation_eq
#print axioms actual_tdmStation_eq
#check @tdm_station_chain
#print axioms tdm_station_chain
end Tile.Section4.Round3.R5StarTdmStationParents
