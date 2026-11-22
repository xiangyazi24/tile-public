/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Out.OutgoingSource
public import Tile.Construction.Passes.Lift.PaintChain

@[expose] public section


/-!
# Positive bonds of the complete original TDM station

The context-free TDN station grammar is spelled into the original TDM
native order, both outer bridges, guide and fork. The existing reference
GoodRoute then provides positive bonds; only its appended exit witness
is discarded. No future source registration or joint receiver law is used.
-/
set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationParents
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace

abbrev LL := Tile.Construction.Passes.Lift.Lift1J.LL
private abbrev MoveL := Tile.Construction.Passes.Lift.Lift1J.MoveL
abbrev Pass := Tile.Construction.Passes.Tdm.Core.Pass

/-! Exact TDM spelling on the TDN reference's context-free LL grammar. -/
def tdmBase (j : Pass) (mu p b : Bool) : LL → String
  | .lo _ n => Tile.Construction.Passes.Tdm.North.lo j mu p n
  | .ln e => Tile.Construction.Passes.Tdm.North.localLab j mu p "ln" [toString e.val]
  | .bi => Tile.Construction.Passes.Tdm.North.localLab j mu p "bi" []
  | .cp => Tile.Construction.Passes.Tdm.North.localLab j mu p "cp" []
  | .branch v =>
      Tile.Construction.Passes.Tdm.North.localLab j mu p "branch"
          [Tile.Construction.Passes.Tdm.North.bitName v]
  | .q v => Tile.Construction.Passes.Tdm.North.localLab j mu p "q"
              [Tile.Construction.Passes.Tdm.North.bitName v]
  | .d v => Tile.Construction.Passes.Tdm.North.localLab j mu p "d"
              [Tile.Construction.Passes.Tdm.North.bitName v]
  | .sa v => Tile.Construction.Passes.Tdm.North.sa j mu p v
  | .store e => Tile.Construction.Passes.Tdm.North.transitionLab j mu p b "store"
      [Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e]
  | .northPath n =>
      Tile.Construction.Passes.Tdm.North.transitionLab j mu p b "np" [toString n]
  | .evenJog e =>
      Tile.Construction.Passes.Tdm.North.transitionLab j mu p b "even-jog" [toString e.val]
  | .evenDrop e =>
      Tile.Construction.Passes.Tdm.North.transitionLab j mu p b "even-drop" [toString e.val]
  | .oddRepair n =>
      Tile.Construction.Passes.Tdm.North.transitionLab j mu p b "odd-repair" [toString n]
  | .returnPath n =>
      Tile.Construction.Passes.Tdm.North.transitionLab j mu p b "return" [toString n]
  | .bridge k o => Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b k o
  | .guide .entrance =>
      Tile.Construction.Passes.Tdm.Core.modeSpell mu
          (Tile.Construction.Passes.Tdm.Core.guidePortSpell j p .entrance)
  | .guide (.edge k) =>
      Tile.Construction.Passes.Tdm.Core.modeSpell mu
          (Tile.Construction.Passes.Tdm.Core.guidePortSpell j p (.edge k))
  | .guide .fork =>
      Tile.Construction.Passes.Tdm.Core.modeSpell mu
          (Tile.Construction.Passes.Tdm.Core.guidePortSpell j p .fork)
  | .reset => Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling j mu p
  | .shear _ _ => ""
  | .missing => ""

def tdmSpell (j : Pass) (mu p b : Bool) : LL → String
  | .shear l k => Tile.Construction.Family.F0Tdm.shearSpelling (tdmSpell j mu p b l) k
  | .missing => "<missing-crossing>"
  | l => tdmBase j mu p b l

private theorem tdm_reader (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.reader j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.readerN b).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases b <;>
    simp [Tile.Construction.Passes.Tdm.North.reader, Tile.Construction.Passes.Tdn.StructJ.readerN,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N,
      Tile.Construction.Passes.Tdn.StructJ.relabel_tile3N, tdmSpell, tdmBase,
      Tile.Construction.Passes.Tdm.North.sa] <;> rfl

private theorem tdm_store (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.store j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.storeN p b).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdm.North.store, Tile.Construction.Passes.Tdn.StructJ.storeN,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N,
      tdmSpell, tdmBase, Tile.Construction.Passes.Tdm.North.sa,
      Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell, Function.comp_def] <;> rfl

private theorem tdm_returning (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.returning j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.returningN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [Tile.Construction.Passes.Tdm.North.returning,
      Tile.Construction.Passes.Tdn.StructJ.returningN, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, Tile.Construction.Passes.Lift.Lift1J.relabelMove, Prod.mk.injEq,
      true_and]
  simp only [Tile.Construction.Passes.Tdm.North.returnTile,
      Tile.Construction.Passes.Tdn.StructJ.returnTileN,
    Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N]
  congr 1
  split_ifs <;> rfl

private theorem tdm_loTail (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.loTail j mu p =
      (Tile.Construction.Passes.Tdn.StructJ.loTailN p).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdm.North.loTail, Tile.Construction.Passes.Tdn.StructJ.loTailN,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N,
      tdmSpell, tdmBase] <;> rfl

private theorem tdm_raw (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.rawNative j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.rawNativeN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [Tile.Construction.Passes.Tdm.North.rawNative, Tile.Construction.Passes.Tdn.StructJ.rawNativeN,
    tdm_reader j mu p b, tdm_store j mu p b, tdm_returning j mu p b, tdm_loTail j mu p b]
  simp only [List.map_append]

private theorem tdm_patch (j : Pass) (mu p b : Bool)
    (q : Position 3) (t : PhysicalTile 3 LL) :
    Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q
      (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) =
    Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
        (Tile.Construction.Passes.Tdn.StructJ.patchLo3N q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3 Tile.Construction.Passes.Tdn.StructJ.patchLo3N
  split_ifs
  · rw [Tile.Construction.Passes.Tdn.StructJ.relabel_setFace,
      Tile.Construction.Passes.Tdn.StructJ.relabel_setFace]
    rfl
  · rfl

private theorem tdm_withFace_bridge (j : Pass) (mu p b : Bool)
    (t : PhysicalTile 3 LL) (d : Direction 3)
    (k : Fin 2) (o : Bool) :
    Tile.Construction.Family.F0Tdm.withFace
      (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) d
      (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b k o)) =
    Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
      (Tile.Construction.Passes.Lift.Lift1J.setFaceL t d (some (.bridge k o))) := by
  rw [Tile.Construction.Passes.Tdn.StructJ.relabel_setFace]
  rfl

private def nativePatchN (p b : Bool) (q : Position 3) (t : PhysicalTile 3 LL) :
    PhysicalTile 3 LL :=
  let y := Tile.Construction.Passes.Tdm.North.sourceStoreY b
  let x0 := Tile.Construction.Passes.Tdm.North.storeX p
  let x1 : Int := if p then 5 else 3
  if q = pos x0 (y-1) 2 then Tile.Construction.Passes.Lift.Lift1J.setFaceL t yp
                              (some (.bridge 0 false))
  else if q = pos x0 y 2 then Tile.Construction.Passes.Lift.Lift1J.setFaceL t ym
                                  (some (.bridge 0 true))
  else if q = pos x1 y 3 then Tile.Construction.Passes.Lift.Lift1J.setFaceL t ym
                                  (some (.bridge 1 false))
  else if q = pos x1 (y-1) 3 then Tile.Construction.Passes.Lift.Lift1J.setFaceL t yp
                                      (some (.bridge 1 true))
  else t

private theorem tdm_nativePatch (j : Pass) (mu p b : Bool)
    (q : Position 3) (t : PhysicalTile 3 LL) :
    (let y := Tile.Construction.Passes.Tdm.North.sourceStoreY b
     let x0 := Tile.Construction.Passes.Tdm.North.storeX p
     let x1 : Int := if p then 5 else 3
     if q = pos x0 (y-1) 2 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) yp
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 false))
     else if q = pos x0 y 2 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) ym
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 true))
     else if q = pos x1 y 3 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) ym
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 false))
     else if q = pos x1 (y-1) 3 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) yp
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 true))
     else Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t)=
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) (nativePatchN p b q t) := by
  dsimp only [nativePatchN]
  split_ifs <;> simp only [tdm_withFace_bridge]

private theorem tdm_native (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.nativeStation j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.nativeStationN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [Tile.Construction.Passes.Tdm.North.nativeStation, tdm_raw,
    Tile.Construction.Passes.Tdn.StructJ.nativeStationN, List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  let patched :=
    if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b-1) 2 then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) yp
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 false))
    else if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
            (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2 then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) ym
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 true))
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3 then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) ym
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 false))
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b-1) 3
            then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) yp
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 true))
    else Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t
  have hp : patched=Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
      (nativePatchN p b q t) :=
    tdm_nativePatch j mu p b q t
  change
    (if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2 then
      [Tile.Construction.Passes.Tdm.North.bridge0 j mu p b,
        (Tile.Construction.Passes.Tdm.North.northShift
            (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q patched)]
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3 then
      [(Tile.Construction.Passes.Tdm.North.northShift
          (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q patched),
              Tile.Construction.Passes.Tdm.North.bridge1 j mu p b]
    else [(Tile.Construction.Passes.Tdm.North.northShift
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
      Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q patched)])=
    (if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2 then
      [Tile.Construction.Passes.Tdn.StructJ.bridge0N p b,
        (Tile.Construction.Passes.Tdm.North.northShift
            (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdn.StructJ.patchLo3N q (nativePatchN p b q t))]
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3 then
      [(Tile.Construction.Passes.Tdm.North.northShift
          (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdn.StructJ.patchLo3N q (nativePatchN p b q t)),
              Tile.Construction.Passes.Tdn.StructJ.bridge1N p b]
    else [(Tile.Construction.Passes.Tdm.North.northShift
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
      Tile.Construction.Passes.Tdn.StructJ.patchLo3N q (nativePatchN p b q t))]).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b))
  simp_rw [hp,tdm_patch j mu p b q (nativePatchN p b q t)]
  by_cases h0 : q=pos (Tile.Construction.Passes.Tdm.North.storeX p)
      (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2
  · simp only [if_pos h0,List.map_cons,List.map_nil,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
      Tile.Construction.Passes.Tdm.North.bridge0,Tile.Construction.Passes.Tdn.StructJ.bridge0N,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N] <;> rfl
  · by_cases h1 : q=pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3
    · simp only [if_neg h0,if_pos h1,List.map_cons,List.map_nil,
        Tile.Construction.Passes.Lift.Lift1J.relabelMove,
        Tile.Construction.Passes.Tdm.North.bridge1,Tile.Construction.Passes.Tdn.StructJ.bridge1N,
            Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N] <;> rfl
    · simp only [if_neg h0,if_neg h1,List.map_cons,List.map_nil,
        Tile.Construction.Passes.Lift.Lift1J.relabelMove] <;> rfl

private theorem tdm_outer (j : Pass) (mu p b : Bool) (m : MoveL) :
    Tile.Construction.Passes.Tdm.StationShear.outerBaseMove j mu p b
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b) m) =
    Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)
      (Tile.Construction.Passes.Tdn.StructJ.outerBaseMoveN p b m) := by
  obtain ⟨q, t⟩ := m
  apply Prod.ext
  · rfl
  · change
      (if q = Tile.Construction.Passes.Tdm.StationShear.northBefore p then
        Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
            (tdmSpell j mu p b) t) yp
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.northCrossed j mu p b) 0))
      else if q = Tile.Construction.Passes.Tdm.StationShear.northAfter p then
        Tile.Construction.Family.F0Tdm.withFace
          (Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
              (tdmSpell j mu p b) t) ym none) zp
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.northCrossed j mu p b) 7))
      else if q = Tile.Construction.Passes.Tdm.StationShear.returnBefore p then
        Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
            (tdmSpell j mu p b) t) ym
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.returnCrossed j mu p b) 0))
      else if q = Tile.Construction.Passes.Tdm.StationShear.returnAfter p then
        Tile.Construction.Family.F0Tdm.withFace
          (Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
              (tdmSpell j mu p b) t) yp none) zm
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.returnCrossed j mu p b) 7))
      else Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t)=
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
        (if q = Tile.Construction.Passes.Tdm.StationShear.northBefore p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL t yp
              (some (.shear (Tile.Construction.Passes.Tdn.StructJ.northCrossedN b) 0))
        else if q = Tile.Construction.Passes.Tdm.StationShear.northAfter p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL
              (Tile.Construction.Passes.Lift.Lift1J.setFaceL t ym none) zp
            (some (.shear (Tile.Construction.Passes.Tdn.StructJ.northCrossedN b) 7))
        else if q = Tile.Construction.Passes.Tdm.StationShear.returnBefore p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL t ym
              (some (.shear (Tile.Construction.Passes.Tdn.StructJ.returnCrossedN p b) 0))
        else if q = Tile.Construction.Passes.Tdm.StationShear.returnAfter p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL
              (Tile.Construction.Passes.Lift.Lift1J.setFaceL t yp none) zm
            (some (.shear (Tile.Construction.Passes.Tdn.StructJ.returnCrossedN p b) 7))
        else t)
    split_ifs <;> try simp only [Tile.Construction.Passes.Tdn.StructJ.relabel_setFace]
    all_goals rfl

private def asTdnCrossing : Tile.Construction.Passes.Tdm.StationShear.Crossing →
    Tile.Construction.Passes.Tdn.Station.Crossing
  | .north => .north
  | .returning => .returning

private theorem tdm_bridgeTile (j : Pass) (mu p b : Bool)
    (cross : Tile.Construction.Passes.Tdm.StationShear.Crossing) (k : Fin 7) :
    Tile.Construction.Passes.Tdm.StationShear.bridgeTile j mu p b cross k =
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
        (Tile.Construction.Passes.Tdn.StructJ.bridgeTileN p b (asTdnCrossing cross) k) := by
  cases cross <;>
    simp only [asTdnCrossing, Tile.Construction.Passes.Tdm.StationShear.bridgeTile,
      Tile.Construction.Passes.Tdm.StationShear.crossed,
          Tile.Construction.Passes.Tdn.StructJ.bridgeTileN] <;>
    split_ifs <;>
    simp only [Tile.Construction.Passes.Tdn.StructJ.shearBridgeTileN,
      Tile.Construction.Family.F0Tdm.shearBridgeTile,
      Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N] <;> rfl

private def ordered (j : Pass) (mu p b : Bool) :
    List Tile.Construction.Passes.Tdm.North.Move :=
  (Tile.Construction.Passes.Tdm.North.nativeStation j mu p b).flatMap fun m =>
    let moved := Tile.Construction.Passes.Tdm.StationShear.outerBaseMove j mu p b m
    if m.1 = Tile.Construction.Passes.Tdm.StationShear.northAfter p then
      Tile.Construction.Passes.Out.OutgoingSource.tdmNorthBridge j mu p b ++ [moved]
    else if m.1 = Tile.Construction.Passes.Tdm.StationShear.returnAfter p then
      Tile.Construction.Passes.Out.OutgoingSource.tdmReturnBridge j mu p b ++ [moved]
    else [moved]

private theorem tdm_northBridges (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmNorthBridge j mu p b=
      (Tile.Construction.Passes.Tdn.StructJ.northBridgeMovesN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.tdmNorthBridge,
      Tile.Construction.Passes.Tdn.StructJ.northBridgeMovesN,List.map_ofFn]
  congr 1
  funext k
  exact Prod.ext rfl (tdm_bridgeTile j mu p b .north k)

private theorem tdm_returnBridges (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmReturnBridge j mu p b=
      (Tile.Construction.Passes.Tdn.StructJ.returnBridgeMovesN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.tdmReturnBridge,
      Tile.Construction.Passes.Tdn.StructJ.returnBridgeMovesN,List.map_ofFn]
  congr 1
  funext k
  exact Prod.ext rfl (tdm_bridgeTile j mu p b .returning k)

private theorem tdm_ordered (j : Pass) (mu p b : Bool) :
    ordered j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.orderedStationN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [ordered, tdm_native, Tile.Construction.Passes.Tdn.StructJ.orderedStationN,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  simp only [Function.comp_apply, tdm_outer]
  have hpos : (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b) m).1 = m.1 :=
      rfl
  rw [hpos]
  have hn : Tile.Construction.Passes.Tdn.Station.northAfter
      p=Tile.Construction.Passes.Tdm.StationShear.northAfter p := rfl
  have hr : Tile.Construction.Passes.Tdn.Station.returnAfter
      p=Tile.Construction.Passes.Tdm.StationShear.returnAfter p := rfl
  rw [hn,hr]
  split_ifs <;> simp only [tdm_northBridges j mu p b,tdm_returnBridges j mu p b,
    List.map_append,List.map_cons,List.map_nil]

private def guide (j : Pass) (mu p : Bool) : List Tile.Construction.Passes.Tdm.North.Move :=
  (List.finRange 63).map fun i =>
    (Tile.Construction.Passes.Tdm.North.point
        (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i),
     GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel (j,mu,p))
       (Tile.Construction.Passes.Tdm.GuideFamily.baseTile i))

private theorem tdm_guide (j : Pass) (mu p b : Bool) :
    guide j mu p =
      Tile.Construction.Passes.Lift.Lift1J.guidePieceL.map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [guide, Tile.Construction.Passes.Lift.Lift1J.guidePieceL, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, Tile.Construction.Passes.Lift.Lift1J.relabelMove, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext e
  simp only [GlueLift.liftTile_apply, Tile.Construction.Passes.Tdm.GuideFamily.baseTile,
    Tile.Construction.Passes.Lift.Lift1J.relabel, Tile.Construction.Passes.Lift.Lift1J.guideTileL]
  split_ifs
  · simp [Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel,
      Tile.Construction.Passes.Tdm.GuideFamily.inputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming, tdmSpell, tdmBase]
    split_ifs <;> rfl
  · simp [Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel,
      Tile.Construction.Passes.Tdm.GuideFamily.outputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.outgoing, tdmSpell, tdmBase]
    split_ifs <;> rfl
  · rfl

private theorem tdm_fork (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.ForkFamily.forkTile j mu p =
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
          Tile.Construction.Passes.Lift.Lift1J.forkTileL := by
  funext e
  simp only [Tile.Construction.Passes.Tdm.ForkFamily.forkTile,
    Tile.Construction.Passes.Tdm.ForkFamily.incomingDir_eq_xm,
    Tile.Construction.Passes.Tdm.North.tile3, Tile.Construction.Passes.Lift.Lift1J.relabel,
        Tile.Construction.Passes.Lift.Lift1J.forkTileL]
  split_ifs <;> rfl

/-- Exact full position-and-six-face identity with the ORIGINAL TDM order. -/
theorem actual_tdmStation_eq (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.stationN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  change ordered j mu p b ++ guide j mu p ++
    [(Tile.Checker.TreeStock.pos 31 1 0,
      Tile.Construction.Passes.Tdm.ForkFamily.forkTile j mu p)] = _
  rw [Tile.Construction.Passes.Tdn.StructJ.stationN, List.map_append, List.map_append,
    tdm_ordered j mu p b, tdm_guide j mu p b, tdm_fork j mu p b]
  simp [List.map_singleton, Tile.Construction.Passes.Lift.Lift1J.relabelMove]

/-! Map the checked TDN reference's positive bonds to the exact TDM labels.
The reference tag is used to prove positivity, not to identify the source
as a TDN pass. All outputs use the fixed original j, mu, p and read bit. -/
private def referenceSpell (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdn.StructJ.GLab → String
  | .rdr _ _ l => tdmSpell j mu p b l
  | .prv _ _ _ l => tdmSpell j mu p b l

private theorem referenceSpell_tag (j : Pass) (mu p b : Bool)
    (l : LL) :
    referenceSpell j mu p b
        (Tile.Construction.Passes.Tdn.StructJ.tag
          (⟨j.val, by omega⟩ : Tile.Construction.Passes.Tdn.Core.Pass) p b l) =
      tdmSpell j mu p b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

/-- Requested positive-chain leaf: arbitrary original TDM pass/mode/parity/bit. -/
theorem tdm_station_chain (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu p b : Bool) :
    Tile.Construction.Passes.Lift.PaintChain.BondChain
        (Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mu p b) := by
  let jj : Tile.Construction.Passes.Tdn.Core.Pass := ⟨j.val, by omega⟩
  let F : Tile.Construction.Passes.Lift.PaintChain.MoveMap
      Tile.Construction.Passes.Tdn.StructJ.globSys.glue :=
    Tile.Construction.Passes.Lift.PaintChain.MoveMap.relabel
        (G := Tile.Construction.Passes.Tdn.StructJ.globSys.glue)
      (referenceSpell j mu p b)
  have hroute : Tile.Construction.Passes.Lift.PaintChain.BondChain
      ((Tile.Construction.Passes.Tdn.StructJ.routeG jj p b false).map F.apply) :=
    Tile.Construction.Passes.Lift.PaintChain.goodRoute_bondChain
        Tile.Construction.Passes.Tdn.StructJ.globSys F
      (Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC)
      (Tile.Construction.Passes.Tdn.StructJ.routeG jj p b false)
      (Tile.Construction.Passes.Tdn.StructJ.good_glob
          Tile.Construction.Passes.Tdn.StructJ.allShapesN jj p b false)
  have hstation :
      (((Tile.Construction.Passes.Tdn.StructJ.entsN p b).map fun en =>
        (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
          Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Tdn.StructJ.tag jj
              p b) en.t)).map F.apply) =
        Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mu p b := by
    calc
      _ = (Tile.Construction.Passes.Tdn.StructJ.stationN p b).map
            (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
        rw [← Tile.Construction.Passes.Tdn.StructJ.entsN_map]
        simp only [List.map_map]
        apply List.map_congr_left
        intro en hen
        change (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
          GlueLift.liftTile (referenceSpell j mu p b) (Tile.Construction.Passes.Lift.Lift1J.relabel
              (Tile.Construction.Passes.Tdn.StructJ.tag jj p b) en.t))=
          (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
              Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) en.t)
        apply Prod.ext
        · rfl
        · funext e
          simp only [Tile.Construction.Passes.Lift.Lift1J.relabel,GlueLift.liftTile_apply,
              Option.map_map]
          apply congrArg (fun h : LL → String => (en.t e).map h)
          funext l
          exact referenceSpell_tag j mu p b l
      _ = Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mu p b :=
        (actual_tdmStation_eq j mu p b).symm
  have hwhole :
      Tile.Construction.Passes.Lift.PaintChain.BondChain
        (Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mu p b ++
          [F.apply (Tile.Construction.Passes.Out.BtermLiftJ.P
              (Tile.Construction.Passes.Lift.Lift1J.exitCell false),
            Tile.Construction.Passes.Tdn.StructJ.exitTile jj p b false)]) := by
    simpa only [Tile.Construction.Passes.Tdn.StructJ.routeG, List.map_append,
      List.map_singleton, hstation] using hroute
  exact Tile.Construction.Passes.Lift.PaintChain.BondChain.of_append_left
    [F.apply (Tile.Construction.Passes.Out.BtermLiftJ.P
        (Tile.Construction.Passes.Lift.Lift1J.exitCell false),
      Tile.Construction.Passes.Tdn.StructJ.exitTile jj p b false)]
    _ hwhole

#check @actual_tdmStation_eq
#print axioms actual_tdmStation_eq
#check @tdm_station_chain
#print axioms tdm_station_chain
end Tile.Construction.Passes.Tdm.StationParents
