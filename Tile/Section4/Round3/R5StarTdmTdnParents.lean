/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarDelayStationParents
import Tile.Section4.Round3.R5TdnStructJ
import Tile.Section4.Round3.R5TdnRouteJ

/-!
# Positive source chains for the TDM and TDN parts of a delivery arm

The TDN station's existing reference GoodRoute is spelled into the exact
ordered source station. The common route grammar's existing reference
RouteOK is spelled by an arbitrary original route label map. In both cases
only the appended next-pass LU witness is removed; the complete emitted
route body, including the final gate, is retained.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTdmTdnParents

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open G10PaintChain
open R5Lift1J (relabel relabelMove relabel_relabel)

noncomputable section

/-- The source spelling preserves the complete ordered TDN station and
its appended reference exit witness. -/
theorem tdn_routeG_source (j : TdnStructuralCore.Pass) (p b final : Bool) :
    (R5TdnStructJ.routeG j p b final).map (relabelMove R5TdnStructJ.spellG)=
      R5TdnStructJ.srcStation j p b ++
        [(R5OutBtermLiftJ.P (R5Lift1J.exitCell final),
          relabel R5TdnStructJ.spellG (R5TdnStructJ.exitTile j p b final))] := by
  simp only [R5TdnStructJ.routeG,List.map_append,List.map_map,List.map_singleton,relabelMove]
  congr 1
  rw [R5TdnStructJ.srcStation_eq,←R5TdnStructJ.entsN_map]
  simp only [List.map_map]
  apply List.map_congr_left
  intro en hen
  simp only [relabelMove,relabel_relabel,R5TdnStructJ.spellG_comp_tag,Function.comp_apply]

/-- The exact source-native TDN station has positive internal bonds,
including both outer-shear bridges and its actual final fork. -/
theorem tdn_station_chain (j : TdnStructuralCore.Pass) (p b : Bool) :
    BondChain (R5TdnStructJ.srcStation j p b) := by
  have hg := goodRoute_bondChain R5TdnStructJ.globSys (MoveMap.relabel R5TdnStructJ.spellG)
    (R5OutBtermLiftJ.P R5Lift1J.parentC) (R5TdnStructJ.routeG j p b false)
    (R5TdnStructJ.good_glob R5TdnStructJ.allShapesN j p b false)
  have hm : (R5TdnStructJ.routeG j p b false).map
      (MoveMap.relabel (G := R5TdnStructJ.globSys.glue) R5TdnStructJ.spellG).apply=
      (R5TdnStructJ.routeG j p b false).map (relabelMove R5TdnStructJ.spellG) := rfl
  rw [hm,tdn_routeG_source] at hg
  exact BondChain.of_append_left _ _ hg

/-- The exact first source station tile, using the already checked
shape's first-entry identity and the full original spelling. -/
theorem tdn_station_head (j : TdnStructuralCore.Pass) (p b : Bool) :
    (R5TdnStructJ.srcStation j p b).head?=
      some (Tile.Checker.TreeStock.pos (-1) 1 1,
        relabel (R5TdnStructJ.spellN j p b) (R5Lift1J.readerTileL false .lu)) := by
  obtain ⟨en,hh,hp,ht⟩ := (R5TdnStructJ.allShapesN p b).head
  rw [R5TdnStructJ.srcStation_eq,←R5TdnStructJ.entsN_map]
  simp only [List.map_map,List.head?_map]
  rw [hh]
  simp only [Option.map_some,Function.comp_apply,relabelMove,hp,ht]
  rfl

/-- The exact source station's final full tile is its installed fork. -/
theorem tdn_station_last (j : TdnStructuralCore.Pass) (p b : Bool) :
    (R5TdnStructJ.srcStation j p b).getLast?=
      some (Tile.Checker.TreeStock.pos 31 1 0,TdnStructuralGuideFork.forkTile j p) := by
  simp only [R5TdnStructJ.srcStation,List.getLast?_append,List.getLast?_singleton,Option.some_or]

/-- The next station's actual complete first tile has the same original
LO input for either next read bit. -/
theorem tdn_station_head_input (j : TdnStructuralCore.Pass) (p b : Bool) :
    (relabel (R5TdnStructJ.spellN j p b) (R5Lift1J.readerTileL false .lu))
      Tile.Checker.TreeStock.zm=some (TdnStructuralCore.lo j p 3) := rfl

/-- Pointwise tile spelling commutes with the whole structural return
grammar, including its original reversed segment order. -/
theorem routeM_map {L : Type} [DecidableEq L] {K : Type} [DecidableEq K]
    (M : PhysicalTile 3 R5Lift1RouteJ.LR → PhysicalTile 3 L) (g : L → K) (n : Nat) :
    (R5TdnRouteJ.routeM M n).map (relabelMove g)=
      R5TdnRouteJ.routeM (fun t => relabel g (M t)) n := by
  simp only [R5TdnRouteJ.routeM,R5TdnRouteJ.headM,R5TdnRouteJ.segG,
    List.map_append,List.map_flatMap,List.map_map,Function.comp_def,R5TdnRouteJ.mvS,relabelMove]
  rfl

/-- The complete emitted shared return body has positive bonds under any
original source spelling. Only the reference next-pass LU is discarded. -/
theorem routeBody_chain (g : R5Lift1RouteJ.LR → String) (n : Nat) (hn : 1 ≤ n) :
    BondChain (R5TdnRouteJ.routeBody (GlueLift.liftTile g) n) := by
  let tag := R5TdnRouteJ.tagR (0 : TdnStructuralCore.Pass) false
  let spell : R5TdnRouteJ.GR → String := fun x => g x.2.2
  have hr := R5TdnRouteJ.routeOK_routeRef (0 : TdnStructuralCore.Pass) false n hn
  have hc := R5StarDelayStationParents.routeOK_bondChain R5TdnRouteJ.routeSys
    (canonicalIndex R5TdnRouteJ.routeSys.tileSet)
    (canonicalIndex_checkB R5TdnRouteJ.routeSys.tileSet)
    (MoveMap.relabel (G := R5TdnRouteJ.routeSys.glue) spell) _ _ hr
  have hm :
      ((R5TdnRouteJ.routeM (fun t => relabel tag t) n).map
        (MoveMap.relabel (G := R5TdnRouteJ.routeSys.glue) spell).apply)=
      R5TdnRouteJ.routeM (GlueLift.liftTile g) n := by
    change (R5TdnRouteJ.routeM (fun t => relabel tag t) n).map (relabelMove spell)=_
    rw [routeM_map]
    apply congrArg (fun M => R5TdnRouteJ.routeM M n)
    funext t
    rw [relabel_relabel]
    rfl
  change BondChain ((R5TdnRouteJ.routeM (fun t => relabel tag t) n).map
    (MoveMap.relabel (G := R5TdnRouteJ.routeSys.glue) spell).apply) at hc
  rw [hm,R5TdnRouteJ.routeM_split] at hc
  exact BondChain.of_append_left _ _ hc

/-- The original return body starts at the reset-tail entry, with its
complete spelled tile; the remaining route stays opaque. -/
theorem routeBody_head (g : R5Lift1RouteJ.LR → String) (n : Nat) :
    (R5TdnRouteJ.routeBody (GlueLift.liftTile g) n).head?=
      some (R5OutBtermLiftJ.P ((31,2,0)+R5TdnRouteJ.sh32 ((n:ℤ)-1)),
        GlueLift.liftTile g (R5TdnRouteJ.headE R5TdnRouteJ.eT).t) := by
  unfold R5TdnRouteJ.routeBody
  rw [R5TdnRouteJ.map_cons_head _ _ R5TdnRouteJ.eT_ne]
  simp only [List.head?_cons,R5TdnRouteJ.mvS,R5TdnRouteJ.headE_eT]

/-- The single entry tile's reset input is retained by arbitrary source
spelling, without inspecting any other route tile. -/
theorem routeBody_head_input (g : R5Lift1RouteJ.LR → String) :
    (GlueLift.liftTile g (R5TdnRouteJ.headE R5TdnRouteJ.eT).t) Tile.Checker.TreeStock.ym=
      some (g .resetStart) := rfl

/-- The actual TDN return, retaining its final gate even on pass eleven. -/
theorem tdn_route_chain (j : TdnStructuralCore.Pass) (p : Bool) (n : Nat) (hn : 1 ≤ n) :
    BondChain (R5TdnRouteJ.routeBody (GlueLift.liftTile (R5TdnRouteJ.spellT j p)) n) :=
  routeBody_chain _ n hn

/-- The actual TDM return uses its original mode and parity spelling. -/
theorem tdm_route_chain (j : TdmStructuralCore.Pass) (mode p : Bool) (n : Nat) (hn : 1 ≤ n) :
    BondChain (R5TdnRouteJ.routeBody
      (GlueLift.liftTile (R5StarOutgoingSource.tdmRouteSpell j mode p)) n) :=
  routeBody_chain _ n hn

#check @tdn_station_chain
#print axioms tdn_station_chain
#print axioms tdn_station_head
#print axioms routeBody_chain
#print axioms tdn_route_chain
#print axioms tdm_route_chain
end
end Tile.Section4.Round3.R5StarTdmTdnParents
