/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Delay.StationParents
import Tile.Construction.Passes.Tdn.StructJ
import Tile.Construction.Passes.Tdn.RouteJ

/-!
# Positive source chains for the TDM and TDN parts of a delivery arm

The TDN station's existing reference GoodRoute is spelled into the exact
ordered source station. The common route grammar's existing reference
RouteOK is spelled by an arbitrary original route label map. In both cases
only the appended next-pass LU witness is removed; the complete emitted
route body, including the final gate, is retained.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.TdnParents

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Lift.PaintChain
open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove relabel_relabel)

noncomputable section

/-- The source spelling preserves the complete ordered TDN station and
its appended reference exit witness. -/
theorem tdn_routeG_source (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b final : Bool) :
    (Tile.Construction.Passes.Tdn.StructJ.routeG j p b final).map
        (relabelMove Tile.Construction.Passes.Tdn.StructJ.spellG)=
      Tile.Construction.Passes.Tdn.StructJ.srcStation j p b ++
        [(Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Lift.Lift1J.exitCell
            final),
          relabel Tile.Construction.Passes.Tdn.StructJ.spellG
              (Tile.Construction.Passes.Tdn.StructJ.exitTile j p b final))] := by
  simp only [Tile.Construction.Passes.Tdn.StructJ.routeG,List.map_append,List.map_map,
      List.map_singleton,relabelMove]
  congr 1
  rw [Tile.Construction.Passes.Tdn.StructJ.srcStation_eq,
      ←Tile.Construction.Passes.Tdn.StructJ.entsN_map]
  simp only [List.map_map]
  apply List.map_congr_left
  intro en hen
  simp only [relabelMove,relabel_relabel,Tile.Construction.Passes.Tdn.StructJ.spellG_comp_tag,
      Function.comp_apply]

/-- The exact source-native TDN station has positive internal bonds,
including both outer-shear bridges and its actual final fork. -/
theorem tdn_station_chain (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) :
    BondChain (Tile.Construction.Passes.Tdn.StructJ.srcStation j p b) := by
  have hg := goodRoute_bondChain Tile.Construction.Passes.Tdn.StructJ.globSys
      (MoveMap.relabel Tile.Construction.Passes.Tdn.StructJ.spellG)
    (Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC)
        (Tile.Construction.Passes.Tdn.StructJ.routeG j p b false)
    (Tile.Construction.Passes.Tdn.StructJ.good_glob Tile.Construction.Passes.Tdn.StructJ.allShapesN
        j p b false)
  have hm : (Tile.Construction.Passes.Tdn.StructJ.routeG j p b false).map
      (MoveMap.relabel (G := Tile.Construction.Passes.Tdn.StructJ.globSys.glue)
          Tile.Construction.Passes.Tdn.StructJ.spellG).apply=
      (Tile.Construction.Passes.Tdn.StructJ.routeG j p b false).map
          (relabelMove Tile.Construction.Passes.Tdn.StructJ.spellG) := rfl
  rw [hm,tdn_routeG_source] at hg
  exact BondChain.of_append_left _ _ hg

/-- The exact first source station tile, using the already checked
shape's first-entry identity and the full original spelling. -/
theorem tdn_station_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) :
    (Tile.Construction.Passes.Tdn.StructJ.srcStation j p b).head?=
      some (Tile.Checker.TreeStock.pos (-1) 1 1,
        relabel (Tile.Construction.Passes.Tdn.StructJ.spellN j p b)
            (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu)) := by
  obtain ⟨en,hh,hp,ht⟩ := (Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).head
  rw [Tile.Construction.Passes.Tdn.StructJ.srcStation_eq,
      ←Tile.Construction.Passes.Tdn.StructJ.entsN_map]
  simp only [List.map_map,List.head?_map]
  rw [hh]
  simp only [Option.map_some,Function.comp_apply,relabelMove,hp,ht]
  rfl

/-- The exact source station's final full tile is its installed fork. -/
theorem tdn_station_last (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) :
    (Tile.Construction.Passes.Tdn.StructJ.srcStation j p b).getLast?=
      some (Tile.Checker.TreeStock.pos 31 1 0,Tile.Construction.Passes.Tdn.GuideFork.forkTile j
          p) := by
  simp only [Tile.Construction.Passes.Tdn.StructJ.srcStation,List.getLast?_append,
      List.getLast?_singleton,Option.some_or]

/-- The next station's actual complete first tile has the same original
LO input for either next read bit. -/
theorem tdn_station_head_input (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) :
    (relabel (Tile.Construction.Passes.Tdn.StructJ.spellN j p b)
        (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))
      Tile.Checker.TreeStock.zm=some (Tile.Construction.Passes.Tdn.Core.lo j p 3) := rfl

/-- Pointwise tile spelling commutes with the whole structural return
grammar, including its original reversed segment order. -/
theorem routeM_map {L : Type} [DecidableEq L] {K : Type} [DecidableEq K]
    (M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR → PhysicalTile 3 L) (g : L → K)
        (n : Nat) :
    (Tile.Construction.Passes.Tdn.RouteJ.routeM M n).map (relabelMove g)=
      Tile.Construction.Passes.Tdn.RouteJ.routeM (fun t => relabel g (M t)) n := by
  simp only [Tile.Construction.Passes.Tdn.RouteJ.routeM,Tile.Construction.Passes.Tdn.RouteJ.headM,
      Tile.Construction.Passes.Tdn.RouteJ.segG,
    List.map_append,List.map_flatMap,List.map_map,Function.comp_def,
        Tile.Construction.Passes.Tdn.RouteJ.mvS,relabelMove]
  rfl

/-- The complete emitted shared return body has positive bonds under any
original source spelling. Only the reference next-pass LU is discarded. -/
theorem routeBody_chain (g : Tile.Construction.Passes.Lift.Lift1RouteJ.LR → String) (n : Nat)
    (hn : 1 ≤ n) :
    BondChain (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile g) n) := by
  let tag := Tile.Construction.Passes.Tdn.RouteJ.tagR (0 : Tile.Construction.Passes.Tdn.Core.Pass)
      false
  let spell : Tile.Construction.Passes.Tdn.RouteJ.GR → String := fun x => g x.2.2
  have hr := Tile.Construction.Passes.Tdn.RouteJ.routeOK_routeRef
      (0 : Tile.Construction.Passes.Tdn.Core.Pass) false n hn
  have hc := Tile.Construction.Passes.Delay.StationParents.routeOK_bondChain
      Tile.Construction.Passes.Tdn.RouteJ.routeSys
    (canonicalIndex Tile.Construction.Passes.Tdn.RouteJ.routeSys.tileSet)
    (canonicalIndex_checkB Tile.Construction.Passes.Tdn.RouteJ.routeSys.tileSet)
    (MoveMap.relabel (G := Tile.Construction.Passes.Tdn.RouteJ.routeSys.glue) spell) _ _ hr
  have hm :
      ((Tile.Construction.Passes.Tdn.RouteJ.routeM (fun t => relabel tag t) n).map
        (MoveMap.relabel (G := Tile.Construction.Passes.Tdn.RouteJ.routeSys.glue) spell).apply)=
      Tile.Construction.Passes.Tdn.RouteJ.routeM (GlueLift.liftTile g) n := by
    change (Tile.Construction.Passes.Tdn.RouteJ.routeM (fun t => relabel tag t) n).map
        (relabelMove spell)=_
    rw [routeM_map]
    apply congrArg (fun M => Tile.Construction.Passes.Tdn.RouteJ.routeM M n)
    funext t
    rw [relabel_relabel]
    rfl
  change BondChain ((Tile.Construction.Passes.Tdn.RouteJ.routeM (fun t => relabel tag t) n).map
    (MoveMap.relabel (G := Tile.Construction.Passes.Tdn.RouteJ.routeSys.glue) spell).apply) at hc
  rw [hm,Tile.Construction.Passes.Tdn.RouteJ.routeM_split] at hc
  exact BondChain.of_append_left _ _ hc

/-- The original return body starts at the reset-tail entry, with its
complete spelled tile; the remaining route stays opaque. -/
theorem routeBody_head (g : Tile.Construction.Passes.Lift.Lift1RouteJ.LR → String) (n : Nat) :
    (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile g) n).head?=
      some (Tile.Construction.Passes.Out.BtermLiftJ.P ((31,2,
          0)+Tile.Construction.Passes.Tdn.RouteJ.sh32 ((n:ℤ)-1)),
        GlueLift.liftTile g (Tile.Construction.Passes.Tdn.RouteJ.headE
            Tile.Construction.Passes.Tdn.RouteJ.eT).t) := by
  unfold Tile.Construction.Passes.Tdn.RouteJ.routeBody
  rw [Tile.Construction.Passes.Tdn.RouteJ.map_cons_head _ _
      Tile.Construction.Passes.Tdn.RouteJ.eT_ne]
  simp only [List.head?_cons,Tile.Construction.Passes.Tdn.RouteJ.mvS,
      Tile.Construction.Passes.Tdn.RouteJ.headE_eT]

/-- The single entry tile's reset input is retained by arbitrary source
spelling, without inspecting any other route tile. -/
theorem routeBody_head_input (g : Tile.Construction.Passes.Lift.Lift1RouteJ.LR → String) :
    (GlueLift.liftTile g (Tile.Construction.Passes.Tdn.RouteJ.headE
        Tile.Construction.Passes.Tdn.RouteJ.eT).t) Tile.Checker.TreeStock.ym=
      some (g .resetStart) := rfl

/-- The actual TDN return, retaining its final gate even on pass eleven. -/
theorem tdn_route_chain (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) (n : Nat)
    (hn : 1 ≤ n) :
    BondChain (Tile.Construction.Passes.Tdn.RouteJ.routeBody
        (GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT j p)) n) :=
  routeBody_chain _ n hn

/-- The actual TDM return uses its original mode and parity spelling. -/
theorem tdm_route_chain (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p : Bool) (n : Nat)
    (hn : 1 ≤ n) :
    BondChain (Tile.Construction.Passes.Tdn.RouteJ.routeBody
      (GlueLift.liftTile (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mode p)) n) :=
  routeBody_chain _ n hn

#check @tdn_station_chain
#print axioms tdn_station_chain
#print axioms tdn_station_head
#print axioms routeBody_chain
#print axioms tdn_route_chain
#print axioms tdm_route_chain
end
end Tile.Construction.Passes.Tdm.TdnParents
