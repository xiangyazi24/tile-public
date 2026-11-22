/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.DepositRepairFibres
public import Tile.Construction.Platform.TileNumbering

@[expose] public section


/-! Actual positive bonds of the repaired deposit path. The inventory is
`starInventory`; the glue physics is the existing unit-strength R5 physics.
Source controls and all normalized frame tags remain attached to the
station, continuing-tail, and final TRAVEL handoffs. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.DepositRepairContacts
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositProbeTailBoundary
open Tile.Construction.Passes.Delay.DepositRepairStock
open Tile.Construction.Passes.Delay.DepositRepairInternal
open Tile.Construction.Passes.Delay.DepositFBoundary
open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward)
open Tile.Construction.Passes.Delay.StructuralRoutePrefix (point prior)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam E N
    starInventory
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- Equal nonblank faces form a unit bond under the installed R5 physics. -/
theorem unit_bond_of_faces (u v : PhysicalTile 3 String) (e : Direction 3) (g : String)
    (hu : u e = some g) (hv : v e.opposite = some g) :
    bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e = 1 := by
  change Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) = 1
  rw [hu,hv,GluePhysics.bond_same]
  rfl

theorem newTile_mem_star (a : Params) (j : Fin 4) (i : Fin (newPoints a).length) :
    newTile a j i ∈ starInventory.stock :=
  (mem_star_iff _).mpr (Or.inr ((mem_N_iff _).mpr ⟨a,j,i,rfl⟩))

/-- Every actual internal adjacent pair has both installed physical types
and a unit bond along its exact rotated outgoing face. -/
theorem internal_contact (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (hi : i.val+1 < (newPoints a).length) :
    newTile a j i ∈ starInventory.stock ∧
    newTile a j ⟨i.val+1,hi⟩ ∈ starInventory.stock ∧
    bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (newTile a j i)
      (newTile a j ⟨i.val+1,hi⟩)
      ((Tile.Construction.Family.FrameAction.standard String).rotDir j (internalOut a i hi)) =
          1 := by
  refine ⟨newTile_mem_star a j i,newTile_mem_star a j ⟨i.val+1,hi⟩,?_⟩
  exact unit_bond_of_faces _ _ _ _
    (newTile_internal_out a j i hi) (newTile_successor_input a j i hi)

def lastIndex (a : Params) : Fin (newPoints a).length :=
  ⟨(newPoints a).length-1,by
    obtain ⟨rest,hr⟩ := newPoints_start a
    simp only [hr,List.length_cons] at *
    omega⟩

/-- The final two source points determine the incoming face without
searching a rendered path. -/
theorem last_geometry (a : Params) (pre : List Pt) (u v : Pt)
    (hx : newPoints a = pre ++ [u,v]) :
    point (newPoints a) (lastIndex a) = v ∧
    prior (newPoints a) Tile.Construction.Passes.Delay.DepositRepairGeometry.producer
        (lastIndex a) = u := by
  have hlen : (newPoints a).length = pre.length+2 := by simp [hx]
  have hi : (lastIndex a).val = pre.length+1 := by dsimp [lastIndex]; omega
  constructor
  · simp [point,hx,hi,List.getElem_append]
  · simp [prior,point,hx,hi,List.getElem_append]

/-- The final declared boundary output survives the serial input priority. -/
theorem newTile_last_output (a : Params) (j : Fin 4) (d : Direction 3)
    (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l))
    (hne : newInputFace a (lastIndex a) ≠ d) :
    newTile a j (lastIndex a) ((Tile.Construction.Family.FrameAction.standard String).rotDir j d) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  have hlast : ¬ (lastIndex a).val+1 < (newPoints a).length := by
    dsimp [lastIndex]
    omega
  have hraw : newTaggedTile a (lastIndex a) d =
      some (Tile.Construction.Family.F0DelayTagged.taggedSpell l) := by
    simp only [newTaggedTile,serialPort,if_neg hne.symm,newOutput,dif_neg hlast,
      hf,Option.map_some,ite_true]
  rw [newTile,renderTile_face]
  simp only [Equiv.symm_apply_apply,hraw,Option.map_some]
  rfl

theorem continuing_last_geometry (a : Params) (ph : Nat) (bit first : Bool)
    (hk : key a = .deposit ph bit first false) :
    point (newPoints a) (lastIndex a) = (32,8,5) ∧
    newInputFace a (lastIndex a) ≠ xm := by
  obtain ⟨pre,hpre⟩ := Tile.Construction.Passes.Delay.DepositRepairGeometry.continuing_suffix ph bit
      first
  have hx : newPoints a = pre ++ [(32,7,5),(32,8,5)] := by
    simpa only [newPoints,hk] using hpre
  obtain ⟨hh,hp⟩ := last_geometry a pre _ _ hx
  refine ⟨hh,?_⟩
  rw [newInputFace,hh,hp]
  exact Tile.Construction.Passes.Delay.DepositRepairGeometry.continuing_boundary_faces_distinct

theorem final_last_geometry (a : Params) (ph : Nat)
    (hk : key a = .deposit ph true false true) :
    point (newPoints a) (lastIndex a) =
        (45,Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4,0) ∧
    newInputFace a (lastIndex a) ≠ zp := by
  obtain ⟨pre,hpre⟩ := Tile.Construction.Passes.Delay.DepositRepairGeometry.final_suffix ph
  have hx : newPoints a = pre ++
      [(45,Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4,-1),
       (45,Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4,0)] := by
    simpa only [newPoints,hk] using hpre
  obtain ⟨hh,hp⟩ := last_geometry a pre _ _ hx
  refine ⟨hh,?_⟩
  rw [newInputFace,hh,hp]
  exact Tile.Construction.Passes.Delay.DepositRepairGeometry.final_boundary_faces_distinct ph

/-- This parameter is the actual state produced by the source transition. -/
def nextParams (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (ph : Nat) (bit first final : Bool)
    (hk : keyOf (delta s b).2 = .deposit ph bit first final) : Params :=
  (μ,p,⟨(delta s b).2,ph,bit,first,final,hk⟩)

theorem station_fork_mem (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    Tile.Construction.Passes.Delay.Station.forkTile μ p s b ∈
        Tile.Construction.Passes.Delay.Inventory.delayFamily.stock := by
  apply (Tile.Construction.Passes.Delay.Inventory.mem_delayFamily_stock_iff _).mpr
  left
  apply (Tile.Construction.Passes.Delay.Station.mem_stationFamily_stock_iff _).mpr
  refine ⟨μ,p,s,b,pos 31 1 0,?_⟩
  unfold Tile.Construction.Passes.Delay.Station.stationPiece
  exact List.mem_append_right _ (by simp)

theorem station_fork_face (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (hlive : (keyOf (delta s b).2).live = true) (j : Fin 4) :
    dlyRenderedTile j (Tile.Construction.Passes.Delay.Station.forkTile μ p s b)
      ((Tile.Construction.Family.FrameAction.standard String).rotDir j yp) =
      some (framedQuery (.reset μ p (.live (keyOf (delta s b).2))) j) := by
  rw [dlyRenderedTile_face]
  simp only [Equiv.symm_apply_apply]
  have hf : Tile.Construction.Passes.Delay.Station.forkTile μ p s b yp =
      some (.resetStart μ p (.live (keyOf (delta s b).2))) := by
    simp [Tile.Construction.Passes.Delay.Station.forkTile,
        Tile.Construction.Passes.Delay.StructuralRouteEntry.resetToken_live _ hlive,
      yp,xm,zp]
  rw [hf,Option.map_some,Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset]
  rfl

theorem station_fork_survives (μ : Mode) (p : Parity) (s : DState) (b : Bool) (j : Fin 4) :
    dlyRenderedTile j (Tile.Construction.Passes.Delay.Station.forkTile μ p s b) ∉ E := by
  apply dlyRendered_not_E
  intro e ν q ph bit first final n h
  simp only [Tile.Construction.Passes.Delay.Station.forkTile] at h
  split_ifs at h <;> cases h

/-- The source decision fork is actually retained by physical membership,
rather than postulated as an arbitrary reset-label producer. -/
theorem station_fork_mem_star (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (hlive : (keyOf (delta s b).2).live = true) (j : Fin 4) :
    dlyRenderedTile j (Tile.Construction.Passes.Delay.Station.forkTile μ p s b) ∈
        starInventory.stock := by
  apply (mem_star_iff _).mpr
  left
  refine ⟨?_,station_fork_survives μ p s b j⟩
  have hm : dlyRenderedTile j (Tile.Construction.Passes.Delay.Station.forkTile μ p s b) ∈
      (dlyComponent j).fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir j yp)
        (some (framedQuery (.reset μ p (.live (keyOf (delta s b).2))) j)) := by
    apply Tile.Construction.Family.Family.mem_fibre.mpr
    exact ⟨(dlyComponent_mem _ _).mpr ⟨_,station_fork_mem μ p s b,rfl⟩,
      station_fork_face μ p s b hlive j⟩
  rw [← Tile.Construction.Passes.Delay.DepositOldBoundary.U5_query_fibre] at hm
  exact (Tile.Construction.Family.Inventory.mem_fibre
      (I := Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam)).mp hm |>.1

/-- The actual transition's reset fork binds the first repaired tile. -/
theorem reset_contact (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (ph : Nat) (bit first final : Bool)
    (hk : keyOf (delta s b).2 = .deposit ph bit first final) (j : Fin 4) :
    let a := nextParams μ p s b ph bit first final hk
    dlyRenderedTile j (Tile.Construction.Passes.Delay.Station.forkTile μ p s b) ∈
        starInventory.stock ∧
    newTile a j (firstIndex a) ∈ starInventory.stock ∧
    bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (dlyRenderedTile j (Tile.Construction.Passes.Delay.Station.forkTile μ p s b))
      (newTile a j (firstIndex a)) ((Tile.Construction.Family.FrameAction.standard String).rotDir j
          yp) = 1 := by
  dsimp only
  let a := nextParams μ p s b ph bit first final hk
  have hlive : (keyOf (delta s b).2).live = true := by simp only [hk,DKey.live]
  refine ⟨station_fork_mem_star μ p s b hlive j,newTile_mem_star a j _,?_⟩
  apply unit_bond_of_faces _ _ _ _ (station_fork_face μ p s b hlive j)
  rw [← frame_opposite]
  exact newTile_first_input a j

/-- A continuing deposit emits its old tail wire at the actual new last
site; the retained source tail fork is its unique installed receiver. -/
theorem continuing_contact (a : Params) (j : Fin 4) (ph : Nat) (bit first : Bool)
    (hk : key a = .deposit ph bit first false) :
    newTile a j (lastIndex a) ∈ starInventory.stock ∧
    dlyRenderedTile j (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile a.1
        a.2.1 (key a)) ∈
      starInventory.stock ∧
    bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (newTile a j (lastIndex a))
      (dlyRenderedTile j (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile
          a.1 a.2.1 (key a)))
      ((Tile.Construction.Family.FrameAction.standard String).rotDir j xm) = 1 := by
  have hc : Tile.Construction.Passes.Delay.West.continuing (key a) = true := by
    simp only [hk,Tile.Construction.Passes.Delay.West.continuing]
  have hm : dlyRenderedTile j
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile a.1 a.2.1 (key a)) ∈
      starInventory.fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir j xp)
        (some (framedQuery (.tail a.1 a.2.1 (key a)) j)) := by
    have hold := Tile.Construction.Passes.Delay.DepositRepairFibres.continuing_tail_fibre j a.1
        a.2.1 a.2.2.val hc
    change starInventory.fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir j xp)
      (some (framedQuery (.tail a.1 a.2.1 (key a)) j)) =
      {dlyRenderedTile j
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile a.1 a.2.1 (key a))}
            at hold
    rw [hold]
    exact Finset.mem_singleton_self _
  obtain ⟨hstock,hface⟩ := (Tile.Construction.Family.Inventory.mem_fibre (I := starInventory)).mp hm
  refine ⟨newTile_mem_star a j _,hstock,?_⟩
  have hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
      some (xm,.route a.1 a.2.1 (key a) .tailFork) := by
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal,hk]
  have hout := newTile_last_output a j xm (.route a.1 a.2.1 (key a) .tailFork) hf
    (continuing_last_geometry a ph bit first hk).2
  rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail] at hout
  apply unit_bond_of_faces _ _ _ _ hout
  rw [← frame_opposite]
  exact hface

theorem frame_zp (j : Fin 4) : (Tile.Construction.Family.FrameAction.standard String).rotDir j zp =
    zp := by
  change QuarterTurn.rotateDirection (Tile.Construction.Native.QT.rhoPow j.val) zp = zp
  generalize Tile.Construction.Native.QT.rhoPow j.val = q
  cases q <;> rfl

/-- Final deposits use the source gate's intrinsic tag one, followed once
by the outer frame. Their actual receiver is the TRAVEL initial LU. -/
theorem final_contact (a : Params) (j : Fin 4) (ph : Nat) (bit first : Bool)
    (hk : key a = .deposit ph bit first true) :
    newTile a j (lastIndex a) ∈ starInventory.stock ∧
    Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU ((1 : Fin 4)+j) a.1
        (uniformLaunch a.2.1 ph) ∈
      starInventory.stock ∧
    bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (newTile a j (lastIndex a))
      (Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU ((1 : Fin 4)+j) a.1
          (uniformLaunch a.2.1 ph))
      zp = 1 := by
  have hv := Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions
    a.2.2.val ph bit first true hk
  obtain ⟨hb,hfirst⟩ := hv.2.2.2 rfl
  have hk' : key a = .deposit ph true false true := by simpa only [hb,hfirst] using hk
  have hm : Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU ((1 : Fin 4)+j) a.1
      (uniformLaunch a.2.1 ph) ∈ starInventory.fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Family.F0DelayTagged.gateBase a.1 (uniformLaunch a.2.1 ph),
            (1 : Fin 4)+j))) := by
    rw [Tile.Construction.Passes.Delay.DepositRepairFibres.travel_gate_fibre]
    exact Finset.mem_singleton_self _
  obtain ⟨hstock,hface⟩ := (Tile.Construction.Family.Inventory.mem_fibre (I := starInventory)).mp hm
  refine ⟨newTile_mem_star a j _,hstock,?_⟩
  have hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
      some (zp,.gate a.1 (uniformLaunch a.2.1 ph)) := by
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal,hk']
  have hout := newTile_last_output a j zp (.gate a.1 (uniformLaunch a.2.1 ph)) hf
    (final_last_geometry a ph hk').2
  rw [frame_zp,Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate] at hout
  exact unit_bond_of_faces _ _ _ _ hout hface

#print axioms unit_bond_of_faces
#print axioms newTile_mem_star
#print axioms internal_contact
#print axioms lastIndex
#print axioms last_geometry
#print axioms newTile_last_output
#print axioms continuing_last_geometry
#print axioms final_last_geometry
#print axioms nextParams
#print axioms station_fork_mem
#print axioms station_fork_face
#print axioms station_fork_survives
#print axioms station_fork_mem_star
#print axioms reset_contact
#print axioms continuing_contact
#print axioms frame_zp
#print axioms final_contact
#check @internal_contact
#check @reset_contact
#check @continuing_contact
#check @final_contact
end Tile.Construction.Passes.Delay.DepositRepairContacts
