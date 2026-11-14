/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayDepositRepairFibres
public import Tile.Section4.U4.R5Platform

@[expose] public section


/-! Actual positive bonds of the repaired deposit path. The inventory is
`starInventory`; the glue physics is the existing unit-strength R5 physics.
Source controls and all normalized frame tags remain attached to the
station, continuing-tail, and final TRAVEL handoffs. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayDepositRepairContacts
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open DelayStructuralControl DelayDepositP5Boundary DelayDepositRepairStock
open DelayDepositRepairInternal DelayDepositFBoundary
open FanStructuralGuide (Pt toward)
open DelayStructuralRoutePrefix (point prior)

attribute [local irreducible] Inventory.stock Family.stock
attribute [local irreducible] P5SeamRepair.r5InventorySeam E N starInventory
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M

/-- Equal nonblank faces form a unit bond under the installed R5 physics. -/
theorem unit_bond_of_faces (u v : PhysicalTile 3 String) (e : Direction 3) (g : String)
    (hu : u e = some g) (hv : v e.opposite = some g) :
    bondStrength R5Platform.glue.interactionLaw u v e = 1 := by
  change R5Platform.glue.bond (u e) (v e.opposite) = 1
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
    bondStrength R5Platform.glue.interactionLaw (newTile a j i)
      (newTile a j ⟨i.val+1,hi⟩)
      ((FrameAction.standard String).rotDir j (internalOut a i hi)) = 1 := by
  refine ⟨newTile_mem_star a j i,newTile_mem_star a j ⟨i.val+1,hi⟩,?_⟩
  exact unit_bond_of_faces _ _ _ _
    (newTile_internal_out a j i hi) (newTile_successor_input a j i hi)

/-- Rotation transports the actual source neighbor equation, including
horizontal and vertical steps. -/
theorem frame_neighbor (j : Fin 4) (p q : Position 3) (e : Direction 3)
    (h : nbr p e = q) :
    nbr (QuarterTurn.rotatePosition (Tile.Section4.Round3.QT.rhoPow j.val) p)
      ((FrameAction.standard String).rotDir j e) =
      QuarterTurn.rotatePosition (Tile.Section4.Round3.QT.rhoPow j.val) q := by
  have hr := congrArg (QuarterTurn.rotatePosition (Tile.Section4.Round3.QT.rhoPow j.val)) h
  rw [show QuarterTurn.rotatePosition (Tile.Section4.Round3.QT.rhoPow j.val) (nbr p e) =
    nbr (QuarterTurn.rotatePosition (Tile.Section4.Round3.QT.rhoPow j.val) p)
      ((FrameAction.standard String).rotDir j e) from
      QuarterTurn.rotate_step _ _ _] at hr
  exact hr

theorem internal_contact_neighbor (a : Params) (j : Fin 4)
    (i : Fin (newPoints a).length) (hi : i.val+1 < (newPoints a).length) :
    nbr (QuarterTurn.rotatePosition (Tile.Section4.Round3.QT.rhoPow j.val)
      (DelayStructuralStageGeometry.pointPosition (point (newPoints a) i)))
      ((FrameAction.standard String).rotDir j (internalOut a i hi)) =
    QuarterTurn.rotatePosition (Tile.Section4.Round3.QT.rhoPow j.val)
      (DelayStructuralStageGeometry.pointPosition (point (newPoints a) ⟨i.val+1,hi⟩)) :=
  frame_neighbor j _ _ _ (internal_neighbor a i hi)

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
    prior (newPoints a) DelayDepositRepairGeometry.producer (lastIndex a) = u := by
  have hlen : (newPoints a).length = pre.length+2 := by simp [hx]
  have hi : (lastIndex a).val = pre.length+1 := by dsimp [lastIndex]; omega
  constructor
  · simp [point,hx,hi,List.getElem_append]
  · simp [prior,point,hx,hi,List.getElem_append]

/-- The final declared boundary output survives the serial input priority. -/
theorem newTile_last_output (a : Params) (j : Fin 4) (d : Direction 3)
    (l : DelayStructuralCore.Label)
    (hf : DelayStructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) = some (d,l))
    (hne : newInputFace a (lastIndex a) ≠ d) :
    newTile a j (lastIndex a) ((FrameAction.standard String).rotDir j d) =
      some (DelayDepositRepairLabels.boundaryRendered l j) := by
  have hlast : ¬ (lastIndex a).val+1 < (newPoints a).length := by
    dsimp [lastIndex]
    omega
  have hraw : newTaggedTile a (lastIndex a) d =
      some (FamilyF0DelayTagged.taggedSpell l) := by
    simp only [newTaggedTile,serialPort,if_neg hne.symm,newOutput,dif_neg hlast,
      hf,Option.map_some,ite_true]
  rw [newTile,renderTile_face]
  simp only [Equiv.symm_apply_apply,hraw,Option.map_some]
  rfl

theorem continuing_last_geometry (a : Params) (ph : Nat) (bit first : Bool)
    (hk : key a = .deposit ph bit first false) :
    point (newPoints a) (lastIndex a) = (32,8,5) ∧
    newInputFace a (lastIndex a) ≠ xm := by
  obtain ⟨pre,hpre⟩ := DelayDepositRepairGeometry.continuing_suffix ph bit first
  have hx : newPoints a = pre ++ [(32,7,5),(32,8,5)] := by
    simpa only [newPoints,hk] using hpre
  obtain ⟨hh,hp⟩ := last_geometry a pre _ _ hx
  refine ⟨hh,?_⟩
  rw [newInputFace,hh,hp]
  exact DelayDepositRepairGeometry.continuing_boundary_faces_distinct

theorem final_last_geometry (a : Params) (ph : Nat)
    (hk : key a = .deposit ph true false true) :
    point (newPoints a) (lastIndex a) = (45,DelayStructuralRouteGeometry.depositOffset ph+4,0) ∧
    newInputFace a (lastIndex a) ≠ zp := by
  obtain ⟨pre,hpre⟩ := DelayDepositRepairGeometry.final_suffix ph
  have hx : newPoints a = pre ++
      [(45,DelayStructuralRouteGeometry.depositOffset ph+4,-1),
       (45,DelayStructuralRouteGeometry.depositOffset ph+4,0)] := by
    simpa only [newPoints,hk] using hpre
  obtain ⟨hh,hp⟩ := last_geometry a pre _ _ hx
  refine ⟨hh,?_⟩
  rw [newInputFace,hh,hp]
  exact DelayDepositRepairGeometry.final_boundary_faces_distinct ph

/-- This parameter is the actual state produced by the source transition. -/
def nextParams (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (ph : Nat) (bit first final : Bool)
    (hk : keyOf (delta s b).2 = .deposit ph bit first final) : Params :=
  (μ,p,⟨(delta s b).2,ph,bit,first,final,hk⟩)

theorem station_fork_mem (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    DelayStructuralStation.forkTile μ p s b ∈ DelayStructuralInventory.delayFamily.stock := by
  apply (DelayStructuralInventory.mem_delayFamily_stock_iff _).mpr
  left
  apply (DelayStructuralStation.mem_stationFamily_stock_iff _).mpr
  refine ⟨μ,p,s,b,pos 31 1 0,?_⟩
  unfold DelayStructuralStation.stationPiece
  exact List.mem_append_right _ (by simp)

theorem station_fork_face (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (hlive : (keyOf (delta s b).2).live = true) (j : Fin 4) :
    dlyRenderedTile j (DelayStructuralStation.forkTile μ p s b)
      ((FrameAction.standard String).rotDir j yp) =
      some (framedQuery (.reset μ p (.live (keyOf (delta s b).2))) j) := by
  rw [dlyRenderedTile_face]
  simp only [Equiv.symm_apply_apply]
  have hf : DelayStructuralStation.forkTile μ p s b yp =
      some (.resetStart μ p (.live (keyOf (delta s b).2))) := by
    simp [DelayStructuralStation.forkTile,DelayStructuralRouteEntry.resetToken_live _ hlive,
      yp,xm,zp]
  rw [hf,Option.map_some,DelayDepositBoundaryEncoding.boundary_reset]
  rfl

theorem station_fork_survives (μ : Mode) (p : Parity) (s : DState) (b : Bool) (j : Fin 4) :
    dlyRenderedTile j (DelayStructuralStation.forkTile μ p s b) ∉ E := by
  apply dlyRendered_not_E
  intro e ν q ph bit first final n h
  simp only [DelayStructuralStation.forkTile] at h
  split_ifs at h <;> cases h

/-- The source decision fork is actually retained by physical membership,
rather than postulated as an arbitrary reset-label producer. -/
theorem station_fork_mem_star (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (hlive : (keyOf (delta s b).2).live = true) (j : Fin 4) :
    dlyRenderedTile j (DelayStructuralStation.forkTile μ p s b) ∈ starInventory.stock := by
  apply (mem_star_iff _).mpr
  left
  refine ⟨?_,station_fork_survives μ p s b j⟩
  have hm : dlyRenderedTile j (DelayStructuralStation.forkTile μ p s b) ∈
      (dlyComponent j).fibre ((FrameAction.standard String).rotDir j yp)
        (some (framedQuery (.reset μ p (.live (keyOf (delta s b).2))) j)) := by
    apply Family.mem_fibre.mpr
    exact ⟨(dlyComponent_mem _ _).mpr ⟨_,station_fork_mem μ p s b,rfl⟩,
      station_fork_face μ p s b hlive j⟩
  rw [← DelayDepositOldBoundary.U5_query_fibre] at hm
  exact (Inventory.mem_fibre (I := P5SeamRepair.r5InventorySeam)).mp hm |>.1

/-- The actual transition's reset fork binds the first repaired tile. -/
theorem reset_contact (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (ph : Nat) (bit first final : Bool)
    (hk : keyOf (delta s b).2 = .deposit ph bit first final) (j : Fin 4) :
    let a := nextParams μ p s b ph bit first final hk
    dlyRenderedTile j (DelayStructuralStation.forkTile μ p s b) ∈ starInventory.stock ∧
    newTile a j (firstIndex a) ∈ starInventory.stock ∧
    bondStrength R5Platform.glue.interactionLaw
      (dlyRenderedTile j (DelayStructuralStation.forkTile μ p s b))
      (newTile a j (firstIndex a)) ((FrameAction.standard String).rotDir j yp) = 1 := by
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
    dlyRenderedTile j (DelayStructuralRouteContinuation.tailForkTile a.1 a.2.1 (key a)) ∈
      starInventory.stock ∧
    bondStrength R5Platform.glue.interactionLaw (newTile a j (lastIndex a))
      (dlyRenderedTile j (DelayStructuralRouteContinuation.tailForkTile a.1 a.2.1 (key a)))
      ((FrameAction.standard String).rotDir j xm) = 1 := by
  have hc : DelayStructuralWest.continuing (key a) = true := by
    simp only [hk,DelayStructuralWest.continuing]
  have hm : dlyRenderedTile j
      (DelayStructuralRouteContinuation.tailForkTile a.1 a.2.1 (key a)) ∈
      starInventory.fibre ((FrameAction.standard String).rotDir j xp)
        (some (framedQuery (.tail a.1 a.2.1 (key a)) j)) := by
    have hold := DelayDepositRepairFibres.continuing_tail_fibre j a.1 a.2.1 a.2.2.val hc
    change starInventory.fibre ((FrameAction.standard String).rotDir j xp)
      (some (framedQuery (.tail a.1 a.2.1 (key a)) j)) =
      {dlyRenderedTile j
        (DelayStructuralRouteContinuation.tailForkTile a.1 a.2.1 (key a))} at hold
    rw [hold]
    exact Finset.mem_singleton_self _
  obtain ⟨hstock,hface⟩ := (Inventory.mem_fibre (I := starInventory)).mp hm
  refine ⟨newTile_mem_star a j _,hstock,?_⟩
  have hf : DelayStructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
      some (xm,.route a.1 a.2.1 (key a) .tailFork) := by
    simp only [DelayStructuralRoutePrefix.prefixFinal,hk]
  have hout := newTile_last_output a j xm (.route a.1 a.2.1 (key a) .tailFork) hf
    (continuing_last_geometry a ph bit first hk).2
  rw [DelayDepositBoundaryEncoding.boundary_tail] at hout
  apply unit_bond_of_faces _ _ _ _ hout
  rw [← frame_opposite]
  exact hface

theorem frame_zp (j : Fin 4) : (FrameAction.standard String).rotDir j zp = zp := by
  change QuarterTurn.rotateDirection (Tile.Section4.Round3.QT.rhoPow j.val) zp = zp
  generalize Tile.Section4.Round3.QT.rhoPow j.val = q
  cases q <;> rfl

/-- Final deposits use the source gate's intrinsic tag one, followed once
by the outer frame. Their actual receiver is the TRAVEL initial LU. -/
theorem final_contact (a : Params) (j : Fin 4) (ph : Nat) (bit first : Bool)
    (hk : key a = .deposit ph bit first true) :
    newTile a j (lastIndex a) ∈ starInventory.stock ∧
    DelayDepositTravelBoundary.renderedLU ((1 : Fin 4)+j) a.1 (uniformLaunch a.2.1 ph) ∈
      starInventory.stock ∧
    bondStrength R5Platform.glue.interactionLaw (newTile a j (lastIndex a))
      (DelayDepositTravelBoundary.renderedLU ((1 : Fin 4)+j) a.1 (uniformLaunch a.2.1 ph))
      zp = 1 := by
  have hv := DelayStructuralStageGeometry.keyOf_deposit_conditions
    a.2.2.val ph bit first true hk
  obtain ⟨hb,hfirst⟩ := hv.2.2.2 rfl
  have hk' : key a = .deposit ph true false true := by simpa only [hb,hfirst] using hk
  have hm : DelayDepositTravelBoundary.renderedLU ((1 : Fin 4)+j) a.1
      (uniformLaunch a.2.1 ph) ∈ starInventory.fibre zm
      (some (FamilyF0DelayTagged.render
        (FamilyF0DelayTagged.gateBase a.1 (uniformLaunch a.2.1 ph),(1 : Fin 4)+j))) := by
    rw [DelayDepositRepairFibres.travel_gate_fibre]
    exact Finset.mem_singleton_self _
  obtain ⟨hstock,hface⟩ := (Inventory.mem_fibre (I := starInventory)).mp hm
  refine ⟨newTile_mem_star a j _,hstock,?_⟩
  have hf : DelayStructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
      some (zp,.gate a.1 (uniformLaunch a.2.1 ph)) := by
    simp only [DelayStructuralRoutePrefix.prefixFinal,hk']
  have hout := newTile_last_output a j zp (.gate a.1 (uniformLaunch a.2.1 ph)) hf
    (final_last_geometry a ph hk').2
  rw [frame_zp,DelayDepositRepairLabels.boundary_gate] at hout
  exact unit_bond_of_faces _ _ _ _ hout hface

/-- The reset contact occurs at the specified fixed entry, one step north
of the actual source station fork. -/
theorem reset_contact_neighbor (a : Params) (j : Fin 4) :
    nbr (QuarterTurn.rotatePosition (Tile.Section4.Round3.QT.rhoPow j.val) (pos 31 1 0))
      ((FrameAction.standard String).rotDir j yp) =
    QuarterTurn.rotatePosition (Tile.Section4.Round3.QT.rhoPow j.val)
      (DelayStructuralStageGeometry.pointPosition (point (newPoints a) (firstIndex a))) := by
  obtain ⟨rest,hr⟩ := newPoints_start a
  have hh : point (newPoints a) (firstIndex a) = (31,2,0) := by
    simp only [point,firstIndex,hr,List.getElem_cons_zero]
  rw [hh]
  apply frame_neighbor
  decide

/-- The continuing contact reaches the unmodified source tail-fork site. -/
theorem continuing_contact_neighbor (a : Params) (j : Fin 4)
    (ph : Nat) (bit first : Bool) (hk : key a = .deposit ph bit first false) :
    nbr (QuarterTurn.rotatePosition (Tile.Section4.Round3.QT.rhoPow j.val)
      (DelayStructuralStageGeometry.pointPosition (point (newPoints a) (lastIndex a))))
      ((FrameAction.standard String).rotDir j xm) =
    QuarterTurn.rotatePosition (Tile.Section4.Round3.QT.rhoPow j.val) (pos 31 8 5) := by
  rw [(continuing_last_geometry a ph bit first hk).1]
  apply frame_neighbor
  decide

/-- The final contact reaches the first TRAVEL receiver one level above
its new gate site, in the unchanged global coordinate frame. -/
theorem final_contact_neighbor (a : Params) (j : Fin 4) (ph : Nat)
    (hk : key a = .deposit ph true false true) :
    nbr (QuarterTurn.rotatePosition (Tile.Section4.Round3.QT.rhoPow j.val)
      (DelayStructuralStageGeometry.pointPosition (point (newPoints a) (lastIndex a)))) zp =
    QuarterTurn.rotatePosition (Tile.Section4.Round3.QT.rhoPow j.val)
      (pos 45 (DelayStructuralRouteGeometry.depositOffset ph+4) 1) := by
  rw [(final_last_geometry a ph hk).1,← frame_zp j]
  apply frame_neighbor
  ext k
  fin_cases k <;> simp [nbr,DelayStructuralStageGeometry.pointPosition,pos,zp,Direction.step,
    Position.translate,AxisSign.coefficient]

#print axioms unit_bond_of_faces
#print axioms newTile_mem_star
#print axioms internal_contact
#print axioms frame_neighbor
#print axioms internal_contact_neighbor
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
#print axioms reset_contact_neighbor
#print axioms continuing_contact_neighbor
#print axioms final_contact_neighbor
#check @internal_contact
#check @reset_contact
#check @continuing_contact
#check @final_contact
end Tile.Section4.U4.DelayDepositRepairContacts
