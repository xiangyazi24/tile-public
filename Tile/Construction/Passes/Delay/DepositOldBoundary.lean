/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.DepositLiftBoundary
public import Tile.Construction.Passes.Delay.DepositTravelQueries
public import Tile.Construction.Passes.Delay.DepositTdmBoundary
public import Tile.Construction.Passes.Delay.DepositTdnBoundary
public import Tile.Construction.Passes.Delay.DepositSelectForeign

@[expose] public section


/-! Whole physical pre-repair boundary fibres. Each catalogue constructor
is consumed through its actual source family; physical aliases remain in
the stock and are classified by their six-face values. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.DepositOldBoundary
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.DepositProbeTailBoundary
open Tile.Construction.Passes.Delay.DepositCatalogForeign
open Tile.Construction.Passes.Delay.DepositCatalogSources
open Tile.Construction.Passes.Delay.DepositFBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

def NonF : Tile.Construction.Labels.Inventory.Fam → Prop | .f _ => False | _ => True

theorem nonF_or_F (f : Tile.Construction.Labels.Inventory.Fam) : NonF f ∨ ∃ j, f = .f j := by
  cases f with
  | f j => exact Or.inr ⟨j,rfl⟩
  | _ => exact Or.inl trivial

/-- Complete foreign-family grouping, with symbolic frame/side fields.
The actual F family is treated by its component union below. -/
theorem nonF_foreign (f : Tile.Construction.Labels.Inventory.Fam) (hf : NonF f) :
    Foreign (Tile.Construction.Labels.Inventory.r5Inventory.family f) := by
  cases f with
  | f j => exact False.elim hf
  | cbp side =>
    apply foreign_head
    exact Tile.Construction.Passes.Delay.DepositPrefixForeign.framed_head _
        (Tile.Construction.Passes.Delay.DepositSelectForeign.native_head side)
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
  | q6e j =>
    apply foreign_head
    exact Tile.Construction.Passes.Delay.DepositPrefixForeign.framed_head _
        Tile.Construction.Passes.Delay.DepositPrefixForeign.q6e_base_head j
  | z10b j =>
    apply foreign_head
    exact Tile.Construction.Passes.Delay.DepositPrefixForeign.framed_head _
        Tile.Construction.Passes.Delay.DepositPrefixForeign.base_head j
  | _ =>
    first
    | exact constructor_foreign _ trivial
    | exact source_foreign _ trivial

theorem F_stock (j : Fin 4) :
    (Tile.Construction.Family.F0.family j).stock =
      (((Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).stock ∪
          (dlyComponent j).stock) ∪
        (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).stock) ∪
        (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).stock ∪
        (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).stock := by
  simp only [Tile.Construction.Family.F0.family,Tile.Construction.Family.F0.baseFamily,
    Tile.Construction.Family.F0.taggedFamily,Tile.Construction.Family.F0Four.family,
    Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent,dlyComponent,
        Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent,
    Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent,
        Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent,
    Tile.Construction.Family.Family.stock_lift,Tile.Construction.Family.Family.stock_frame,
        Tile.Construction.Family.Family.stock_union,Finset.image_union]

theorem F_query_fibre (j r : Fin 4) (q : Query) (e : Direction 3) :
    (Tile.Construction.Family.F0.family j).fibre e (some (framedQuery q r)) =
      (dlyComponent j).fibre e (some (framedQuery q r)) := by
  unfold Tile.Construction.Family.Family.fibre
  rw [F_stock]
  simp only [Finset.filter_union]
  change (((Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).fibre e
      (some (framedQuery q r)) ∪
    (dlyComponent j).fibre e (some (framedQuery q r))) ∪
    (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).fibre e
        (some (framedQuery q r))) ∪
    (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).fibre e
        (some (framedQuery q r)) ∪
    (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).fibre e
        (some (framedQuery q r)) = _
  rw [Tile.Construction.Passes.Delay.DepositTravelQueries.trv_query_empty,
      Tile.Construction.Passes.Delay.DepositLiftBoundary.lft_query_empty,
    (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdm_foreign j).1 q r e,
    (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdn_foreign j).1 q r e]
  simp
  rfl

theorem F_gate_fibre (j r : Fin 4) (μ : Mode) (p : Parity) :
    (Tile.Construction.Family.F0.family j).fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) =
    (Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) := by
  unfold Tile.Construction.Family.Family.fibre
  rw [F_stock]
  simp only [Finset.filter_union]
  change (((Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) ∪
    (dlyComponent j).fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r)))) ∪
    (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r)))) ∪
    (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) ∪
    (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) = _
  rw [dly_gate_empty,Tile.Construction.Passes.Delay.DepositLiftBoundary.lft_gate_empty,
    (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdm_foreign j).2 μ p r zm,
    (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdn_foreign j).2 μ p r zm]
  simp
  rfl

theorem dly_query_frame (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4) (q : Query)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
        framedQuery q r) : j = r := by
  cases q with
  | reset μ p token => obtain ⟨_,_,_,_,hj⟩ := dly_reset_shape g j r μ p token h; exact hj
  | tail μ p key => exact (dly_tail_preimage g j r μ p key h).2
  | excursion μ p ph b f z n => exact (dly_excursion_preimage g j r μ p ph b f z n h).2

theorem dly_component_query_frame (j r : Fin 4) (q : Query) (t : PhysicalTile 3 String)
    (ht : t ∈ (dlyComponent j).stock) (e : Direction 3)
    (h : t e = some (framedQuery q r)) : j = r := by
  obtain ⟨u,_,rfl⟩ := (dlyComponent_mem j t).mp ht
  rw [dlyRenderedTile_face] at h
  obtain ⟨g,_,hg⟩ := Option.map_eq_some_iff.mp h
  exact dly_query_frame g j r q hg

/-- Every actual old boundary query is supported only in its normalized
DELAY component frame, after all catalogue families have been classified. -/
theorem U0_query_fibre (q : Query) (r : Fin 4) (e : Direction 3) :
    Tile.Construction.Labels.Inventory.r5Inventory.fibre e (some (framedQuery q r)) =
      (dlyComponent r).fibre e (some (framedQuery q r)) := by
  apply Finset.ext
  intro t
  constructor
  · intro ht
    obtain ⟨hs,hface⟩ := (Tile.Construction.Family.Inventory.mem_fibre
        (I := Tile.Construction.Labels.Inventory.r5Inventory) (t := t)).mp ht
    obtain ⟨f,hf⟩ := (Tile.Construction.Family.Inventory.mem_stock
        (I := Tile.Construction.Labels.Inventory.r5Inventory) (t := t)).mp hs
    rcases nonF_or_F f with hn | ⟨j,rfl⟩
    · have hempty := (nonF_foreign f hn).1 q r e
      have hm : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family f).fibre e
          (some (framedQuery q r)) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hf,hface⟩
      rw [hempty] at hm
      exact False.elim (Finset.notMem_empty t hm)
    · have hm : t ∈ (Tile.Construction.Family.F0.family j).fibre e (some (framedQuery q r)) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hf,hface⟩
      rw [F_query_fibre] at hm
      obtain ⟨hd,hg⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
      obtain rfl := dly_component_query_frame j r q t hd e hg
      exact hm
  · intro ht
    have hm : t ∈ (Tile.Construction.Family.F0.family r).fibre e (some (framedQuery q r)) := by
      rw [F_query_fibre]
      exact ht
    obtain ⟨hs,hface⟩ := (Tile.Construction.Family.Family.mem_fibre
        (F := Tile.Construction.Family.F0.family r) (t := t)).mp hm
    exact (Tile.Construction.Family.Inventory.mem_fibre
        (I := Tile.Construction.Labels.Inventory.r5Inventory) (t := t)).mpr
      ⟨(Tile.Construction.Family.Inventory.mem_stock (I :=
          Tile.Construction.Labels.Inventory.r5Inventory) (t := t)).mpr
        ⟨Tile.Construction.Labels.Inventory.Fam.f r,hs⟩,hface⟩

theorem U5_query_fibre (q : Query) (r : Fin 4) (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e (some (framedQuery q r)) =
      (dlyComponent r).fibre e (some (framedQuery q r)) := by
  rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.U5_fibre_query,U0_query_fibre]

theorem U0_gate_fibre (r : Fin 4) (μ : Mode) (p : Parity) :
    Tile.Construction.Labels.Inventory.r5Inventory.fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) =
      {Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU r μ p} := by
  ext t
  constructor
  · intro ht
    obtain ⟨hs,hface⟩ := (Tile.Construction.Family.Inventory.mem_fibre
        (I := Tile.Construction.Labels.Inventory.r5Inventory) (t := t)).mp ht
    obtain ⟨f,hf⟩ := (Tile.Construction.Family.Inventory.mem_stock
        (I := Tile.Construction.Labels.Inventory.r5Inventory) (t := t)).mp hs
    rcases nonF_or_F f with hn | ⟨j,rfl⟩
    · have hempty := (nonF_foreign f hn).2 μ p r zm
      have hm : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family f).fibre zm
          (some (Tile.Construction.Family.F0DelayTagged.render
              (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hf,hface⟩
      rw [hempty] at hm
      exact False.elim (Finset.notMem_empty t hm)
    · have hm : t ∈ (Tile.Construction.Family.F0.family j).fibre zm
          (some (Tile.Construction.Family.F0DelayTagged.render
              (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hf,hface⟩
      rw [F_gate_fibre,Tile.Construction.Passes.Delay.DepositTravelBoundary.trv_gate_fibre] at hm
      by_cases hj : j = r
      · simpa only [hj,ite_true] using hm
      · simp only [hj,ite_false,Finset.notMem_empty] at hm
  · intro ht
    obtain rfl := Finset.mem_singleton.mp ht
    apply (Tile.Construction.Family.Inventory.mem_fibre
        (I := Tile.Construction.Labels.Inventory.r5Inventory)
      (t := Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU r μ p)).mpr
    refine ⟨(Tile.Construction.Family.Inventory.mem_stock
        (I := Tile.Construction.Labels.Inventory.r5Inventory)
      (t := Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU r μ p)).mpr
          ⟨Tile.Construction.Labels.Inventory.Fam.f r,?_⟩,
      Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU_face r μ p⟩
    change Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU r μ p ∈
        (Tile.Construction.Family.F0.family r).stock
    rw [F_stock]
    simp only [Finset.mem_union]
    exact Or.inl
        (Or.inl (Or.inl (Or.inl (Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU_mem
        r μ p))))

theorem U5_gate_fibre (r : Fin 4) (μ : Mode) (p : Parity) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) =
      {Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU r μ p} := by
  rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.U5_fibre_gate,U0_gate_fibre]

theorem U5_reset_live_fibre (r : Fin 4) (μ : Mode) (p : Parity) (s : DState)
    (hs : (keyOf s).live = true) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.live (keyOf s))) r)) =
      {dlyRenderedTile r (Tile.Construction.Passes.Delay.Driver.headTile μ p s)} := by
  rw [U5_query_fibre,dly_reset_live_fibre r r μ p s hs]
  simp

theorem U5_tail_fibre (r : Fin 4) (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r xp)
      (some (framedQuery (.tail μ p (keyOf s)) r)) =
      {dlyRenderedTile r (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ
          p (keyOf s))} := by
  rw [U5_query_fibre,dly_tail_fibre r r μ p s hs]
  simp

theorem U5_dormant_reset_empty (r : Fin 4) (μ : Mode) (p : Parity) (s : DState) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.dormant s)) r)) = ∅ := by
  rw [U5_query_fibre,dly_dormant_reset_empty]

theorem deposit_head_deleted (r : Fin 4) (μ : Mode) (p : Parity) (s : DState)
    (ph : Nat) (b f z : Bool) (hk : keyOf s = .deposit ph b f z) :
    dlyRenderedTile r (Tile.Construction.Passes.Delay.Driver.headTile μ p s) ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  have hlive : (keyOf s).live = true := by simp [hk,DKey.live]
  rw [Tile.Construction.Passes.Delay.ExitReceivers.headTile_eq_first μ p s hlive]
  let a : Tile.Construction.Passes.Delay.DepositRepairStock.Params := (μ,p,⟨s,ph,b,f,z,hk⟩)
  apply (Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff _).mpr
  exact ⟨a,r,Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex 31 0 (keyOf s) hlive,
      rfl⟩

theorem travel_receiver_survives (r : Fin 4) (μ : Mode) (p : Parity) :
    Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU r μ p ∉
        Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  intro ht
  obtain ⟨e,ν,q,ph,b,f,z,n,k,he⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx _ ht
  exact Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU_no_dlyx r μ p e k ν q ph b f
      z n he

#print axioms NonF
#print axioms nonF_or_F
#print axioms nonF_foreign
#print axioms F_stock
#print axioms F_query_fibre
#print axioms F_gate_fibre
#print axioms dly_query_frame
#print axioms dly_component_query_frame
#print axioms U0_query_fibre
#print axioms U5_query_fibre
#print axioms U0_gate_fibre
#print axioms U5_gate_fibre
#print axioms U5_reset_live_fibre
#print axioms U5_tail_fibre
#print axioms U5_dormant_reset_empty
#print axioms deposit_head_deleted
#print axioms travel_receiver_survives
#check @U5_reset_live_fibre
#check @U5_tail_fibre
#check @U5_dormant_reset_empty
#check @U5_gate_fibre
end Tile.Construction.Passes.Delay.DepositOldBoundary
