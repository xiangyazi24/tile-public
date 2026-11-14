/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayDepositLiftBoundary
public import Tile.Section4.U4.DelayDepositTravelQueries
public import Tile.Section4.U4.DelayDepositTdmBoundary
public import Tile.Section4.U4.DelayDepositTdnBoundary
public import Tile.Section4.U4.DelayDepositSelectForeign

@[expose] public section


/-! Whole physical pre-repair boundary fibres. Each catalogue constructor
is consumed through its actual source family; physical aliases remain in
the stock and are classified by their six-face values. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayDepositOldBoundary
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open DelayStructuralControl
open DelayDepositP5Boundary DelayDepositCatalogForeign DelayDepositCatalogSources
open DelayDepositFBoundary

attribute [local irreducible] Inventory.stock Family.stock
attribute [local irreducible] P5SeamRepair.r5InventorySeam
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M

def NonF : R5Inventory.Fam → Prop | .f _ => False | _ => True

theorem nonF_or_F (f : R5Inventory.Fam) : NonF f ∨ ∃ j, f = .f j := by
  cases f with
  | f j => exact Or.inr ⟨j,rfl⟩
  | _ => exact Or.inl trivial

/-- Complete foreign-family grouping, with symbolic frame/side fields.
The actual F family is treated by its component union below. -/
theorem nonF_foreign (f : R5Inventory.Fam) (hf : NonF f) :
    Foreign (R5Inventory.r5Inventory.family f) := by
  cases f with
  | f j => exact False.elim hf
  | cbp side =>
    apply foreign_head
    exact DelayDepositQ6Foreign.framed_head _ (DelayDepositSelectForeign.native_head side)
      (CBPElbow.cbpFrameIndex side)
  | q6e j =>
    apply foreign_head
    exact DelayDepositQ6Foreign.framed_head _ DelayDepositQ6Foreign.q6e_base_head j
  | z10b j =>
    apply foreign_head
    exact DelayDepositQ6Foreign.framed_head _ DelayDepositQ6Foreign.base_head j
  | _ =>
    first
    | exact constructor_foreign _ trivial
    | exact source_foreign _ trivial

theorem F_stock (j : Fin 4) :
    (FamilyF0Structural.family j).stock =
      (((DelayDepositTravelBoundary.trvComponent j).stock ∪ (dlyComponent j).stock) ∪
        (DelayDepositLiftBoundary.lftComponent j).stock) ∪
        (DelayDepositTdmBoundary.tdmComponent j).stock ∪
        (DelayDepositTdnBoundary.tdnComponent j).stock := by
  simp only [FamilyF0Structural.family,FamilyF0Structural.baseFamily,
    FamilyF0Structural.taggedFamily,FamilyF0FourStructural.family,
    DelayDepositTravelBoundary.trvComponent,dlyComponent,DelayDepositLiftBoundary.lftComponent,
    DelayDepositTdmBoundary.tdmComponent,DelayDepositTdnBoundary.tdnComponent,
    Family.stock_lift,Family.stock_frame,Family.stock_union,Finset.image_union]

theorem F_query_fibre (j r : Fin 4) (q : Query) (e : Direction 3) :
    (FamilyF0Structural.family j).fibre e (some (framedQuery q r)) =
      (dlyComponent j).fibre e (some (framedQuery q r)) := by
  unfold Family.fibre
  rw [F_stock]
  simp only [Finset.filter_union]
  change (((DelayDepositTravelBoundary.trvComponent j).fibre e (some (framedQuery q r)) ∪
    (dlyComponent j).fibre e (some (framedQuery q r))) ∪
    (DelayDepositLiftBoundary.lftComponent j).fibre e (some (framedQuery q r))) ∪
    (DelayDepositTdmBoundary.tdmComponent j).fibre e (some (framedQuery q r)) ∪
    (DelayDepositTdnBoundary.tdnComponent j).fibre e (some (framedQuery q r)) = _
  rw [DelayDepositTravelQueries.trv_query_empty,DelayDepositLiftBoundary.lft_query_empty,
    (DelayDepositTdmBoundary.tdm_foreign j).1 q r e,
    (DelayDepositTdnBoundary.tdn_foreign j).1 q r e]
  simp
  rfl

theorem F_gate_fibre (j r : Fin 4) (μ : Mode) (p : Parity) :
    (FamilyF0Structural.family j).fibre zm
      (some (FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ p,r))) =
    (DelayDepositTravelBoundary.trvComponent j).fibre zm
      (some (FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ p,r))) := by
  unfold Family.fibre
  rw [F_stock]
  simp only [Finset.filter_union]
  change (((DelayDepositTravelBoundary.trvComponent j).fibre zm
      (some (FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ p,r))) ∪
    (dlyComponent j).fibre zm
      (some (FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ p,r)))) ∪
    (DelayDepositLiftBoundary.lftComponent j).fibre zm
      (some (FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ p,r)))) ∪
    (DelayDepositTdmBoundary.tdmComponent j).fibre zm
      (some (FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ p,r))) ∪
    (DelayDepositTdnBoundary.tdnComponent j).fibre zm
      (some (FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ p,r))) = _
  rw [dly_gate_empty,DelayDepositLiftBoundary.lft_gate_empty,
    (DelayDepositTdmBoundary.tdm_foreign j).2 μ p r zm,
    (DelayDepositTdnBoundary.tdn_foreign j).2 μ p r zm]
  simp
  rfl

theorem dly_query_frame (g : DelayStructuralCore.Label) (j r : Fin 4) (q : Query)
    (h : DelayDepositRepairLabels.boundaryRendered g j = framedQuery q r) : j = r := by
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
    R5Inventory.r5Inventory.fibre e (some (framedQuery q r)) =
      (dlyComponent r).fibre e (some (framedQuery q r)) := by
  apply Finset.ext
  intro t
  constructor
  · intro ht
    obtain ⟨hs,hface⟩ := (Inventory.mem_fibre (I := R5Inventory.r5Inventory) (t := t)).mp ht
    obtain ⟨f,hf⟩ := (Inventory.mem_stock (I := R5Inventory.r5Inventory) (t := t)).mp hs
    rcases nonF_or_F f with hn | ⟨j,rfl⟩
    · have hempty := (nonF_foreign f hn).1 q r e
      have hm : t ∈ (R5Inventory.r5Inventory.family f).fibre e (some (framedQuery q r)) :=
        Family.mem_fibre.mpr ⟨hf,hface⟩
      rw [hempty] at hm
      exact False.elim (Finset.notMem_empty t hm)
    · have hm : t ∈ (FamilyF0Structural.family j).fibre e (some (framedQuery q r)) :=
        Family.mem_fibre.mpr ⟨hf,hface⟩
      rw [F_query_fibre] at hm
      obtain ⟨hd,hg⟩ := Family.mem_fibre.mp hm
      obtain rfl := dly_component_query_frame j r q t hd e hg
      exact hm
  · intro ht
    have hm : t ∈ (FamilyF0Structural.family r).fibre e (some (framedQuery q r)) := by
      rw [F_query_fibre]
      exact ht
    obtain ⟨hs,hface⟩ := (Family.mem_fibre (F := FamilyF0Structural.family r) (t := t)).mp hm
    exact (Inventory.mem_fibre (I := R5Inventory.r5Inventory) (t := t)).mpr
      ⟨(Inventory.mem_stock (I := R5Inventory.r5Inventory) (t := t)).mpr
        ⟨R5Inventory.Fam.f r,hs⟩,hface⟩

theorem U5_query_fibre (q : Query) (r : Fin 4) (e : Direction 3) :
    P5SeamRepair.r5InventorySeam.fibre e (some (framedQuery q r)) =
      (dlyComponent r).fibre e (some (framedQuery q r)) := by
  rw [DelayDepositP5Boundary.U5_fibre_query,U0_query_fibre]

theorem U0_gate_fibre (r : Fin 4) (μ : Mode) (p : Parity) :
    R5Inventory.r5Inventory.fibre zm
      (some (FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ p,r))) =
      {DelayDepositTravelBoundary.renderedLU r μ p} := by
  ext t
  constructor
  · intro ht
    obtain ⟨hs,hface⟩ := (Inventory.mem_fibre (I := R5Inventory.r5Inventory) (t := t)).mp ht
    obtain ⟨f,hf⟩ := (Inventory.mem_stock (I := R5Inventory.r5Inventory) (t := t)).mp hs
    rcases nonF_or_F f with hn | ⟨j,rfl⟩
    · have hempty := (nonF_foreign f hn).2 μ p r zm
      have hm : t ∈ (R5Inventory.r5Inventory.family f).fibre zm
          (some (FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ p,r))) :=
        Family.mem_fibre.mpr ⟨hf,hface⟩
      rw [hempty] at hm
      exact False.elim (Finset.notMem_empty t hm)
    · have hm : t ∈ (FamilyF0Structural.family j).fibre zm
          (some (FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ p,r))) :=
        Family.mem_fibre.mpr ⟨hf,hface⟩
      rw [F_gate_fibre,DelayDepositTravelBoundary.trv_gate_fibre] at hm
      by_cases hj : j = r
      · simpa only [hj,ite_true] using hm
      · simp only [hj,ite_false,Finset.notMem_empty] at hm
  · intro ht
    obtain rfl := Finset.mem_singleton.mp ht
    apply (Inventory.mem_fibre (I := R5Inventory.r5Inventory)
      (t := DelayDepositTravelBoundary.renderedLU r μ p)).mpr
    refine ⟨(Inventory.mem_stock (I := R5Inventory.r5Inventory)
      (t := DelayDepositTravelBoundary.renderedLU r μ p)).mpr ⟨R5Inventory.Fam.f r,?_⟩,
      DelayDepositTravelBoundary.renderedLU_face r μ p⟩
    change DelayDepositTravelBoundary.renderedLU r μ p ∈ (FamilyF0Structural.family r).stock
    rw [F_stock]
    simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (DelayDepositTravelBoundary.renderedLU_mem r μ p))))

theorem U5_gate_fibre (r : Fin 4) (μ : Mode) (p : Parity) :
    P5SeamRepair.r5InventorySeam.fibre zm
      (some (FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ p,r))) =
      {DelayDepositTravelBoundary.renderedLU r μ p} := by
  rw [DelayDepositP5Boundary.U5_fibre_gate,U0_gate_fibre]

theorem U5_reset_live_fibre (r : Fin 4) (μ : Mode) (p : Parity) (s : DState)
    (hs : (keyOf s).live = true) :
    P5SeamRepair.r5InventorySeam.fibre ((FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.live (keyOf s))) r)) =
      {dlyRenderedTile r (DelayStructuralPassDriver.headTile μ p s)} := by
  rw [U5_query_fibre,dly_reset_live_fibre r r μ p s hs]
  simp

theorem U5_tail_fibre (r : Fin 4) (μ : Mode) (p : Parity) (s : DState)
    (hs : DelayStructuralWest.continuing (keyOf s) = true) :
    P5SeamRepair.r5InventorySeam.fibre ((FrameAction.standard String).rotDir r xp)
      (some (framedQuery (.tail μ p (keyOf s)) r)) =
      {dlyRenderedTile r (DelayStructuralRouteContinuation.tailForkTile μ p (keyOf s))} := by
  rw [U5_query_fibre,dly_tail_fibre r r μ p s hs]
  simp

theorem U5_tail_noncontinuing_empty (r : Fin 4) (μ : Mode) (p : Parity) (key : DKey)
    (hk : DelayStructuralWest.continuing key = false) :
    P5SeamRepair.r5InventorySeam.fibre ((FrameAction.standard String).rotDir r xp)
      (some (framedQuery (.tail μ p key) r)) = ∅ := by
  rw [U5_query_fibre,dly_tail_noncontinuing_empty r r μ p key hk]

theorem U5_dormant_reset_empty (r : Fin 4) (μ : Mode) (p : Parity) (s : DState) :
    P5SeamRepair.r5InventorySeam.fibre ((FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.dormant s)) r)) = ∅ := by
  rw [U5_query_fibre,dly_dormant_reset_empty]

/-- Any physical old-catalogue tile carrying an excursion signature is
one of the actual valid-source deposit-prefix types in E. -/
theorem U0_dlyx_mem_E (t : PhysicalTile 3 String) (ht : t ∈ R5Inventory.r5Inventory.stock)
    (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool) (n : Nat) (r : Fin 4)
    (h : t e = some (framedQuery (.excursion μ p ph b f z n) r)) :
    t ∈ DelayDepositRepairStock.E := by
  have hm := (Inventory.mem_fibre (I := R5Inventory.r5Inventory) (t := t)).mpr ⟨ht,h⟩
  rw [U0_query_fibre] at hm
  exact dly_dlyx_mem_E r r t (Family.mem_fibre.mp hm).1 e μ p ph b f z n h

theorem U5_dlyx_mem_E (t : PhysicalTile 3 String) (ht : t ∈ P5SeamRepair.r5InventorySeam.stock)
    (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool) (n : Nat) (r : Fin 4)
    (h : t e = some (framedQuery (.excursion μ p ph b f z n) r)) :
    t ∈ DelayDepositRepairStock.E := by
  have hm := (Inventory.mem_fibre (I := P5SeamRepair.r5InventorySeam) (t := t)).mpr ⟨ht,h⟩
  rw [U5_query_fibre] at hm
  exact dly_dlyx_mem_E r r t (Family.mem_fibre.mp hm).1 e μ p ph b f z n h

theorem E_iff_signature (t : PhysicalTile 3 String) :
    t ∈ DelayDepositRepairStock.E ↔ t ∈ P5SeamRepair.r5InventorySeam.stock ∧
      ∃ (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool) (n : Nat) (r : Fin 4),
        t e = some (framedQuery (.excursion μ p ph b f z n) r) := by
  constructor
  · intro ht
    exact ⟨DelayDepositRepairStock.E_subset_U5 ht,DelayDepositSignature.E_has_dlyx t ht⟩
  · rintro ⟨ht,e,μ,p,ph,b,f,z,n,r,h⟩
    exact U5_dlyx_mem_E t ht e μ p ph b f z n r h

theorem survivor_no_dlyx (t : PhysicalTile 3 String)
    (ht : t ∈ P5SeamRepair.r5InventorySeam.stock \ DelayDepositRepairStock.E)
    (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool) (n : Nat) (r : Fin 4) :
    t e ≠ some (framedQuery (.excursion μ p ph b f z n) r) := by
  intro h
  obtain ⟨hs,hE⟩ := Finset.mem_sdiff.mp ht
  exact hE (U5_dlyx_mem_E t hs e μ p ph b f z n r h)

theorem deposit_head_deleted (r : Fin 4) (μ : Mode) (p : Parity) (s : DState)
    (ph : Nat) (b f z : Bool) (hk : keyOf s = .deposit ph b f z) :
    dlyRenderedTile r (DelayStructuralPassDriver.headTile μ p s) ∈ DelayDepositRepairStock.E := by
  have hlive : (keyOf s).live = true := by simp [hk,DKey.live]
  rw [DelayStructuralExitReceivers.headTile_eq_first μ p s hlive]
  let a : DelayDepositRepairStock.Params := (μ,p,⟨s,ph,b,f,z,hk⟩)
  apply (DelayDepositRepairStock.mem_E_iff _).mpr
  exact ⟨a,r,DelayStructuralRouteEntry.firstIndex 31 0 (keyOf s) hlive,rfl⟩

theorem travel_receiver_survives (r : Fin 4) (μ : Mode) (p : Parity) :
    DelayDepositTravelBoundary.renderedLU r μ p ∉ DelayDepositRepairStock.E := by
  intro ht
  obtain ⟨e,ν,q,ph,b,f,z,n,k,he⟩ := DelayDepositSignature.E_has_dlyx _ ht
  exact DelayDepositTravelBoundary.renderedLU_no_dlyx r μ p e k ν q ph b f z n he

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
#print axioms U5_tail_noncontinuing_empty
#print axioms U5_dormant_reset_empty
#print axioms U0_dlyx_mem_E
#print axioms U5_dlyx_mem_E
#print axioms E_iff_signature
#print axioms survivor_no_dlyx
#print axioms deposit_head_deleted
#print axioms travel_receiver_survives
#check @U5_reset_live_fibre
#check @U5_tail_fibre
#check @U5_tail_noncontinuing_empty
#check @U5_dormant_reset_empty
#check @U5_gate_fibre
#check @E_iff_signature
end Tile.Section4.U4.DelayDepositOldBoundary
