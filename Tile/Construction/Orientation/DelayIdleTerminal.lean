/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.DepositRepairContacts
public import Tile.Construction.Orientation.Projection
public import Tile.Construction.Passes.Delay.ContinuingIndexed

@[expose] public section


/-!
# Whole-U* contacts of the actual retained DELAY idle-prefix terminal

The producer is the final occurrence of the existing source prefix, with
an arbitrary actual control state whose key is idle. No new tile generator,
receiving-fibre hypothesis, reachable-state restriction, or catalogue census
is substituted for that physical source. The target is the installed tail
fork with its actual xp input. This does not assert the fork's own outgoing
law, nor close the rest of DELAY or the F family.
-/
set_option autoImplicit false

namespace Tile.Construction.Orientation.DelayIdleTerminal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.PrefixReceivers
open Tile.Construction.Passes.Delay.DepositFBoundary
open Tile.Construction.Passes.Delay.DepositProbeTailBoundary
open Tile.Construction.Passes.Delay.DepositRepairStock
open Tile.Construction.Passes.Delay.DepositRepairInternal (frame_opposite)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- The exact actual-state/phase equation remains part of the generator
domain. Its canonical constructor is `⟨s, ph, hk⟩`. -/
structure IdleState where
  val : DState
  ph : Nat
  hk : keyOf val = .idle ph

theorem idle_live (a : IdleState) : (keyOf a.val).live = true := by
  simp only [a.hk,DKey.live]

def lastIndex (a : IdleState) : Fin (prefixPoints 31 0 (keyOf a.val)).length :=
  ⟨(prefixPoints 31 0 (keyOf a.val)).length - 1, by
    have hp := Tile.Construction.Passes.Delay.StructuralRouteEntry.prefixPoints_pos 31 0
        (keyOf a.val) (idle_live a)
    omega⟩

def raw (μ : Mode) (p : Parity) (a : IdleState) : PhysicalTile 3 Label :=
  prefixTile μ p (keyOf a.val) 31 0 (lastIndex a)

def rawPred (a : IdleState) : Direction 3 :=
  prefixIncoming (keyOf a.val) (lastIndex a)

def source (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    PhysicalTile 3 String := dlyRenderedTile j (raw μ p a)

def pred (a : IdleState) (j : Fin 4) : Direction 3 :=
  (Tile.Construction.Family.FrameAction.standard String).rotDir j (rawPred a)

def query (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) : String :=
  framedQuery (.tail μ p (keyOf a.val)) j

def target (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    PhysicalTile 3 String :=
  dlyRenderedTile j (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p
      (keyOf a.val))

/-- Only the two definitionally equal renderers and tile transforms unfold;
there is no stock expression in this generator identity. -/
theorem source_eq_generator (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    source μ p a j = GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
        (GlueLift.liftTile Tile.Construction.Family.F0DelayTagged.taggedSpell (raw μ p a))) := rfl

theorem raw_mem (μ : Mode) (p : Parity) (a : IdleState) :
    raw μ p a ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock := by
  apply (Tile.Construction.Passes.Delay.Inventory.mem_delayFamily_stock_iff _).mpr
  apply Or.inr
  exact Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Passes.Delay.StructuralRouteRoles.routeFamily
    ⟨(μ,p,⟨a.val,idle_live a⟩),.prefix (lastIndex a)⟩

/-- The actual normalized DELAY summand installs this exact physical tile. -/
theorem source_mem_U0 (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    source μ p a j ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  have htag : GlueLift.liftTile Tile.Construction.Family.F0DelayTagged.taggedSpell (raw μ p a) ∈
      Tile.Construction.Family.F0.taggedFamily.stock := by
    rw [Tile.Construction.Family.F0.tagged_stock]
    apply Finset.mem_union_left
    apply (Tile.Construction.Family.F0Four.mem_stock_iff _).mpr
    apply Or.inr ∘ Or.inl
    exact (Tile.Construction.Family.F0DelayTagged.mem_dlyTagged_iff _).mpr ⟨_,raw_mem μ p a,rfl⟩
  rw [Tile.Construction.Labels.Inventory.r5Inventory,Tile.Construction.Family.Inventory.mem_stock]
  refine ⟨Tile.Construction.Labels.Inventory.Fam.f j,?_⟩
  change source μ p a j ∈ (Tile.Construction.Family.F0.family j).stock
  rw [Tile.Construction.Family.F0.family_eq_base,
      Tile.Construction.Family.F0.mem_stock_baseFamily_iff]
  exact ⟨_,htag,(source_eq_generator μ p a j).symm⟩

/-- Every source serial constructor has at most two nonblank faces. -/
theorem source_cover (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    PortCover (source μ p a j) := by
  apply cover_lift
  apply cover_image
  apply cover_lift
  exact sourceSerial_cover _ _ _ _ _ _

/-- P5 deletes three-port forks; this two-port source cannot be an alias. -/
theorem source_not_delete6 (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 (source μ p a j) := by
  intro hd
  obtain ⟨k,b,_,he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hd
  exact not_cover_of_three _ (oldFork_three k b) (he ▸ source_cover μ p a j)

theorem source_mem_U5 (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    source μ p a j ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
  (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff _).mpr
    (Or.inl ⟨source_mem_U0 μ p a j,source_not_delete6 μ p a j⟩)

/-- Idle source labels contain no deleted deposit-excursion signature. -/
theorem source_not_E (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    source μ p a j ∉ E := by
  apply dlyRendered_not_E
  intro e ν q ph bit first final n h
  have hk := a.hk
  apply Tile.Construction.Passes.Delay.StructuralSerialReceivers.serialTile_ne_label
    (prefixPoints 31 0 (keyOf a.val)) (31,1,0)
    (.resetStart μ p (.live (keyOf a.val))) (prefixEdge μ p (keyOf a.val))
    (prefixFinal μ p (keyOf a.val)) (lastIndex a)
    (.route ν q (.deposit ph bit first final) (.excursionEdge n))
    (by simp) (by intro m; simp [hk,prefixEdge]) ?_ e h
  intro d g hf hg
  simp only [hk,prefixFinal,Option.some.injEq,Prod.mk.injEq] at hf
  obtain ⟨rfl,rfl⟩ := hf
  cases hg

theorem source_mem_star (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    source μ p a j ∈ starInventory.stock :=
  old_mem_star _ (source_mem_U5 μ p a j) (source_not_E μ p a j)

theorem raw_input (μ : Mode) (p : Parity) (a : IdleState) :
    raw μ p a (rawPred a) =
      some (if (lastIndex a).val = 0 then .resetStart μ p (.live (keyOf a.val))
        else prefixEdge μ p (keyOf a.val) ((lastIndex a).val-1)) :=
  Tile.Construction.Passes.Delay.SerialClassifier.serialTile_incoming_face _ _ _ _ _ _

theorem pred_nonblank (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    source μ p a j (pred a j) ≠ none := by
  simp only [source,pred,dlyRenderedTile_face,Equiv.symm_apply_apply,raw_input,
    Option.map_some,ne_eq,Option.some_ne_none,not_false_eq_true]

/-- The physical renderer and the boundary-query API use the same tail spelling. -/
private theorem rendered_tail_query (μ : Mode) (p : Parity) (k : DKey) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork,j) =
      framedQuery (.tail μ p k) j := rfl

end Tile.Construction.Orientation.DelayIdleTerminal

#print axioms Tile.Construction.Orientation.DelayIdleTerminal.source_mem_star
#print axioms Tile.Construction.Orientation.DelayIdleTerminal.pred_nonblank
