/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayDepositRepairContacts
public import Tile.Section4.Round3.R5StarOrientationProjection
public import Tile.Section4.U4.DelayStructuralContinuingIndexed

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

namespace Tile.Section4.Round3.R5StarOrientationDelayIdleTerminal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open DelayStructuralControl DelayStructuralCore
open DelayStructuralRouteGeometry DelayStructuralRoutePrefix
open DelayStructuralPrefixReceivers
open DelayDepositFBoundary DelayDepositP5Boundary
open DelayDepositRepairStock
open DelayDepositRepairInternal (frame_opposite)

attribute [local irreducible] Inventory.stock Family.stock
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.E
  DelayDepositRepairStock.N DelayDepositRepairStock.starInventory

/-- The exact actual-state/phase equation remains part of the generator
domain. Its canonical constructor is `⟨s, ph, hk⟩`. -/
structure IdleState where
  val : DState
  ph : Nat
  hk : keyOf val = .idle ph

theorem idle_live (a : IdleState) : (keyOf a.val).live = true := by
  simp only [a.hk,DKey.live]

theorem idle_continuing (a : IdleState) :
    DelayStructuralWest.continuing (keyOf a.val) = true := by
  simp only [a.hk,DelayStructuralWest.continuing]

def lastIndex (a : IdleState) : Fin (prefixPoints 31 0 (keyOf a.val)).length :=
  ⟨(prefixPoints 31 0 (keyOf a.val)).length - 1, by
    have hp := DelayStructuralRouteEntry.prefixPoints_pos 31 0 (keyOf a.val) (idle_live a)
    omega⟩

theorem lastIndex_end (a : IdleState) :
    (lastIndex a).val + 1 = (prefixPoints 31 0 (keyOf a.val)).length := by
  have hp := DelayStructuralRouteEntry.prefixPoints_pos 31 0 (keyOf a.val) (idle_live a)
  dsimp only [lastIndex]
  omega

def raw (μ : Mode) (p : Parity) (a : IdleState) : PhysicalTile 3 Label :=
  prefixTile μ p (keyOf a.val) 31 0 (lastIndex a)

def rawPred (a : IdleState) : Direction 3 :=
  prefixIncoming (keyOf a.val) (lastIndex a)

def source (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    PhysicalTile 3 String := dlyRenderedTile j (raw μ p a)

def pred (a : IdleState) (j : Fin 4) : Direction 3 :=
  (FrameAction.standard String).rotDir j (rawPred a)

def output (j : Fin 4) : Direction 3 :=
  (FrameAction.standard String).rotDir j xm

def query (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) : String :=
  framedQuery (.tail μ p (keyOf a.val)) j

def target (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    PhysicalTile 3 String :=
  dlyRenderedTile j (DelayStructuralRouteContinuation.tailForkTile μ p (keyOf a.val))

def targetPred (j : Fin 4) : Direction 3 :=
  (FrameAction.standard String).rotDir j xp

/-- Only the two definitionally equal renderers and tile transforms unfold;
there is no stock expression in this generator identity. -/
theorem source_eq_generator (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    source μ p a j = GlueLift.liftTile FamilyF0TaggedCore.render
      ((FrameAction.standard String).rotateTile j
        (GlueLift.liftTile FamilyF0DelayTagged.taggedSpell (raw μ p a))) := rfl

theorem raw_mem (μ : Mode) (p : Parity) (a : IdleState) :
    raw μ p a ∈ DelayStructuralInventory.delayFamily.stock := by
  apply (DelayStructuralInventory.mem_delayFamily_stock_iff _).mpr
  apply Or.inr
  exact Family.gen_mem_stock DelayStructuralRouteRoles.routeFamily
    ⟨(μ,p,⟨a.val,idle_live a⟩),.prefix (lastIndex a)⟩

/-- The actual normalized DELAY summand installs this exact physical tile. -/
theorem source_mem_U0 (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    source μ p a j ∈ R5Inventory.r5Inventory.stock := by
  have htag : GlueLift.liftTile FamilyF0DelayTagged.taggedSpell (raw μ p a) ∈
      FamilyF0Structural.taggedFamily.stock := by
    rw [FamilyF0Structural.tagged_stock]
    apply Finset.mem_union_left
    apply (FamilyF0FourStructural.mem_stock_iff _).mpr
    apply Or.inr ∘ Or.inl
    exact (FamilyF0DelayTagged.mem_dlyTagged_iff _).mpr ⟨_,raw_mem μ p a,rfl⟩
  rw [R5Inventory.r5Inventory,Inventory.mem_stock]
  refine ⟨R5Inventory.Fam.f j,?_⟩
  change source μ p a j ∈ (FamilyF0Structural.family j).stock
  rw [FamilyF0Structural.family_eq_base,FamilyF0Structural.mem_stock_baseFamily_iff]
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
    ¬ P5ForkReplacementDesign.Delete6 (source μ p a j) := by
  intro hd
  obtain ⟨k,b,_,he⟩ := (P5SeamRepair.delete6_iff _).mp hd
  exact not_cover_of_three _ (oldFork_three k b) (he ▸ source_cover μ p a j)

theorem source_mem_U5 (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    source μ p a j ∈ P5SeamRepair.r5InventorySeam.stock :=
  (P5SeamRepair.mem_r5InventorySeam_stock_iff _).mpr
    (Or.inl ⟨source_mem_U0 μ p a j,source_not_delete6 μ p a j⟩)

/-- Idle source labels contain no deleted deposit-excursion signature. -/
theorem source_not_E (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    source μ p a j ∉ E := by
  apply dlyRendered_not_E
  intro e ν q ph bit first final n h
  have hk := a.hk
  apply DelayStructuralSerialReceivers.serialTile_ne_label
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
  DelayStructuralSerialClassifier.serialTile_incoming_face _ _ _ _ _ _

theorem pred_nonblank (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    source μ p a j (pred a j) ≠ none := by
  simp only [source,pred,dlyRenderedTile_face,Equiv.symm_apply_apply,raw_input,
    Option.map_some,ne_eq,Option.some_ne_none,not_false_eq_true]

/-- This uses source geometry only: the fork site is a fresh successor,
whereas the actual predecessor site belongs to the previous prefix cut. -/
theorem raw_ports_distinct (μ : Mode) (p : Parity) (a : IdleState) :
    xm ≠ rawPred a := by
  let i := lastIndex a
  have hi : i.val+1 = DelayStructuralPrefixIndexed.count a.val := lastIndex_end a
  have hsub := DelayStructuralContinuingIndexed.prefix_occupied_subset μ p a.val i.val
    (by have := i.isLt; omega)
  have hgeo : nbr (DelayStructuralContinuingIndexed.sourceMove μ p a.val i.val).1 xm =
      (DelayStructuralContinuingIndexed.sourceMove μ p a.val (i.val+1)).1 := by
    rw [DelayStructuralContinuingIndexed.last_position μ p a.val (idle_continuing a) i hi,
      hi,DelayStructuralContinuingIndexed.source_fork]
    change nbr (Tile.Checker.TreeStock.pos 32 8 5) xm = Tile.Checker.TreeStock.pos 31 8 5
    funext axis
    fin_cases axis <;> rfl
  have hocc : nbr (DelayStructuralContinuingIndexed.sourceMove μ p a.val i.val).1
      (rawPred a) ∈ DelayStructuralContinuingIndexed.occupied μ p a.val i.val := by
    rw [DelayStructuralContinuingIndexed.source_prefix μ p a.val i.val i.isLt,
      DelayStructuralPrefixIndexed.sourceMove_at μ p a.val i]
    exact hsub (DelayStructuralPrefixIndexed.predecessor_occupied μ p a.val (idle_live a) i)
  intro hh
  rw [←hh,hgeo] at hocc
  exact DelayStructuralContinuingIndexed.future_vacant μ p a.val (idle_continuing a)
    i.val (i.val+1) (by omega) (by omega) hocc

theorem raw_output (μ : Mode) (p : Parity) (a : IdleState) :
    raw μ p a xm = some (.route μ p (keyOf a.val) .tailFork) := by
  apply DelayStructuralSerialClassifier.serialTile_final_out
  · have he := lastIndex_end a
    omega
  · simp only [a.hk,prefixFinal]
  · exact (raw_ports_distinct μ p a).symm

/-- The physical renderer and the boundary-query API use the same tail spelling. -/
private theorem rendered_tail_query (μ : Mode) (p : Parity) (k : DKey) (j : Fin 4) :
    FamilyF0DelayTagged.render (DelayStructuralSpelling.routeSpell μ p k .tailFork,j) =
      framedQuery (.tail μ p k) j := rfl

theorem source_output (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    source μ p a j (output j) = some (query μ p a j) := by
  simp only [source,output,dlyRenderedTile_face,Equiv.symm_apply_apply,
    raw_output,Option.map_some,DelayDepositBoundaryEncoding.boundary_tail,query,
    rendered_tail_query]

theorem target_pred_opposite (j : Fin 4) : targetPred j = (output j).opposite := by
  change (FrameAction.standard String).rotDir j xm.opposite =
    ((FrameAction.standard String).rotDir j xm).opposite
  exact frame_opposite j xm

/-- This is the complete installed fibre, after P5 and global E/N repair. -/
theorem star_receiver_fibre (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    starInventory.fibre (targetPred j) (some (query μ p a j)) = {target μ p a j} :=
  DelayDepositRepairFibres.continuing_tail_fibre j μ p a.val (idle_continuing a)

theorem target_mem_and_input (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    target μ p a j ∈ starInventory.stock ∧
      target μ p a j (targetPred j) = some (query μ p a j) := by
  apply Inventory.mem_fibre.mp
  rw [star_receiver_fibre]
  exact Finset.mem_singleton_self _

theorem actual_unit_contact (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    source μ p a j ∈ starInventory.stock ∧ target μ p a j ∈ starInventory.stock ∧
      bondStrength R5Platform.glue.interactionLaw (source μ p a j) (target μ p a j)
        (output j) = 1 := by
  refine ⟨source_mem_star μ p a j,(target_mem_and_input μ p a j).1,?_⟩
  apply DelayDepositRepairContacts.unit_bond_of_faces _ _ _ _ (source_output μ p a j)
  rw [←target_pred_opposite]
  exact (target_mem_and_input μ p a j).2

/-- Every native non-input face of the actual final source occurrence is
its tail output. The terminal index is never enumerated. -/
theorem raw_noninput (μ : Mode) (p : Parity) (a : IdleState)
    (e : Direction 3) (g : Label) (hf : raw μ p a e = some g)
    (hne : e ≠ rawPred a) : e = xm := by
  rcases DelayStructuralSerialClassifier.serialTile_face_cases
    (prefixPoints 31 0 (keyOf a.val)) (31,1,0) (.resetStart μ p (.live (keyOf a.val)))
    (prefixEdge μ p (keyOf a.val)) (prefixFinal μ p (keyOf a.val))
    (lastIndex a) e g hf with ⟨he,_⟩ | ⟨hi,_,_⟩ | ⟨_,hfinal⟩
  · exact False.elim (hne he)
  · have he := lastIndex_end a
    omega
  · simp only [a.hk,prefixFinal,Option.some.injEq,Prod.mk.injEq] at hfinal
    exact hfinal.1.symm

/-- All positive contacts of these actual producers, against arbitrary U*
receivers, are incoming or have the exact installed tail-fork predecessor. -/
theorem source_positive_contact (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock) (e : Direction 3)
    (hb : 0 < bondStrength R5Platform.glue.interactionLaw (source μ p a j) u e) :
    e = pred a j ∨ u = target μ p a j ∧ targetPred j = e.opposite := by
  by_cases hin : e = pred a j
  · exact Or.inl hin
  · right
    obtain ⟨l,hs,hr⟩ := R5StarOrientationProjection.positive_faces _ _ _ hb
    obtain ⟨d,rfl⟩ := ((FrameAction.standard String).rotDir j).surjective e
    have hs' := hs
    change dlyRenderedTile j (raw μ p a) ((FrameAction.standard String).rotDir j d) = some l at hs'
    rw [dlyRenderedTile_face] at hs'
    simp only [Equiv.symm_apply_apply] at hs'
    obtain ⟨g,hg,_⟩ := Option.map_eq_some_iff.mp hs'
    have hd : d ≠ rawPred a := by
      intro h
      exact hin (congrArg ((FrameAction.standard String).rotDir j) h)
    have he := raw_noninput μ p a d g hg hd
    subst d
    have hl : l = query μ p a j :=
      Option.some.inj (hs.symm.trans (source_output μ p a j))
    have hm : u ∈ starInventory.fibre (targetPred j) (some (query μ p a j)) := by
      apply Inventory.mem_fibre.mpr
      refine ⟨hu,?_⟩
      rw [target_pred_opposite]
      simpa only [hl,output] using hr
    rw [star_receiver_fibre] at hm
    exact ⟨Finset.mem_singleton.mp hm,target_pred_opposite j⟩

end Tile.Section4.Round3.R5StarOrientationDelayIdleTerminal

#print axioms Tile.Section4.Round3.R5StarOrientationDelayIdleTerminal.source_mem_star
#print axioms Tile.Section4.Round3.R5StarOrientationDelayIdleTerminal.pred_nonblank
#print axioms Tile.Section4.Round3.R5StarOrientationDelayIdleTerminal.actual_unit_contact
#print axioms Tile.Section4.Round3.R5StarOrientationDelayIdleTerminal.source_positive_contact
