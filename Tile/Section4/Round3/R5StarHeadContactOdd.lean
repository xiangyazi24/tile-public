/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarHeadOwnershipOdd
import Tile.Section4.Round3.R5StarHeadNewExclusion
import Tile.Section4.Round3.R5StarHeadCoreLN
import Tile.Section4.Round3.R5StarHeadBaseExtras

/-!
# Exact odd HEAD output receiver and all-U* contact closure

The complete Z10B seed/drop/core base is covered,
all 21 old families are covered, P5 repairs are included, E is subtracted,
and every face of every new DELAY role is excluded.

The conclusion is an actual singleton fibre and an actual LN input-role
classification. It has no source-cover, ownership, route-exemption or fibre
assumption. It covers odd ordinary HEADs in every installed frame. It does
not claim the even-HEAD case or a complete orientation certificate.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarHeadContactOdd

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralReader Q6StructuralSpelling Q6StructuralStationRoute
open R5StarOutgoingSource.PaperStatic R5StarOrientationHeads
open OwnedFrame

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E
  DelayDepositRepairStock.N

/-- Exact LN0 fibre of the actual complete frame-zero Z10B base. -/
theorem base_ln_fibre (s : Q6StructuralState.State) (b : Bool) :
    Z10BStructural.base.fibre xm (some (labelSpell (lnPort s))) =
      {physicalSpell (readerTile true s b .ln)} := by
  calc
    _ = Z10BStructuralCore.coreFamily.fibre xm (some (labelSpell (lnPort s))) := by
      simp only [Z10BStructural.base, Family.fibre_union,
        R5StarHeadBaseExtras.seed_ln_fibre_empty s xm,
        R5StarHeadBaseExtras.drop_ln_fibre_empty s xm, Finset.empty_union]
    _ = _ := R5StarHeadCoreLN.core_ln_fibre s b

theorem base_ln_receiver_unique (s : Q6StructuralState.State) (b : Bool)
    (t : PhysicalTile 3 String) (ht : t ∈ Z10BStructural.base.stock)
    (hf : t xm = some (labelSpell (lnPort s))) :
    t = physicalSpell (readerTile true s b .ln) := by
  have hm := Family.mem_fibre.mpr ⟨ht,hf⟩
  rw [base_ln_fibre s b] at hm
  exact Finset.mem_singleton.mp hm

def receiverBase : PhysicalTile 3 String :=
  physicalSpell (readerTile true .head false .ln)

def receiver (turn : Fin 4) : PhysicalTile 3 String :=
  FrozenFrames.tile turn receiverBase

def receiverPred (turn : Fin 4) : Direction 3 := turnJ turn xm

theorem receiverBase_input : receiverBase xm = some (outputLabel true) := rfl

theorem receiverBase_output :
    receiverBase xp = some (labelSpell (.north (.ln true .head 1))) := rfl

theorem receiverBase_support (e : Direction 3) (h : receiverBase e ≠ none) :
    e = xm ∨ e = xp := by
  by_cases hi : e = xm
  · exact Or.inl hi
  by_cases ho : e = xp
  · exact Or.inr ho
  exfalso
  apply h
  simp [receiverBase, physicalSpell, readerTile, rawTile,
    Q6StructuralTransition.hasTail, hi, ho]

theorem receiverBase_closed (e : Direction 3) (l : String)
    (h : receiverBase e = some l) : SourceLabelGrammar.Closed l := by
  have hn : receiverBase e ≠ none := by
    rw [h]
    exact Option.some_ne_none l
  rcases receiverBase_support e hn with hi | ho
  · subst e
    have hl : l = outputLabel true := Option.some.inj (h.symm.trans receiverBase_input)
    rw [hl] <;> rfl
  · subst e
    have hl : l = labelSpell (.north (.ln true .head 1)) :=
      Option.some.inj (h.symm.trans receiverBase_output)
    rw [hl] <;> rfl

theorem receiver_support (turn : Fin 4) (e : Direction 3)
    (h : receiver turn e ≠ none) : e = receiverPred turn ∨ e = output turn := by
  have hb : receiverBase ((turnJ turn).symm e) ≠ none :=
    (DelayDepositRepairStock.map_ne_none (FrozenFrames.label turn) _).mp h
  rcases receiverBase_support _ hb with hi | ho
  · left
    have he := congrArg (turnJ turn) hi
    simpa only [Equiv.apply_symm_apply, receiverPred] using he
  · right
    have he := congrArg (turnJ turn) ho
    simpa only [Equiv.apply_symm_apply, output] using he

theorem receiver_input (turn : Fin 4) :
    receiver turn (receiverPred turn) =
      some (FrozenFrames.label turn (outputLabel true)) := by
  change FrozenFrames.tile turn receiverBase (turnJ turn xm) = _
  rw [tile_face, receiverBase_input] <;> rfl

theorem receiverPred_eq_opposite (turn : Fin 4) :
    receiverPred turn = (output turn).opposite := turnJ_opp turn xp

theorem receiverBase_member : receiverBase ∈ Z10BStructural.base.stock := by
  have hm : receiverBase ∈ Z10BStructural.base.fibre xm
      (some (labelSpell (lnPort .head))) := by
    rw [base_ln_fibre .head false]
    exact Finset.mem_singleton_self _
  exact (Family.mem_fibre.mp hm).1

theorem receiver_member_U0 (turn : Fin 4) :
    receiver turn ∈ R5Inventory.r5Inventory.stock := by
  apply Inventory.mem_stock.mpr
  refine ⟨.z10b turn, ?_⟩
  exact (OwnedZ10B.z10b_stock turn _).mpr ⟨receiverBase,receiverBase_member,rfl⟩

theorem receiver_not_delete6 (turn : Fin 4) :
    ¬ P5ForkReplacementDesign.Delete6 (receiver turn) := by
  intro hd
  obtain ⟨j,p,_,he⟩ := (P5SeamRepair.delete6_iff _).mp hd
  have hc : DelayDepositRepairStock.PortCover (receiver turn) :=
    ⟨receiverPred turn,output turn,receiver_support turn⟩
  rw [he] at hc
  exact DelayDepositRepairStock.not_cover_of_three _
    (DelayDepositRepairStock.oldFork_three j p) hc

theorem receiver_member_U5 (turn : Fin 4) :
    receiver turn ∈ P5SeamRepair.r5InventorySeam.stock :=
  (P5SeamRepair.mem_r5InventorySeam_stock_iff _).mpr
    (Or.inl ⟨receiver_member_U0 turn,receiver_not_delete6 turn⟩)

theorem receiver_not_E (turn : Fin 4) : receiver turn ∉ DelayDepositRepairStock.E :=
  R5StarOrientationRetention.frozen_closed_not_E receiverBase receiverBase_closed turn

theorem receiver_member_star (turn : Fin 4) :
    receiver turn ∈ DelayDepositRepairStock.starInventory.stock :=
  DelayDepositRepairStock.old_mem_star _ (receiver_member_U5 turn) (receiver_not_E turn)

theorem receiverPred_ne_zp (turn : Fin 4) : receiverPred turn ≠ zp := by
  intro h
  have he : turnJ turn xm = turnJ turn zp :=
    h.trans (R5StarOrientationGates.rotation_zp turn).symm
  have hbad : (xm : Direction 3) = zp := (turnJ turn).injective he
  cases hbad

theorem receiver_nonblank (turn : Fin 4) :
    R5StarOutgoingSource.PaperStatic.nonblank (receiver turn) = true :=
  R5StarOrientationProjection.nonblank_of_face _ (receiverPred turn) _ (receiver_input turn)

/-- The actual initial base holds every initialized LN alias at its
source-designated input; no reachability filter is imposed. -/
theorem receiver_seed_occupied (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (position : Position 3) (turn : Fin 4)
    (hvalue : (R5StarConstruction.simulator code hcode hseed 0 []).seed position =
      some (receiver turn)) :
    ∃ tile, (R5StarConstruction.simulator code hcode hseed 0 []).seed
      (nbr position (receiverPred turn)) = some tile :=
  R5StarOrientationSeed.occupied_of_input_ne_zp code hcode hseed position _ _ _
    hvalue (receiver_input turn) (receiverPred_ne_zp turn)

/-- Concrete LN child with actual U* membership and a nonblank input.
Its own outgoing-contact classification is a separate obligation. -/
noncomputable def childRole (turn : Fin 4) : R5StarOutgoingSource.PaperStatic.Tile :=
  ⟨receiver turn, (R5StarOrientationProjection.mem_nonblankStock_iff _).mpr
    ⟨receiver_member_star turn,receiver_nonblank turn⟩⟩

def childPred (turn : Fin 4) : Direction 3 := receiverPred turn

theorem child_input (turn : Fin 4) :
    ∃ label : String, (childRole turn).val (childPred turn) = some label :=
  ⟨FrozenFrames.label turn (outputLabel true),receiver_input turn⟩

theorem child_seed_occupied (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (position : Position 3) (turn : Fin 4)
    (hvalue : (R5StarConstruction.simulator code hcode hseed 0 []).seed position =
      some (childRole turn).val) :
    ∃ tile, (R5StarConstruction.simulator code hcode hseed 0 []).seed
      (nbr position (childPred turn)) = some tile :=
  receiver_seed_occupied code hcode hseed position turn hvalue

theorem U5_receiver_unique (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ P5SeamRepair.r5InventorySeam.stock)
    (hf : t (output turn).opposite =
      some (FrozenFrames.label turn (outputLabel true))) : t = receiver turn := by
  obtain ⟨y,hy,he,hinput⟩ := R5StarHeadOwnershipOdd.receiver_source turn t ht hf
  have hy' : y = receiverBase := base_ln_receiver_unique .head false y hy hinput
  exact he.trans (congrArg (FrozenFrames.tile turn) hy')

/-- Whole repaired-stock classification, including the added N summand. -/
theorem star_receiver_unique (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : t (output turn).opposite =
      some (FrozenFrames.label turn (outputLabel true))) : t = receiver turn := by
  rcases (DelayDepositRepairStock.mem_star_iff t).mp ht with ⟨hold,_⟩ | hnew
  · exact U5_receiver_unique turn t hold hf
  · exact False.elim (R5StarHeadNewExclusion.N_no_head true turn t hnew
      (output turn).opposite hf)

/-- The exact opposite fibre in U*, with survival and actual membership
proved rather than postulated. -/
theorem star_head_output_fibre (turn : Fin 4) :
    DelayDepositRepairStock.starInventory.fibre (output turn).opposite
      (some (FrozenFrames.label turn (outputLabel true))) = {receiver turn} := by
  ext t
  simp only [Inventory.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact star_receiver_unique turn t ht hf
  · intro he
    subst t
    refine ⟨receiver_member_star turn, ?_⟩
    rw [← receiverPred_eq_opposite]
    exact receiver_input turn

/-- Every positive contact from an odd ordinary HEAD either uses its
designated input, or meets the genuine LN input role on the opposite face.
The target quantifier ranges over the entire actual U* stock. -/
theorem positive_contact (turn : Fin 4) (t : PhysicalTile 3 String)
    (e : Direction 3) (ht : t ∈ DelayDepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw
      (ordinaryHead true turn) t e) :
    e = zm ∨ (t = receiver turn ∧ receiverPred turn = e.opposite) := by
  obtain ⟨g,hu,hv⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  have hn : ordinaryHead true turn e ≠ none := by
    rw [hu]
    exact Option.some_ne_none g
  rcases support true turn e hn with hi | ho
  · exact Or.inl hi
  · subst e
    have hg : g = FrozenFrames.label turn (outputLabel true) :=
      Option.some.inj (hu.symm.trans (output_face true turn))
    refine Or.inr ⟨star_receiver_unique turn t ht ?_, receiverPred_eq_opposite turn⟩
    simpa only [hg] using hv

/-- Paper-facing form retains the actual matching input contact or names
the installed LN child and its opposite designated predecessor. -/
theorem source_positive_contact (turn : Fin 4) (t : PhysicalTile 3 String)
    (e : Direction 3) (ht : t ∈ DelayDepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw
      (ordinaryHead true turn) t e) :
    (e = zm ∧ ∃ label : String, ordinaryHead true turn zm = some label ∧
      t zm.opposite = some label) ∨
    (t = (childRole turn).val ∧ e.opposite = childPred turn) := by
  rcases positive_contact turn t e ht hpos with hi | ⟨htile,hpred⟩
  · obtain ⟨g,hu,hv⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
    subst e
    exact Or.inl ⟨rfl,g,hu,hv⟩
  · exact Or.inr ⟨htile,hpred.symm⟩

end Tile.Section4.Round3.R5StarHeadContactOdd

#check Tile.Section4.Round3.R5StarHeadContactOdd.star_head_output_fibre
#check Tile.Section4.Round3.R5StarHeadContactOdd.positive_contact
#check Tile.Section4.Round3.R5StarHeadContactOdd.source_positive_contact
#check Tile.Section4.Round3.R5StarHeadContactOdd.child_seed_occupied
#print axioms Tile.Section4.Round3.R5StarHeadContactOdd.star_head_output_fibre
#print axioms Tile.Section4.Round3.R5StarHeadContactOdd.positive_contact
#print axioms Tile.Section4.Round3.R5StarHeadContactOdd.source_positive_contact
#print axioms Tile.Section4.Round3.R5StarHeadContactOdd.child_seed_occupied
