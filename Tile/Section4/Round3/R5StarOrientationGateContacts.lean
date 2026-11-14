/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationRetention
import Tile.Section4.Round3.GateClosed
import Tile.Section4.U4.DelayDepositRepairFibres

/-!
# All-stock contacts of the actual BGATE and BGATE_SIDE sources


The imported GateClosed theorem supplies the exact installed U5 SELECT
receiver. Its owning-family dependency uses SelectStoreSpelling.gateCheck on
the source slot/extras/option tables. This module introduces no table scan,
catalogue expansion, decision procedure, or stock evaluation. The existing
checked source-table dependency is retained explicitly, not re-proved here.

The new work transfers the singleton from U5 to U*: every new deposit face
comes from reset, tail, TRAVEL gate, or fresh source constructors, all of which
are disjoint from the BF SELECT launch. The installed SELECT receiver survives
E by its existing source-family DELAY-query exclusion.

Both actual gate source families have unconditional all-U* contact closure
into their installed even SELECT header role. The header role's own outgoing
contact closure is not asserted. This is not a whole-platform certificate.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationGateContacts

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Section4.U4
open DelayStructuralControl
open DelayDepositRepairStock DelayDepositRepairInternal
open R5StarOrientationProjection

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E
  DelayDepositRepairStock.N R5StarConstruction.simulator

def launchLabel (turn : Fin 4) : String :=
  FrozenFrames.label turn (FrozenBgateFrames.bfLaunch turn)

/-- The actual installed even SELECT LU, including the source BF index and
its registered physical recipe frame. -/
def header (turn : Fin 4) : PhysicalTile 3 String :=
  R5NativeSelectClassifier.renderSelect (MacroSeedR5Lane.sideIdx turn) false
    ((R5FamNativeSelected2.evenTable (MacroSeedR5Lane.sideIdx turn)).base.data.luTile
      (R5FamNativeSelected2.evenTable (MacroSeedR5Lane.sideIdx turn)).selS)

theorem totalFrame_eq_add (side outer : Fin 4) :
    FrozenBgateSideFrames.totalFrame side outer = side + outer := rfl

/-- Parameterized change of origin for the existing four-side theorem. -/
theorem shifted_frame (turn : Fin 4) :
    FrozenBgateSideFrames.totalFrame (turn + 2) 2 = turn := by
  have htwo : (2 : Fin 4) + 2 = 0 := rfl
  rw [totalFrame_eq_add, add_assoc, htwo, add_zero]

theorem shifted_turn (turn : Fin 4) : (2 : Fin 4) + (turn + 2) = turn := by
  calc
    (2 : Fin 4) + (turn + 2) = turn + ((2 : Fin 4) + 2) := by ac_rfl
    _ = turn := by
      rw [show (2 : Fin 4) + 2 = 0 from rfl, add_zero]

/-- Closed owning-source theorem; no global stock computation is introduced. -/
theorem owning_fibre (turn : Fin 4) :
    (FamilySelect.physicalFamily (MacroSeedR5Lane.sideIdx turn)).fibre zm
      (some (launchLabel turn)) = {header turn} := by
  have h := GateClosed.owning_cbp_fibre (turn + 2)
  -- Keep the complete dependent header projection behind a single function.
  change (FamilySelect.physicalFamily
      (MacroSeedR5Lane.sideIdx ((2 : Fin 4) + (turn + 2)))).fibre zm
    (some (launchLabel (FrozenBgateSideFrames.totalFrame (turn + 2) 2))) =
      {header ((2 : Fin 4) + (turn + 2))} at h
  rw [shifted_frame turn, shifted_turn turn] at h
  exact h

theorem U5_fibre (turn : Fin 4) :
    P5SeamRepair.r5InventorySeam.fibre zm
      (some (launchLabel turn)) = {header turn} := by
  have h := GateClosed.repaired_gate_fibre (turn + 2)
  change P5SeamRepair.r5InventorySeam.fibre zm
    (some (launchLabel (FrozenBgateSideFrames.totalFrame (turn + 2) 2))) =
      {header ((2 : Fin 4) + (turn + 2))} at h
  rw [shifted_frame turn, shifted_turn turn] at h
  exact h

theorem header_owning (turn : Fin 4) :
    header turn ∈
      (FamilySelect.physicalFamily (MacroSeedR5Lane.sideIdx turn)).stock := by
  have hm : header turn ∈
      (FamilySelect.physicalFamily (MacroSeedR5Lane.sideIdx turn)).fibre zm
        (some (launchLabel turn)) := by
    rw [owning_fibre]
    exact Finset.mem_singleton_self _
  exact (Family.mem_fibre.mp hm).1

theorem header_input (turn : Fin 4) :
    header turn zm = some (launchLabel turn) := by
  have hm : header turn ∈
      (FamilySelect.physicalFamily (MacroSeedR5Lane.sideIdx turn)).fibre zm
        (some (launchLabel turn)) := by
    rw [owning_fibre]
    exact Finset.mem_singleton_self _
  exact (Family.mem_fibre.mp hm).2

theorem header_member_U5 (turn : Fin 4) :
    header turn ∈ P5SeamRepair.r5InventorySeam.stock := by
  have hm : header turn ∈ P5SeamRepair.r5InventorySeam.fibre zm
      (some (launchLabel turn)) := by
    rw [U5_fibre]
    exact Finset.mem_singleton_self _
  exact (Inventory.mem_fibre.mp hm).1

/-- Source-family exclusion, not a family-disjointness assumption. -/
theorem header_not_E (turn : Fin 4) : header turn ∉ E := by
  intro hE
  obtain ⟨e, mode, parity, phase, bit, first, final, index, frame, hface⟩ :=
    DelayDepositSignature.E_has_dlyx _ hE
  have hm : header turn ∈
      (R5Inventory.r5Inventory.family
        (.cbp (MacroSeedR5Lane.sideIdx turn))).fibre e
      (some (DelayDepositP5Boundary.framedQuery
        (.excursion mode parity phase bit first final index) frame)) :=
    Family.mem_fibre.mpr ⟨header_owning turn, hface⟩
  have hempty :=
    (DelayDepositOldBoundary.nonF_foreign
      (.cbp (MacroSeedR5Lane.sideIdx turn)) trivial).1
      (.excursion mode parity phase bit first final index) frame e
  rw [hempty] at hm
  exact Finset.notMem_empty _ hm

theorem launch_first (turn : Fin 4) :
    (launchLabel turn).toList[0]? = some 'c' := by
  apply DelayDepositCatalogForeign.frame_char
  unfold FrozenBgateFrames.bfLaunch
  repeat (apply DelayDepositCatalogForeign.char_append)
  rfl

theorem fresh_ne_launch (a : DelayDepositRepairLabels.Fields)
    (frame turn : Fin 4) :
    DelayDepositRepairLabels.freshRendered a frame ≠ launchLabel turn := by
  intro heq
  have hchar := congrArg (fun text : String => text.toList[0]?) heq
  rw [freshRendered_first, launch_first] at hchar
  have hnat := congrArg Char.toNat (Option.some.inj hchar)
  cases hnat

theorem reset_ne_launch (a : Params) (frame turn : Fin 4) :
    DelayDepositRepairLabels.boundaryRendered
      (.resetStart a.1 a.2.1 (.live (key a))) frame ≠ launchLabel turn := by
  rw [DelayDepositBoundaryEncoding.boundary_reset]
  exact (DelayDepositCatalogForeign.bgate_launch turn).1
    (.reset a.1 a.2.1 (.live (key a))) frame turn

/-- The two actual final handoffs are a tail query or a normalized TRAVEL
launch. Their source labels are disjoint from the BF SELECT launch. -/
theorem final_ne_launch (a : Params) (frame turn : Fin 4)
    (d : Direction 3) (label : DelayStructuralCore.Label)
    (hfinal : DelayStructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
      some (d, label)) :
    DelayDepositRepairLabels.boundaryRendered label frame ≠ launchLabel turn := by
  obtain ⟨phase, bit, first, final, hkey⟩ := key_deposit a
  rw [hkey] at hfinal
  cases final with
  | false =>
    simp only [DelayStructuralRoutePrefix.prefixFinal] at hfinal
    have hlabel := congrArg Prod.snd (Option.some.inj hfinal)
    dsimp only [Prod.snd] at hlabel
    rw [← hlabel, DelayDepositBoundaryEncoding.boundary_tail]
    exact (DelayDepositCatalogForeign.bgate_launch turn).1
      (.tail a.1 a.2.1 (.deposit phase bit first false)) frame turn
  | true =>
    simp only [DelayStructuralRoutePrefix.prefixFinal] at hfinal
    have hlabel := congrArg Prod.snd (Option.some.inj hfinal)
    dsimp only [Prod.snd] at hlabel
    rw [← hlabel, DelayDepositRepairLabels.boundary_gate]
    exact (DelayDepositCatalogForeign.bgate_launch turn).2
      a.1 (uniformLaunch a.2.1 phase) ((1 : Fin 4) + frame) turn

/-- Stronger than the required -z exclusion: no new deposit face has this
BF label, at any source frame or query frame. -/
theorem newTile_ne_launch (a : Params) (frame turn : Fin 4)
    (i : Fin (newPoints a).length) (e : Direction 3) :
    newTile a frame i e ≠ some (launchLabel turn) := by
  intro hface
  rcases newTile_boundary_or_fresh a frame i e (launchLabel turn) hface with
    ⟨_, _, hreset⟩ | ⟨n, hfresh⟩ | ⟨d, label, hfinal, _, hboundary⟩
  · exact reset_ne_launch a frame turn hreset.symm
  · exact fresh_ne_launch (fields a n) frame turn hfresh.symm
  · exact final_ne_launch a frame turn d label hfinal hboundary.symm

theorem new_fibre_empty (turn : Fin 4) (e : Direction 3) :
    newFibre e (some (launchLabel turn)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro tile htile
  obtain ⟨hN, hface⟩ := (mem_newFibre _ _ tile).mp htile
  obtain ⟨a, frame, i, rfl⟩ := (mem_N_iff tile).mp hN
  exact newTile_ne_launch a frame turn i e hface

/-- The exact repaired full-stock launch fibre is unconditional. -/
theorem star_fibre (turn : Fin 4) :
    starInventory.fibre zm (some (launchLabel turn)) = {header turn} :=
  DelayDepositRepairFibres.star_singleton_retained zm _ _
    (U5_fibre turn) (header_not_E turn) (new_fibre_empty turn zm)

theorem header_member_star (turn : Fin 4) :
    header turn ∈ starInventory.stock :=
  old_mem_star _ (header_member_U5 turn) (header_not_E turn)

theorem header_nonblank (turn : Fin 4) :
    R5StarOutgoingSource.PaperStatic.nonblank (header turn) = true :=
  nonblank_of_face _ zm _ (header_input turn)

/-- Every actual initialized alias of the receiver has its designated
predecessor site occupied. No reachability filter is imposed. -/
theorem header_seed_occupied (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (position : Position 3) (turn : Fin 4)
    (hvalue : (R5StarConstruction.simulator code hcode hseed 0 []).seed position =
      some (header turn)) :
    ∃ tile, (R5StarConstruction.simulator code hcode hseed 0 []).seed
      (nbr position zm) = some tile :=
  R5StarOrientationSeed.occupied_of_input_ne_zp code hcode hseed position _ _ _
    hvalue (header_input turn) (by intro h; cases h)

/-- A concrete source role for the installed child, with its actual input.
Its outgoing-contact theorem is deliberately not included here. -/
noncomputable def childRole (turn : Fin 4) : R5StarOutgoingSource.PaperStatic.Tile :=
  ⟨header turn, (mem_nonblankStock_iff _).mpr
    ⟨header_member_star turn, header_nonblank turn⟩⟩

def childPred (_turn : Fin 4) : Direction 3 := zm

theorem child_input (turn : Fin 4) :
    ∃ label : String, (childRole turn).val (childPred turn) = some label :=
  ⟨launchLabel turn, header_input turn⟩

theorem child_seed_occupied (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (position : Position 3) (turn : Fin 4)
    (hvalue : (R5StarConstruction.simulator code hcode hseed 0 []).seed position =
      some (childRole turn).val) :
    ∃ tile, (R5StarConstruction.simulator code hcode hseed 0 []).seed
      (nbr position (childPred turn)) = some tile :=
  header_seed_occupied code hcode hseed position turn hvalue

/-- Every positive contact of the actual plain gate is its input or the
unique installed even SELECT child. The receiver ranges over the full U*. -/
theorem bgate_positive_contact (turn : Fin 4) (tile : PhysicalTile 3 String)
    (e : Direction 3) (hstock : tile ∈ starInventory.stock)
    (hpositive : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenBgateFrames.frameKey turn) tile e) :
    (e = R5StarOrientationGates.input turn ∧ ∃ label : String,
      FrozenBgateFrames.frameKey turn (R5StarOrientationGates.input turn) = some label ∧
      tile (R5StarOrientationGates.input turn).opposite = some label) ∨
    (tile = (childRole turn).val ∧ e.opposite = childPred turn) := by
  rcases R5StarOrientationGates.positive_contact turn tile e hstock hpositive with
    hinput | ⟨he, hfibre⟩
  · exact Or.inl hinput
  · change tile ∈ starInventory.fibre zm (some (launchLabel turn)) at hfibre
    rw [star_fibre] at hfibre
    exact Or.inr ⟨Finset.mem_singleton.mp hfibre, by rw [he] <;> rfl⟩

/-- The side gate's input label keeps the outer frame. Its child is indexed
by the source-defined total physical frame, never by the outer frame alone. -/
theorem bgate_side_positive_contact (side outer : Fin 4)
    (tile : PhysicalTile 3 String) (e : Direction 3)
    (hstock : tile ∈ starInventory.stock)
    (hpositive : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenBgateSideFrames.key side outer) tile e) :
    (e = FrozenBgateSideFrames.inputDir side outer ∧ ∃ label : String,
      FrozenBgateSideFrames.key side outer (FrozenBgateSideFrames.inputDir side outer) =
        some label ∧
      tile (FrozenBgateSideFrames.inputDir side outer).opposite = some label) ∨
    (tile = (childRole (FrozenBgateSideFrames.totalFrame side outer)).val ∧
      e.opposite = childPred (FrozenBgateSideFrames.totalFrame side outer)) := by
  obtain ⟨label, hsource, hother⟩ := positive_faces _ _ _ hpositive
  have hnonblank : FrozenBgateSideFrames.key side outer e ≠ none := by
    rw [hsource]
    exact Option.some_ne_none label
  rcases R5StarOrientationRetention.side_support side outer e hnonblank with hi | ho
  · exact Or.inl ⟨hi, label, by simpa only [hi] using hsource,
      by simpa only [hi] using hother⟩
  · subst e
    have heq : label = launchLabel (FrozenBgateSideFrames.totalFrame side outer) :=
      Option.some.inj
        (hsource.symm.trans (FrozenBgateSideFrames.key_launch side outer))
    have hopposite : (zp : Direction 3).opposite = zm := rfl
    have hfibre : tile ∈ starInventory.fibre zm
        (some (launchLabel (FrozenBgateSideFrames.totalFrame side outer))) :=
      Inventory.mem_fibre.mpr ⟨hstock, by simpa only [heq, hopposite] using hother⟩
    rw [star_fibre] at hfibre
    exact Or.inr ⟨Finset.mem_singleton.mp hfibre, rfl⟩

end Tile.Section4.Round3.R5StarOrientationGateContacts

#check Tile.Section4.Round3.R5StarOrientationGateContacts.star_fibre
#check Tile.Section4.Round3.R5StarOrientationGateContacts.bgate_positive_contact
#check Tile.Section4.Round3.R5StarOrientationGateContacts.bgate_side_positive_contact
#check Tile.Section4.Round3.R5StarOrientationGateContacts.child_seed_occupied
#print axioms Tile.Section4.Round3.R5StarOrientationGateContacts.star_fibre
#print axioms Tile.Section4.Round3.R5StarOrientationGateContacts.bgate_positive_contact
#print axioms Tile.Section4.Round3.R5StarOrientationGateContacts.bgate_side_positive_contact
#print axioms Tile.Section4.Round3.R5StarOrientationGateContacts.child_seed_occupied

