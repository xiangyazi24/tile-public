/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarOrientationSeed
public import Tile.Section4.U4.FrozenBgateSideFrames

@[expose] public section


/-!
# Smallest source family: BGATE and BGATE_SIDE

These are parameterized singleton generators, not an expanded stock census.
The actual BGATE input is rotated yp. FamiliesSmall's comment saying ym is
stale; the function and FrozenBgateFrames.sourceKey_input both say yp.

This file proves source coverage, nonblank inputs, the actual seed occupancy
base, P5 survival, and the exact remaining non-input fibre query. It does not
claim the CBP receiver fibre or full ExistsCertificate has been discharged.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationGates

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Section4.U4
open R5StarOrientationProjection

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E
  R5StarConstruction.simulator

def input (turn : Fin 4) : Direction 3 :=
  (FrameAction.dirPerm (QT.rhoPow turn.val)) yp

theorem rotation_zp (turn : Fin 4) :
    (FrameAction.dirPerm (QT.rhoPow turn.val)) zp = zp := by
  generalize QT.rhoPow turn.val = q
  cases q <;> rfl

theorem input_ne_zp (turn : Fin 4) : input turn ≠ zp := by
  intro h
  have h' : (FrameAction.dirPerm (QT.rhoPow turn.val)) yp =
      (FrameAction.dirPerm (QT.rhoPow turn.val)) zp := h.trans (rotation_zp turn).symm
  have bad : (yp : Direction 3) = zp := (FrameAction.dirPerm _).injective h'
  cases bad

theorem input_face (turn : Fin 4) :
    FrozenBgateFrames.frameKey turn (input turn) =
      some (FrozenFrames.label turn "c43-r1-RET:ret[D,gate]") :=
  FrozenBgateFrames.frameKey_input turn

theorem source_support (turn : Fin 4) (e : Direction 3)
    (h : FrozenBgateFrames.sourceKey turn e ≠ none) : e = yp ∨ e = zp := by
  rcases e with ⟨axis,sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [FrozenBgateFrames.sourceKey,FamiliesSmall.mk,xm,xp,ym,yp,zm,zp]

theorem support (turn : Fin 4) (e : Direction 3)
    (h : FrozenBgateFrames.frameKey turn e ≠ none) : e = input turn ∨ e = zp := by
  have hsource : FrozenBgateFrames.sourceKey turn
      ((FrameAction.dirPerm (QT.rhoPow turn.val)).symm e) ≠ none :=
    (DelayDepositRepairStock.map_ne_none (FrozenFrames.label turn) _).mp h
  rcases source_support turn _ hsource with hi | ho
  · exact Or.inl (by
      have he := congrArg (FrameAction.dirPerm (QT.rhoPow turn.val)) hi
      simpa only [Equiv.apply_symm_apply,input] using he)
  · exact Or.inr (by
      have he := congrArg (FrameAction.dirPerm (QT.rhoPow turn.val)) ho
      simpa only [Equiv.apply_symm_apply,rotation_zp] using he)

theorem catalog_stock (turn : Fin 4) :
    (R5Inventory.r5Inventory.family (.bgate turn)).stock =
      {FrozenBgateFrames.frameKey turn} := by
  by_cases hz : turn.val = 0
  · have ht : turn = 0 := Fin.ext hz
    subst turn
    change FamiliesSmall.bgateFamily.stock = {FrozenBgateFrames.frameKey 0}
    simp [FamiliesSmall.bgateFamily,Family.stock_ofList,
      FrozenBgateFrames.frameKey,FrozenBgateFrames.sourceKey_zero]
  · change (if turn.val = 0 then FamiliesSmall.bgateFamily else
      FrozenBgateFrames.family turn).stock = _
    rw [if_neg hz,FrozenBgateFrames.stock_family]

theorem member_U0 (turn : Fin 4) :
    FrozenBgateFrames.frameKey turn ∈ R5Inventory.r5Inventory.stock := by
  apply Inventory.mem_stock.mpr
  refine ⟨.bgate turn,?_⟩
  rw [catalog_stock]
  exact Finset.mem_singleton_self _

theorem not_delete6 (turn : Fin 4) :
    ¬ P5ForkReplacementDesign.Delete6 (FrozenBgateFrames.frameKey turn) := by
  intro hdelete
  obtain ⟨j,p,_,he⟩ := (P5SeamRepair.delete6_iff _).mp hdelete
  have hcover : DelayDepositRepairStock.PortCover (FrozenBgateFrames.frameKey turn) :=
    ⟨input turn,zp,support turn⟩
  rw [he] at hcover
  exact DelayDepositRepairStock.not_cover_of_three _
    (DelayDepositRepairStock.oldFork_three j p) hcover

theorem seam_unchanged (turn : Fin 4) :
    P5SeamRepair.seamRepairAll (FrozenBgateFrames.frameKey turn) =
      FrozenBgateFrames.frameKey turn :=
  P5SeamRepair.seamRepairAll_of_not_delete6 _ (not_delete6 turn)

theorem member_U5 (turn : Fin 4) :
    FrozenBgateFrames.frameKey turn ∈ P5SeamRepair.r5InventorySeam.stock :=
  (P5SeamRepair.mem_r5InventorySeam_stock_iff _).mpr
    (Or.inl ⟨member_U0 turn,not_delete6 turn⟩)

/-- The remaining DELAY deletion question is stated exactly, not silently
assumed from the old catalog membership proof. -/
theorem member_star_iff (turn : Fin 4) :
    FrozenBgateFrames.frameKey turn ∈ DelayDepositRepairStock.starInventory.stock ↔
      FrozenBgateFrames.frameKey turn ∉ DelayDepositRepairStock.E := by
  constructor
  · intro hstock hdeleted
    exact DelayDepositRepairStock.deleted_not_mem_star _ hdeleted hstock
  · exact DelayDepositRepairStock.old_mem_star _ (member_U5 turn)

theorem nonblank (turn : Fin 4) :
    R5StarOutgoingSource.PaperStatic.nonblank (FrozenBgateFrames.frameKey turn) = true :=
  nonblank_of_face _ (input turn) _ (input_face turn)

/-- The full input fibre is left unrestricted; the sole non-input contact
is the precise upward SELECT launch query to be resolved by the CBP package. -/
theorem positive_contact (turn : Fin 4) (tile : PhysicalTile 3 String)
    (e : Direction 3)
    (hstock : tile ∈ DelayDepositRepairStock.starInventory.stock)
    (hpositive : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenBgateFrames.frameKey turn) tile e) :
    (e = input turn ∧ ∃ label : String,
      FrozenBgateFrames.frameKey turn (input turn) = some label ∧
      tile (input turn).opposite = some label) ∨
    (e = zp ∧ tile ∈ DelayDepositRepairStock.starInventory.fibre zm
      (some (FrozenFrames.label turn (FrozenBgateFrames.bfLaunch turn)))) := by
  obtain ⟨label,hsource,hother⟩ := positive_faces _ _ _ hpositive
  have hnonblank : FrozenBgateFrames.frameKey turn e ≠ none := by
    rw [hsource]
    exact Option.some_ne_none label
  rcases support turn e hnonblank with hi | ho
  · exact Or.inl ⟨hi,label,by simpa only [hi] using hsource,
      by simpa only [hi] using hother⟩
  · subst e
    have heq : label = FrozenFrames.label turn (FrozenBgateFrames.bfLaunch turn) :=
      Option.some.inj (hsource.symm.trans (FrozenBgateFrames.frameKey_launch turn))
    refine Or.inr ⟨rfl,?_⟩
    have hopposite : (zp : Direction 3).opposite = zm := rfl
    exact Inventory.mem_fibre.mpr ⟨hstock,by simpa only [heq,hopposite] using hother⟩

theorem seed_occupied (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (position : Position 3) (turn : Fin 4)
    (hvalue : (R5StarConstruction.simulator code hcode hseed 0 []).seed position =
      some (FrozenBgateFrames.frameKey turn)) :
    ∃ tile, (R5StarConstruction.simulator code hcode hseed 0 []).seed
      (nbr position (input turn)) = some tile :=
  R5StarOrientationSeed.occupied_of_input_ne_zp code hcode hseed position _ _ _
    hvalue (input_face turn) (input_ne_zp turn)

/-! BGATE_SIDE uses the source's combined side/outer rotation, never outer
rotation alone. Its input label is tagged only by the outer frame. -/

theorem side_nonblank (side turn : Fin 4) :
    R5StarOutgoingSource.PaperStatic.nonblank (FrozenBgateSideFrames.key side turn) = true :=
  nonblank_of_face _ (FrozenBgateSideFrames.inputDir side turn) _
    (FrozenBgateSideFrames.key_input side turn)

theorem side_catalog_stock (side turn : Fin 4) :
    (R5Inventory.r5Inventory.family (.bgateSide side turn)).stock =
      {FrozenBgateSideFrames.key side turn} :=
  FrozenBgateSideFrames.stock_family side turn

theorem side_seed_occupied (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (position : Position 3) (side turn : Fin 4)
    (hvalue : (R5StarConstruction.simulator code hcode hseed 0 []).seed position =
      some (FrozenBgateSideFrames.key side turn)) :
    ∃ tile, (R5StarConstruction.simulator code hcode hseed 0 []).seed
      (nbr position (FrozenBgateSideFrames.inputDir side turn)) = some tile :=
  R5StarOrientationSeed.occupied_of_input_ne_zp code hcode hseed position _ _ _
    hvalue (FrozenBgateSideFrames.key_input side turn)
    (FrozenBgateSideFrames.inputDir_ne_zp side turn)

end Tile.Section4.Round3.R5StarOrientationGates

#check Tile.Section4.Round3.R5StarOrientationGates.positive_contact
#check Tile.Section4.Round3.R5StarOrientationGates.seed_occupied
#print axioms Tile.Section4.Round3.R5StarOrientationGates.positive_contact
#print axioms Tile.Section4.Round3.R5StarOrientationGates.seed_occupied
