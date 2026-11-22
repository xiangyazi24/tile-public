/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Orientation.Seed
public import Tile.Construction.Frames.FrozenBgateSides

@[expose] public section


/-!
# Smallest source family: BGATE and BGATE_SIDE

These are parameterized singleton generators, not an expanded stock census.
The actual BGATE input is rotated yp. FamiliesSmall's comment saying ym is
stale; the function and Tile.Construction.Frames.FrozenBgate.sourceKey_input both say yp.

This file proves source coverage, nonblank inputs, the actual seed occupancy
base, P5 survival, and the exact remaining non-input fibre query. It does not
claim the CBP receiver fibre or full ExistsCertificate has been discharged.
-/
set_option autoImplicit false

namespace Tile.Construction.Orientation.Gates

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Construction.Orientation.Projection

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Platform.Construction.simulator

def input (turn : Fin 4) : Direction 3 :=
  (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow turn.val)) yp

theorem rotation_zp (turn : Fin 4) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow turn.val))
        zp = zp := by
  generalize Tile.Construction.Native.QT.rhoPow turn.val = q
  cases q <;> rfl

theorem input_ne_zp (turn : Fin 4) : input turn ≠ zp := by
  intro h
  have h' : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow turn.val)) yp =
      (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow turn.val))
          zp := h.trans (rotation_zp turn).symm
  have bad : (yp : Direction 3) = zp := (Tile.Construction.Family.FrameAction.dirPerm _).injective
      h'
  cases bad

theorem input_face (turn : Fin 4) :
    Tile.Construction.Frames.FrozenBgate.frameKey turn (input turn) =
      some (Tile.Construction.Frames.Frozen.label turn "c43-r1-RET:ret[D,gate]") :=
  Tile.Construction.Frames.FrozenBgate.frameKey_input turn

theorem source_support (turn : Fin 4) (e : Direction 3)
    (h : Tile.Construction.Frames.FrozenBgate.sourceKey turn e ≠ none) : e = yp ∨ e = zp := by
  rcases e with ⟨axis,sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [Tile.Construction.Frames.FrozenBgate.sourceKey,
        Tile.Construction.Family.FamiliesSmall.mk,xm,xp,ym,yp,zm,zp]

theorem support (turn : Fin 4) (e : Direction 3)
    (h : Tile.Construction.Frames.FrozenBgate.frameKey turn e ≠ none) : e = input turn ∨ e =
        zp := by
  have hsource : Tile.Construction.Frames.FrozenBgate.sourceKey turn
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          turn.val)).symm e) ≠ none :=
    (Tile.Construction.Passes.Delay.DepositRepairStock.map_ne_none
        (Tile.Construction.Frames.Frozen.label turn) _).mp h
  rcases source_support turn _ hsource with hi | ho
  · exact Or.inl (by
      have he := congrArg (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow turn.val)) hi
      simpa only [Equiv.apply_symm_apply,input] using he)
  · exact Or.inr (by
      have he := congrArg (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow turn.val)) ho
      simpa only [Equiv.apply_symm_apply,rotation_zp] using he)

theorem catalog_stock (turn : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgate turn)).stock =
      {Tile.Construction.Frames.FrozenBgate.frameKey turn} := by
  by_cases hz : turn.val = 0
  · have ht : turn = 0 := Fin.ext hz
    subst turn
    change Tile.Construction.Family.FamiliesSmall.bgateFamily.stock =
        {Tile.Construction.Frames.FrozenBgate.frameKey 0}
    simp [Tile.Construction.Family.FamiliesSmall.bgateFamily,
        Tile.Construction.Family.Family.stock_ofList,
      Tile.Construction.Frames.FrozenBgate.frameKey,
          Tile.Construction.Frames.FrozenBgate.sourceKey_zero]
  · change (if turn.val = 0 then Tile.Construction.Family.FamiliesSmall.bgateFamily else
      Tile.Construction.Frames.FrozenBgate.family turn).stock = _
    rw [if_neg hz,Tile.Construction.Frames.FrozenBgate.stock_family]

theorem member_U0 (turn : Fin 4) :
    Tile.Construction.Frames.FrozenBgate.frameKey turn ∈
        Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  apply Tile.Construction.Family.Inventory.mem_stock.mpr
  refine ⟨.bgate turn,?_⟩
  rw [catalog_stock]
  exact Finset.mem_singleton_self _

theorem not_delete6 (turn : Fin 4) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        (Tile.Construction.Frames.FrozenBgate.frameKey turn) := by
  intro hdelete
  obtain ⟨j,p,_,he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hdelete
  have hcover : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
      (Tile.Construction.Frames.FrozenBgate.frameKey turn) :=
    ⟨input turn,zp,support turn⟩
  rw [he] at hcover
  exact Tile.Construction.Passes.Delay.DepositRepairStock.not_cover_of_three _
    (Tile.Construction.Passes.Delay.DepositRepairStock.oldFork_three j p) hcover

theorem member_U5 (turn : Fin 4) :
    Tile.Construction.Frames.FrozenBgate.frameKey turn ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
  (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff _).mpr
    (Or.inl ⟨member_U0 turn,not_delete6 turn⟩)

/-- The remaining DELAY deletion question is stated exactly, not silently
assumed from the old catalog membership proof. -/
theorem member_star_iff (turn : Fin 4) :
    Tile.Construction.Frames.FrozenBgate.frameKey turn ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ↔
      Tile.Construction.Frames.FrozenBgate.frameKey turn ∉
          Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  constructor
  · intro hstock hdeleted
    exact Tile.Construction.Passes.Delay.DepositRepairStock.deleted_not_mem_star _ hdeleted hstock
  · exact Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star _ (member_U5 turn)

/-- The full input fibre is left unrestricted; the sole non-input contact
is the precise upward SELECT launch query to be resolved by the CBP package. -/
theorem positive_contact (turn : Fin 4) (tile : PhysicalTile 3 String)
    (e : Direction 3)
    (hstock : tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpositive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.FrozenBgate.frameKey turn) tile e) :
    (e = input turn ∧ ∃ label : String,
      Tile.Construction.Frames.FrozenBgate.frameKey turn (input turn) = some label ∧
      tile (input turn).opposite = some label) ∨
    (e = zp ∧ tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre zm
      (some
          (Tile.Construction.Frames.Frozen.label turn (Tile.Construction.Frames.FrozenBgate.bfLaunch
          turn)))) := by
  obtain ⟨label,hsource,hother⟩ := positive_faces _ _ _ hpositive
  have hnonblank : Tile.Construction.Frames.FrozenBgate.frameKey turn e ≠ none := by
    rw [hsource]
    exact Option.some_ne_none label
  rcases support turn e hnonblank with hi | ho
  · exact Or.inl ⟨hi,label,by simpa only [hi] using hsource,
      by simpa only [hi] using hother⟩
  · subst e
    have heq : label = Tile.Construction.Frames.Frozen.label turn
        (Tile.Construction.Frames.FrozenBgate.bfLaunch turn) :=
      Option.some.inj (hsource.symm.trans (Tile.Construction.Frames.FrozenBgate.frameKey_launch
          turn))
    refine Or.inr ⟨rfl,?_⟩
    have hopposite : (zp : Direction 3).opposite = zm := rfl
    exact Tile.Construction.Family.Inventory.mem_fibre.mpr
        ⟨hstock,by simpa only [heq,hopposite] using hother⟩

/-! BGATE_SIDE uses the source's combined side/outer rotation, never outer
rotation alone. Its input label is tagged only by the outer frame. -/

theorem side_catalog_stock (side turn : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgateSide side turn)).stock =
      {Tile.Construction.Frames.FrozenBgateSides.key side turn} :=
  Tile.Construction.Frames.FrozenBgateSides.stock_family side turn

end Tile.Construction.Orientation.Gates

#check Tile.Construction.Orientation.Gates.positive_contact
#print axioms Tile.Construction.Orientation.Gates.positive_contact
