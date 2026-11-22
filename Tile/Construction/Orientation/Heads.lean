/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Orientation.Seed
public import Tile.Construction.Orientation.Retention
public import Tile.Construction.Prefix.Decrement
public import Tile.Construction.Frames.FrozenFamilies
import all Init.Data.Repr

@[expose] public section


/-!
# Ordinary Q6D HEAD source witnesses


Both parities use the actual restored Q6D LU constructor, before the installed
frozen-frame map. The source predecessor is zm in every frame. The only source
case split below is the two HEAD constructors; no physical stock is evaluated.

The module proves two-face support, actual U0/U5/U* membership, nonblank input,
and predecessor occupancy for every actual initialized alias. Its small Source
carrier supplies HEAD witnesses only. It is not a whole-stock source cover or
an all-stock contact-closure theorem.
-/
set_option autoImplicit false

namespace Tile.Construction.Orientation.Heads

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling
open Tile.Construction.Orientation.Projection

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Platform.Construction.simulator

/-- The original Q6D HEAD LU, with the even incoming face restored. -/
def base (parity : Bool) : PhysicalTile 3 String :=
  physicalSpell (Tile.Construction.Prefix.Decrement.reader parity false)

def inputLabel (parity : Bool) : String :=
  labelSpell (.north (.lo parity .head 3))

def outputLabel (parity : Bool) : String :=
  labelSpell (.north (.ln parity .head 0))

def output (turn : Fin 4) : Direction 3 :=
  (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow turn.val)) xp

theorem base_input (parity : Bool) :
    base parity zm = some (inputLabel parity) := by
  change ((Tile.Construction.Prefix.Decrement.reader parity false) zm).map labelSpell = _
  rw [Tile.Construction.Prefix.Decrement.reader_eq_raw] <;> rfl

theorem base_output (parity : Bool) :
    base parity xp = some (outputLabel parity) := by
  change ((Tile.Construction.Prefix.Decrement.reader parity false) xp).map labelSpell = _
  rw [Tile.Construction.Prefix.Decrement.reader_eq_raw] <;> rfl

theorem base_support (parity : Bool) (e : Direction 3)
    (h : base parity e ≠ none) : e = zm ∨ e = xp := by
  by_cases hi : e = zm
  · exact Or.inl hi
  by_cases ho : e = xp
  · exact Or.inr ho
  exfalso
  apply h
  change ((Tile.Construction.Prefix.Decrement.reader parity false) e).map labelSpell = none
  rw [Tile.Construction.Prefix.Decrement.reader_eq_raw]
  simp only [rawTile, if_neg hi, if_neg ho, Option.map_none]

/-- Each of the two actual north-port spellings is closed before framing. -/
theorem base_closed (parity : Bool) (e : Direction 3) (s : String)
    (h : base parity e = some s) : Tile.Construction.Labels.SourceLabelGrammar.Closed s := by
  have hn : base parity e ≠ none := by
    rw [h]
    exact Option.some_ne_none s
  rcases base_support parity e hn with hi | ho
  · subst e
    have hs : s = inputLabel parity :=
      Option.some.inj (h.symm.trans (base_input parity))
    rw [hs]
    cases parity <;> rfl
  · subst e
    have hs : s = outputLabel parity :=
      Option.some.inj (h.symm.trans (base_output parity))
    rw [hs]
    cases parity <;> rfl

theorem rotation_zm (turn : Fin 4) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow turn.val))
        zm = zm := by
  generalize Tile.Construction.Native.QT.rhoPow turn.val = q
  cases q <;> rfl

theorem inverse_rotation_zm (turn : Fin 4) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        turn.val)).symm zm = zm := by
  apply (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow turn.val)).injective
  simpa only [Equiv.apply_symm_apply] using (rotation_zm turn).symm

theorem input_face (parity : Bool) (turn : Fin 4) :
    ordinaryHead parity turn zm =
      some (Tile.Construction.Frames.Frozen.label turn (inputLabel parity)) := by
  change (base parity ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow turn.val)).symm zm)).map
    (Tile.Construction.Frames.Frozen.label turn) = _
  rw [inverse_rotation_zm, base_input] <;> rfl

theorem output_face (parity : Bool) (turn : Fin 4) :
    ordinaryHead parity turn (output turn) =
      some (Tile.Construction.Frames.Frozen.label turn (outputLabel parity)) := by
  change (base parity ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow turn.val)).symm
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow turn.val))
        xp))).map
      (Tile.Construction.Frames.Frozen.label turn) = _
  rw [Equiv.symm_apply_apply, base_output] <;> rfl

/-- The support statement keeps the actual rotated output, not a chosen alias. -/
theorem support (parity : Bool) (turn : Fin 4) (e : Direction 3)
    (h : ordinaryHead parity turn e ≠ none) : e = zm ∨ e = output turn := by
  have hbase : base parity
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          turn.val)).symm e) ≠ none :=
    (Tile.Construction.Passes.Delay.DepositRepairStock.map_ne_none
        (Tile.Construction.Frames.Frozen.label turn) _).mp h
  rcases base_support parity _ hbase with hi | ho
  · exact Or.inl (by
      have he := congrArg (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow turn.val)) hi
      simpa only [Equiv.apply_symm_apply, rotation_zm] using he)
  · exact Or.inr (by
      have he := congrArg (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow turn.val)) ho
      simpa only [Equiv.apply_symm_apply, output] using he)

/-- The two structural roles are individually the installed two Q6D keys. -/
theorem base_eq_installed (parity : Bool) :
    base parity = if parity then Tile.Construction.Family.FamiliesSmall.q6dKeys[1]
      else Tile.Construction.Family.FamiliesSmall.q6dKeys[0] := by
  cases parity
  · exact Tile.Construction.Prefix.Decrement.even_key.symm
  · exact Tile.Construction.Prefix.Decrement.odd_key.symm

theorem base_member (parity : Bool) : base parity ∈
    Tile.Construction.Family.FamiliesSmall.q6dFamily.stock := by
  rw [Tile.Construction.Family.FamiliesSmall.q6dFamily,
      Tile.Construction.Family.Family.stock_ofList]
  apply List.mem_toFinset.mpr
  rw [base_eq_installed]
  cases parity <;> simp [Tile.Construction.Family.FamiliesSmall.q6dKeys]

/-- Reindex every installed base generator before any physical projection. -/
theorem base_coverage (tile : PhysicalTile 3 String)
    (h : tile ∈ Tile.Construction.Family.FamiliesSmall.q6dFamily.stock) :
    ∃ parity : Bool, tile = base parity := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp h
  obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Decrement.installed_reindex i
  exact ⟨Tile.Construction.Prefix.Decrement.parity r, hr⟩

/-- Normalize only the designated Q6D catalog row, including frame zero. -/
theorem catalog_stock (turn : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d turn)).stock =
      (Tile.Construction.Frames.Frozen.family turn
          Tile.Construction.Family.FamiliesSmall.q6dFamily).stock := by
  by_cases hz : turn.val = 0
  · have ht : turn = 0 := Fin.ext hz
    subst turn
    change Tile.Construction.Family.FamiliesSmall.q6dFamily.stock =
      (Tile.Construction.Frames.Frozen.family 0
          Tile.Construction.Family.FamiliesSmall.q6dFamily).stock
    exact (Tile.Construction.Frames.Frozen.stock_family_zero
        Tile.Construction.Family.FamiliesSmall.q6dFamily).symm
  · change (if turn.val = 0 then Tile.Construction.Family.FamiliesSmall.q6dFamily else
      Tile.Construction.Frames.FrozenFamilies.frame .q6d turn).stock = _
    rw [if_neg hz] <;> rfl

/-- Every tile in the actual installed Q6D row retains its parity source. -/
theorem catalog_coverage (turn : Fin 4) (tile : PhysicalTile 3 String)
    (h : tile ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d turn)).stock) :
    ∃ parity : Bool, tile = ordinaryHead parity turn := by
  rw [catalog_stock, Tile.Construction.Frames.Frozen.stock_family] at h
  obtain ⟨source, hsource, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨parity, hp⟩ := base_coverage source hsource
  exact ⟨parity, congrArg (Tile.Construction.Frames.Frozen.tile turn) hp⟩

theorem member_U0 (parity : Bool) (turn : Fin 4) :
    ordinaryHead parity turn ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  apply Tile.Construction.Family.Inventory.mem_stock.mpr
  refine ⟨.q6d turn, ?_⟩
  rw [catalog_stock]
  exact Tile.Construction.Frames.Frozen.mem_stock_image (base_member parity)

theorem not_delete6 (parity : Bool) (turn : Fin 4) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        (ordinaryHead parity turn) := by
  intro hdelete
  obtain ⟨j, p, _, he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hdelete
  have hcover : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
      (ordinaryHead parity turn) :=
    ⟨zm, output turn, support parity turn⟩
  rw [he] at hcover
  exact Tile.Construction.Passes.Delay.DepositRepairStock.not_cover_of_three _
    (Tile.Construction.Passes.Delay.DepositRepairStock.oldFork_three j p) hcover

theorem seam_unchanged (parity : Bool) (turn : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll (ordinaryHead parity turn) =
        ordinaryHead parity turn :=
  Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 _
      (not_delete6 parity turn)

/-- The actual P5 row keeps the original source witness for each generator. -/
theorem seam_generator_coverage (turn : Fin 4)
    (i : (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family (.q6d turn)).Index) :
    ∃ parity : Bool,
      (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family (.q6d turn)).gen i =
        ordinaryHead parity turn := by
  obtain ⟨parity, hp⟩ := catalog_coverage turn _
    (Tile.Construction.Family.Family.gen_mem_stock
        (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d turn)) i)
  exact ⟨parity, (congrArg Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll hp).trans
    (seam_unchanged parity turn)⟩

theorem member_U5 (parity : Bool) (turn : Fin 4) :
    ordinaryHead parity turn ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
  (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff _).mpr
    (Or.inl ⟨member_U0 parity turn, not_delete6 parity turn⟩)

theorem not_deleted (parity : Bool) (turn : Fin 4) :
    ordinaryHead parity turn ∉ Tile.Construction.Passes.Delay.DepositRepairStock.E :=
  Tile.Construction.Orientation.Retention.frozen_closed_not_E
    (base parity) (base_closed parity) turn

theorem member_star (parity : Bool) (turn : Fin 4) :
    ordinaryHead parity turn ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star _ (member_U5 parity turn)
      (not_deleted parity turn)

theorem nonblank (parity : Bool) (turn : Fin 4) :
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.nonblank (ordinaryHead parity turn) =
        true :=
  nonblank_of_face _ zm _ (input_face parity turn)

end Tile.Construction.Orientation.Heads

#check Tile.Construction.Orientation.Heads.member_U0
#check Tile.Construction.Orientation.Heads.member_U5
#check Tile.Construction.Orientation.Heads.member_star
#check Tile.Construction.Orientation.Heads.catalog_coverage
#print axioms Tile.Construction.Orientation.Heads.member_star
