/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarOrientationSeed
public import Tile.Section4.Round3.R5StarOrientationRetention
public import Tile.Section4.U4.Q6DStructural
public import Tile.Section4.U4.FrozenFrameFamilies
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

namespace Tile.Section4.Round3.R5StarOrientationHeads

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Section4.U4
open R5StarOutgoingSource.PaperStatic
open Q6StructuralReader Q6StructuralSpelling
open R5StarOrientationProjection

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E
  R5StarConstruction.simulator

/-- The original Q6D HEAD LU, with the even incoming face restored. -/
def base (parity : Bool) : PhysicalTile 3 String :=
  physicalSpell (Q6DStructural.reader parity false)

def inputLabel (parity : Bool) : String :=
  labelSpell (.north (.lo parity .head 3))

def outputLabel (parity : Bool) : String :=
  labelSpell (.north (.ln parity .head 0))

def output (turn : Fin 4) : Direction 3 :=
  (FrameAction.dirPerm (QT.rhoPow turn.val)) xp

theorem base_input (parity : Bool) :
    base parity zm = some (inputLabel parity) := by
  change ((Q6DStructural.reader parity false) zm).map labelSpell = _
  rw [Q6DStructural.reader_eq_raw] <;> rfl

theorem base_output (parity : Bool) :
    base parity xp = some (outputLabel parity) := by
  change ((Q6DStructural.reader parity false) xp).map labelSpell = _
  rw [Q6DStructural.reader_eq_raw] <;> rfl

theorem base_support (parity : Bool) (e : Direction 3)
    (h : base parity e ≠ none) : e = zm ∨ e = xp := by
  by_cases hi : e = zm
  · exact Or.inl hi
  by_cases ho : e = xp
  · exact Or.inr ho
  exfalso
  apply h
  change ((Q6DStructural.reader parity false) e).map labelSpell = none
  rw [Q6DStructural.reader_eq_raw]
  simp only [rawTile, if_neg hi, if_neg ho, Option.map_none]

/-- Each of the two actual north-port spellings is closed before framing. -/
theorem base_closed (parity : Bool) (e : Direction 3) (s : String)
    (h : base parity e = some s) : SourceLabelGrammar.Closed s := by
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
    (FrameAction.dirPerm (QT.rhoPow turn.val)) zm = zm := by
  generalize QT.rhoPow turn.val = q
  cases q <;> rfl

theorem inverse_rotation_zm (turn : Fin 4) :
    (FrameAction.dirPerm (QT.rhoPow turn.val)).symm zm = zm := by
  apply (FrameAction.dirPerm (QT.rhoPow turn.val)).injective
  simpa only [Equiv.apply_symm_apply] using (rotation_zm turn).symm

theorem input_face (parity : Bool) (turn : Fin 4) :
    ordinaryHead parity turn zm =
      some (FrozenFrames.label turn (inputLabel parity)) := by
  change (base parity ((FrameAction.dirPerm (QT.rhoPow turn.val)).symm zm)).map
    (FrozenFrames.label turn) = _
  rw [inverse_rotation_zm, base_input] <;> rfl

theorem output_face (parity : Bool) (turn : Fin 4) :
    ordinaryHead parity turn (output turn) =
      some (FrozenFrames.label turn (outputLabel parity)) := by
  change (base parity ((FrameAction.dirPerm (QT.rhoPow turn.val)).symm
    ((FrameAction.dirPerm (QT.rhoPow turn.val)) xp))).map
      (FrozenFrames.label turn) = _
  rw [Equiv.symm_apply_apply, base_output] <;> rfl

theorem output_ne_input (turn : Fin 4) : output turn ≠ zm := by
  intro h
  have h' : (FrameAction.dirPerm (QT.rhoPow turn.val)) xp =
      (FrameAction.dirPerm (QT.rhoPow turn.val)) zm :=
    h.trans (rotation_zm turn).symm
  have bad : (xp : Direction 3) = zm := (FrameAction.dirPerm _).injective h'
  cases bad

/-- The support statement keeps the actual rotated output, not a chosen alias. -/
theorem support (parity : Bool) (turn : Fin 4) (e : Direction 3)
    (h : ordinaryHead parity turn e ≠ none) : e = zm ∨ e = output turn := by
  have hbase : base parity
      ((FrameAction.dirPerm (QT.rhoPow turn.val)).symm e) ≠ none :=
    (DelayDepositRepairStock.map_ne_none (FrozenFrames.label turn) _).mp h
  rcases base_support parity _ hbase with hi | ho
  · exact Or.inl (by
      have he := congrArg (FrameAction.dirPerm (QT.rhoPow turn.val)) hi
      simpa only [Equiv.apply_symm_apply, rotation_zm] using he)
  · exact Or.inr (by
      have he := congrArg (FrameAction.dirPerm (QT.rhoPow turn.val)) ho
      simpa only [Equiv.apply_symm_apply, output] using he)

theorem support_iff (parity : Bool) (turn : Fin 4) (e : Direction 3) :
    ordinaryHead parity turn e ≠ none ↔ e = zm ∨ e = output turn := by
  constructor
  · exact support parity turn e
  · rintro (hi | ho)
    · rw [hi, input_face]
      exact Option.some_ne_none _
    · rw [ho, output_face]
      exact Option.some_ne_none _

/-- The two structural roles are individually the installed two Q6D keys. -/
theorem base_eq_installed (parity : Bool) :
    base parity = if parity then FamiliesSmall.q6dKeys[1]
      else FamiliesSmall.q6dKeys[0] := by
  cases parity
  · exact Q6DStructural.even_key.symm
  · exact Q6DStructural.odd_key.symm

theorem base_member (parity : Bool) : base parity ∈ FamiliesSmall.q6dFamily.stock := by
  rw [FamiliesSmall.q6dFamily, Family.stock_ofList]
  apply List.mem_toFinset.mpr
  rw [base_eq_installed]
  cases parity <;> simp [FamiliesSmall.q6dKeys]

/-- Reindex every installed base generator before any physical projection. -/
theorem base_coverage (tile : PhysicalTile 3 String)
    (h : tile ∈ FamiliesSmall.q6dFamily.stock) :
    ∃ parity : Bool, tile = base parity := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp h
  obtain ⟨r, hr⟩ := Q6DStructural.installed_reindex i
  exact ⟨Q6DStructural.parity r, hr⟩

/-- Normalize only the designated Q6D catalog row, including frame zero. -/
theorem catalog_stock (turn : Fin 4) :
    (R5Inventory.r5Inventory.family (.q6d turn)).stock =
      (FrozenFrames.family turn FamiliesSmall.q6dFamily).stock := by
  by_cases hz : turn.val = 0
  · have ht : turn = 0 := Fin.ext hz
    subst turn
    change FamiliesSmall.q6dFamily.stock =
      (FrozenFrames.family 0 FamiliesSmall.q6dFamily).stock
    exact (FrozenFrames.stock_family_zero FamiliesSmall.q6dFamily).symm
  · change (if turn.val = 0 then FamiliesSmall.q6dFamily else
      FrozenFrameFamilies.frame .q6d turn).stock = _
    rw [if_neg hz] <;> rfl

/-- Every tile in the actual installed Q6D row retains its parity source. -/
theorem catalog_coverage (turn : Fin 4) (tile : PhysicalTile 3 String)
    (h : tile ∈ (R5Inventory.r5Inventory.family (.q6d turn)).stock) :
    ∃ parity : Bool, tile = ordinaryHead parity turn := by
  rw [catalog_stock, FrozenFrames.stock_family] at h
  obtain ⟨source, hsource, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨parity, hp⟩ := base_coverage source hsource
  exact ⟨parity, congrArg (FrozenFrames.tile turn) hp⟩

theorem member_U0 (parity : Bool) (turn : Fin 4) :
    ordinaryHead parity turn ∈ R5Inventory.r5Inventory.stock := by
  apply Inventory.mem_stock.mpr
  refine ⟨.q6d turn, ?_⟩
  rw [catalog_stock]
  exact FrozenFrames.mem_stock_image (base_member parity)

theorem not_delete6 (parity : Bool) (turn : Fin 4) :
    ¬ P5ForkReplacementDesign.Delete6 (ordinaryHead parity turn) := by
  intro hdelete
  obtain ⟨j, p, _, he⟩ := (P5SeamRepair.delete6_iff _).mp hdelete
  have hcover : DelayDepositRepairStock.PortCover (ordinaryHead parity turn) :=
    ⟨zm, output turn, support parity turn⟩
  rw [he] at hcover
  exact DelayDepositRepairStock.not_cover_of_three _
    (DelayDepositRepairStock.oldFork_three j p) hcover

theorem seam_unchanged (parity : Bool) (turn : Fin 4) :
    P5SeamRepair.seamRepairAll (ordinaryHead parity turn) = ordinaryHead parity turn :=
  P5SeamRepair.seamRepairAll_of_not_delete6 _ (not_delete6 parity turn)

/-- The actual P5 row keeps the original source witness for each generator. -/
theorem seam_generator_coverage (turn : Fin 4)
    (i : (P5SeamRepair.r5InventorySeam.family (.q6d turn)).Index) :
    ∃ parity : Bool,
      (P5SeamRepair.r5InventorySeam.family (.q6d turn)).gen i =
        ordinaryHead parity turn := by
  obtain ⟨parity, hp⟩ := catalog_coverage turn _
    (Family.gen_mem_stock (R5Inventory.r5Inventory.family (.q6d turn)) i)
  exact ⟨parity, (congrArg P5SeamRepair.seamRepairAll hp).trans
    (seam_unchanged parity turn)⟩

/-- Physical E subtraction restricts generators but does not erase their
source witnesses. This statement covers every retained Q6D generator. -/
theorem retained_generator_coverage (turn : Fin 4)
    (i : (DelayDepositRepairStock.retainedFamily (.q6d turn)).Index) :
    ∃ parity : Bool,
      (DelayDepositRepairStock.retainedFamily (.q6d turn)).gen i =
        ordinaryHead parity turn :=
  seam_generator_coverage turn i.val

theorem retained_coverage (turn : Fin 4) (tile : PhysicalTile 3 String)
    (h : tile ∈ (DelayDepositRepairStock.retainedFamily (.q6d turn)).stock) :
    ∃ parity : Bool, tile = ordinaryHead parity turn := by
  obtain ⟨i, hi⟩ := Family.mem_stock.mp h
  obtain ⟨parity, hp⟩ := retained_generator_coverage turn i
  exact ⟨parity, hi.symm.trans hp⟩

theorem member_U5 (parity : Bool) (turn : Fin 4) :
    ordinaryHead parity turn ∈ P5SeamRepair.r5InventorySeam.stock :=
  (P5SeamRepair.mem_r5InventorySeam_stock_iff _).mpr
    (Or.inl ⟨member_U0 parity turn, not_delete6 parity turn⟩)

theorem not_deleted (parity : Bool) (turn : Fin 4) :
    ordinaryHead parity turn ∉ DelayDepositRepairStock.E :=
  R5StarOrientationRetention.frozen_closed_not_E
    (base parity) (base_closed parity) turn

theorem member_star (parity : Bool) (turn : Fin 4) :
    ordinaryHead parity turn ∈ DelayDepositRepairStock.starInventory.stock :=
  DelayDepositRepairStock.old_mem_star _ (member_U5 parity turn) (not_deleted parity turn)

theorem nonblank (parity : Bool) (turn : Fin 4) :
    R5StarOutgoingSource.PaperStatic.nonblank (ordinaryHead parity turn) = true :=
  nonblank_of_face _ zm _ (input_face parity turn)

/-- Every initialized occurrence, including any centre alias, has its actual
zm predecessor site occupied. This uses the universal exposure theorem only. -/
theorem seed_occupied (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (position : Position 3)
    (parity : Bool) (turn : Fin 4)
    (hvalue : (R5StarConstruction.simulator code hcode hseed 0 []).seed position =
      some (ordinaryHead parity turn)) :
    ∃ tile, (R5StarConstruction.simulator code hcode hseed 0 []).seed
      (nbr position zm) = some tile :=
  R5StarOrientationSeed.occupied_of_input_ne_zp code hcode hseed position _ _ _
    hvalue (input_face parity turn) (by intro h; cases h)

/-- Small HEAD-only source carrier. It does not replace the required carrier
for every active U* physical tile. -/
abbrev Source := Bool × Fin 4

noncomputable def sourceTile (source : Source) :
    R5StarOutgoingSource.PaperStatic.Tile :=
  ⟨ordinaryHead source.1 source.2,
    (mem_nonblankStock_iff _).mpr ⟨member_star source.1 source.2,
      nonblank source.1 source.2⟩⟩

def sourcePred (_source : Source) : Direction 3 := zm

theorem source_input (source : Source) :
    ∃ label : String, (sourceTile source).val (sourcePred source) = some label :=
  ⟨FrozenFrames.label source.2 (inputLabel source.1), input_face source.1 source.2⟩

theorem head_witness (parity : Bool) (turn : Fin 4) :
    ∃ source : Source, (sourceTile source).val = ordinaryHead parity turn ∧
      sourcePred source = zm :=
  ⟨(parity, turn), rfl, rfl⟩

theorem source_seed_occupied (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (position : Position 3) (source : Source)
    (hvalue : (R5StarConstruction.simulator code hcode hseed 0 []).seed position =
      some (sourceTile source).val) :
    ∃ tile, (R5StarConstruction.simulator code hcode hseed 0 []).seed
      (nbr position (sourcePred source)) = some tile :=
  seed_occupied code hcode hseed position source.1 source.2 hvalue

end Tile.Section4.Round3.R5StarOrientationHeads

#check Tile.Section4.Round3.R5StarOrientationHeads.member_U0
#check Tile.Section4.Round3.R5StarOrientationHeads.member_U5
#check Tile.Section4.Round3.R5StarOrientationHeads.member_star
#check Tile.Section4.Round3.R5StarOrientationHeads.catalog_coverage
#check Tile.Section4.Round3.R5StarOrientationHeads.retained_coverage
#check Tile.Section4.Round3.R5StarOrientationHeads.head_witness
#check Tile.Section4.Round3.R5StarOrientationHeads.source_seed_occupied
#print axioms Tile.Section4.Round3.R5StarOrientationHeads.member_star
#print axioms Tile.Section4.Round3.R5StarOrientationHeads.retained_coverage
#print axioms Tile.Section4.Round3.R5StarOrientationHeads.source_seed_occupied
