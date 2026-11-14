/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarOrientationGates
public import Tile.Section4.U4.DelayDepositSignature
public import Tile.Section4.U4.DelayStructuralBgateExclusion

@[expose] public section


/-!
# Structural retention of the smallest gate sources

A deleted old DELAY tile has a mode-tagged excursion face. Closed source
labels and side-tagged source labels cannot have that shape, in arbitrary
frames. This supplies the E exclusion left explicit in checkpoint 01.
No physical stock is expanded, and no full gate contact claim is made.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationRetention

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Section4.U4
open R5StarOrientationProjection

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E

/-- Any source tile with closed labels excludes every framed DELAY boundary
query after a frozen frame. The statement is facewise and stock-independent. -/
theorem query_ne_frozen_closed (tile : PhysicalTile 3 String)
    (closed : ∀ (e : Direction 3) (label : String),
      tile e = some label → SourceLabelGrammar.Closed label)
    (turn : Fin 4) (query : DelayDepositP5Boundary.Query) (frame : Fin 4)
    (e : Direction 3) :
    FrozenFrames.tile turn tile e ≠
      some (DelayDepositP5Boundary.framedQuery query frame) := by
  intro h
  rw [FrozenFrames.tile_apply] at h
  obtain ⟨label,hlabel,heq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨stem,mode,hmode⟩ := DelayDepositP5Boundary.query_mode query
  exact DelayDepositP5Boundary.mode_ne_closed stem mode label
    (closed _ label hlabel) frame turn
    (by simpa only [DelayDepositP5Boundary.framedQuery,hmode,
      DelayDepositP5Boundary.frozen_eq_frame] using heq.symm)

/-- The deleted set's mandatory excursion face rules out a closed-label source.
This is E exclusion, rather than an assumption about family disjointness. -/
theorem frozen_closed_not_E (tile : PhysicalTile 3 String)
    (closed : ∀ (e : Direction 3) (label : String),
      tile e = some label → SourceLabelGrammar.Closed label)
    (turn : Fin 4) :
    FrozenFrames.tile turn tile ∉ DelayDepositRepairStock.E := by
  intro hdeleted
  obtain ⟨e,mode,parity,phase,bit,first,final,index,frame,hface⟩ :=
    DelayDepositSignature.E_has_dlyx _ hdeleted
  exact query_ne_frozen_closed tile closed turn
    (.excursion mode parity phase bit first final index) frame e hface

theorem bgate_source_closed (turn : Fin 4) (e : Direction 3) (label : String)
    (hface : FrozenBgateFrames.sourceKey turn e = some label) :
    SourceLabelGrammar.Closed label := by
  obtain ⟨stem,rfl⟩ :=
    DelayStructuralBgateExclusion.sourceKey_closed turn e label hface
  exact DelayDepositP5Boundary.append_closed stem

theorem bgate_not_E (turn : Fin 4) :
    FrozenBgateFrames.frameKey turn ∉ DelayDepositRepairStock.E :=
  frozen_closed_not_E (FrozenBgateFrames.sourceKey turn) (bgate_source_closed turn) turn

theorem bgate_member_star (turn : Fin 4) :
    FrozenBgateFrames.frameKey turn ∈ DelayDepositRepairStock.starInventory.stock :=
  (R5StarOrientationGates.member_star_iff turn).mpr (bgate_not_E turn)

/-- The installed side input is exactly the shared side/frame spelling, with
the source side and the outer frame kept separate. -/
theorem side_inputLabel (side turn : Fin 4) :
    FrozenBgateSideFrames.inputLabel side turn =
      SourceSpell.frame (SourceSpell.side "c43-r1-ret[D,gate]" side) turn := by
  unfold FrozenBgateSideFrames.inputLabel
  rw [DelayDepositP5Boundary.frozen_eq_frame]
  apply congrArg (fun label => SourceSpell.frame label turn)
  change ("c43-r1-ret[D,gate]" ++ "#side") ++ toString side.val =
    "c43-r1-ret[D,gate]" ++ ("#side" ++ toString side.val)
  exact String.append_assoc

theorem query_ne_side (side turn : Fin 4)
    (query : DelayDepositP5Boundary.Query) (frame : Fin 4) (e : Direction 3) :
    FrozenBgateSideFrames.key side turn e ≠
      some (DelayDepositP5Boundary.framedQuery query frame) := by
  intro h
  by_cases he : e = FrozenBgateSideFrames.inputDir side turn
  · subst e
    have heq : FrozenBgateSideFrames.inputLabel side turn =
        DelayDepositP5Boundary.framedQuery query frame :=
      Option.some.inj ((FrozenBgateSideFrames.key_input side turn).symm.trans h)
    obtain ⟨stem,mode,hmode⟩ := DelayDepositP5Boundary.query_mode query
    exact DelayDepositP5Boundary.mode_ne_side stem mode
      "c43-r1-ret[D,gate]" frame turn side
      (by simpa only [DelayDepositP5Boundary.framedQuery,hmode,side_inputLabel]
        using heq.symm)
  · rw [FrozenBgateSideFrames.key_other side turn e he] at h
    exact query_ne_frozen_closed
      (FrozenBgateFrames.sourceKey (FrozenBgateSideFrames.totalFrame side turn))
      (bgate_source_closed (FrozenBgateSideFrames.totalFrame side turn))
      (FrozenBgateSideFrames.totalFrame side turn) query frame e h

theorem bgate_side_not_E (side turn : Fin 4) :
    FrozenBgateSideFrames.key side turn ∉ DelayDepositRepairStock.E := by
  intro hdeleted
  obtain ⟨e,mode,parity,phase,bit,first,final,index,frame,hface⟩ :=
    DelayDepositSignature.E_has_dlyx _ hdeleted
  exact query_ne_side side turn
    (.excursion mode parity phase bit first final index) frame e hface

theorem side_support (side turn : Fin 4) (e : Direction 3)
    (h : FrozenBgateSideFrames.key side turn e ≠ none) :
    e = FrozenBgateSideFrames.inputDir side turn ∨ e = zp := by
  by_cases he : e = FrozenBgateSideFrames.inputDir side turn
  · exact Or.inl he
  · rw [FrozenBgateSideFrames.key_other side turn e he] at h
    exact R5StarOrientationGates.support
      (FrozenBgateSideFrames.totalFrame side turn) e h

theorem bgate_side_member_U0 (side turn : Fin 4) :
    FrozenBgateSideFrames.key side turn ∈ R5Inventory.r5Inventory.stock := by
  apply Inventory.mem_stock.mpr
  refine ⟨.bgateSide side turn,?_⟩
  rw [R5StarOrientationGates.side_catalog_stock]
  exact Finset.mem_singleton_self _

theorem bgate_side_not_delete6 (side turn : Fin 4) :
    ¬ P5ForkReplacementDesign.Delete6 (FrozenBgateSideFrames.key side turn) := by
  intro hdelete
  obtain ⟨frame,parity,_,heq⟩ := (P5SeamRepair.delete6_iff _).mp hdelete
  have hcover : DelayDepositRepairStock.PortCover
      (FrozenBgateSideFrames.key side turn) :=
    ⟨FrozenBgateSideFrames.inputDir side turn,zp,side_support side turn⟩
  rw [heq] at hcover
  exact DelayDepositRepairStock.not_cover_of_three _
    (DelayDepositRepairStock.oldFork_three frame parity) hcover

theorem bgate_side_member_U5 (side turn : Fin 4) :
    FrozenBgateSideFrames.key side turn ∈ P5SeamRepair.r5InventorySeam.stock :=
  (P5SeamRepair.mem_r5InventorySeam_stock_iff _).mpr
    (Or.inl ⟨bgate_side_member_U0 side turn,bgate_side_not_delete6 side turn⟩)

theorem bgate_side_member_star (side turn : Fin 4) :
    FrozenBgateSideFrames.key side turn ∈ DelayDepositRepairStock.starInventory.stock :=
  DelayDepositRepairStock.old_mem_star _ (bgate_side_member_U5 side turn)
    (bgate_side_not_E side turn)

/-- Source coverage is proved from the installed family generator, before
projection to physical types. The restriction does not lose alias metadata. -/
theorem bgate_catalog_gen (turn : Fin 4)
    (index : (R5Inventory.r5Inventory.family (.bgate turn)).Index) :
    (R5Inventory.r5Inventory.family (.bgate turn)).gen index =
      FrozenBgateFrames.frameKey turn := by
  have hmember := Family.gen_mem_stock
    (R5Inventory.r5Inventory.family (.bgate turn)) index
  rw [R5StarOrientationGates.catalog_stock] at hmember
  exact Finset.mem_singleton.mp hmember

theorem bgate_side_catalog_gen (side turn : Fin 4)
    (index : (R5Inventory.r5Inventory.family (.bgateSide side turn)).Index) :
    (R5Inventory.r5Inventory.family (.bgateSide side turn)).gen index =
      FrozenBgateSideFrames.key side turn := by
  have hmember := Family.gen_mem_stock
    (R5Inventory.r5Inventory.family (.bgateSide side turn)) index
  rw [R5StarOrientationGates.side_catalog_stock] at hmember
  exact Finset.mem_singleton.mp hmember

theorem bgate_retained_gen (turn : Fin 4)
    (index : (DelayDepositRepairStock.retainedFamily (.bgate turn)).Index) :
    (DelayDepositRepairStock.retainedFamily (.bgate turn)).gen index =
      FrozenBgateFrames.frameKey turn := by
  let oldIndex : (R5Inventory.r5Inventory.family (.bgate turn)).Index := index.val
  exact (congrArg P5SeamRepair.seamRepairAll (bgate_catalog_gen turn oldIndex)).trans
    (R5StarOrientationGates.seam_unchanged turn)

theorem bgate_side_retained_gen (side turn : Fin 4)
    (index : (DelayDepositRepairStock.retainedFamily (.bgateSide side turn)).Index) :
    (DelayDepositRepairStock.retainedFamily (.bgateSide side turn)).gen index =
      FrozenBgateSideFrames.key side turn := by
  let oldIndex : (R5Inventory.r5Inventory.family (.bgateSide side turn)).Index := index.val
  exact (congrArg P5SeamRepair.seamRepairAll
    (bgate_side_catalog_gen side turn oldIndex)).trans
      (P5SeamRepair.seamRepairAll_of_not_delete6 _ (bgate_side_not_delete6 side turn))

/-- The smallest source constructors now have unconditional actual-U* roles.
Their contact obligation is intentionally not bundled into this datatype. -/
inductive Source where
  | gate (turn : Fin 4)
  | side (side turn : Fin 4)

def sourcePhysical : Source → PhysicalTile 3 String
  | .gate turn => FrozenBgateFrames.frameKey turn
  | .side side turn => FrozenBgateSideFrames.key side turn

def sourcePred : Source → Direction 3
  | .gate turn => R5StarOrientationGates.input turn
  | .side side turn => FrozenBgateSideFrames.inputDir side turn

theorem source_input (source : Source) :
    ∃ label : String, sourcePhysical source (sourcePred source) = some label := by
  cases source with
  | gate turn => exact ⟨_,R5StarOrientationGates.input_face turn⟩
  | side side turn => exact ⟨_,FrozenBgateSideFrames.key_input side turn⟩

theorem source_member_star (source : Source) :
    sourcePhysical source ∈ DelayDepositRepairStock.starInventory.stock := by
  cases source with
  | gate turn => exact bgate_member_star turn
  | side side turn => exact bgate_side_member_star side turn

noncomputable def sourceTile (source : Source) :
    R5StarOutgoingSource.PaperStatic.Tile :=
  ⟨sourcePhysical source,(mem_nonblankStock_iff _).mpr
    ⟨source_member_star source,by
      obtain ⟨label,hlabel⟩ := source_input source
      exact nonblank_of_face _ _ label hlabel⟩⟩

theorem source_seed_occupied
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (position : Position 3) (source : Source)
    (hvalue : (R5StarConstruction.simulator code hcode hseed 0 []).seed position =
      some (sourcePhysical source)) :
    ∃ tile, (R5StarConstruction.simulator code hcode hseed 0 []).seed
      (nbr position (sourcePred source)) = some tile := by
  cases source with
  | gate turn =>
    exact R5StarOrientationGates.seed_occupied code hcode hseed position turn hvalue
  | side side turn =>
    exact R5StarOrientationGates.side_seed_occupied code hcode hseed position side turn hvalue

end Tile.Section4.Round3.R5StarOrientationRetention

#check Tile.Section4.Round3.R5StarOrientationRetention.frozen_closed_not_E
#check Tile.Section4.Round3.R5StarOrientationRetention.bgate_side_member_star
#print axioms Tile.Section4.Round3.R5StarOrientationRetention.bgate_member_star
#print axioms Tile.Section4.Round3.R5StarOrientationRetention.bgate_side_member_star
