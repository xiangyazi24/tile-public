/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Orientation.Gates
public import Tile.Construction.Passes.Delay.DepositSignature
public import Tile.Construction.Passes.Delay.BgateExclusion

@[expose] public section


/-!
# Structural retention of the smallest gate sources

A deleted old DELAY tile has a mode-tagged excursion face. Closed source
labels and side-tagged source labels cannot have that shape, in arbitrary
frames. This supplies the E exclusion left explicit in checkpoint 01.
No physical stock is expanded, and no full gate contact claim is made.
-/
set_option autoImplicit false

namespace Tile.Construction.Orientation.Retention

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Construction.Orientation.Projection

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E

/-- Any source tile with closed labels excludes every framed DELAY boundary
query after a frozen frame. The statement is facewise and stock-independent. -/
theorem query_ne_frozen_closed (tile : PhysicalTile 3 String)
    (closed : ∀ (e : Direction 3) (label : String),
      tile e = some label → Tile.Construction.Labels.SourceLabelGrammar.Closed label)
    (turn : Fin 4) (query : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query)
        (frame : Fin 4)
    (e : Direction 3) :
    Tile.Construction.Frames.Frozen.tile turn tile e ≠
      some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery query frame) := by
  intro h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨label,hlabel,heq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨stem,mode,hmode⟩ := Tile.Construction.Passes.Delay.DepositProbeTailBoundary.query_mode
      query
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.mode_ne_closed stem mode label
    (closed _ label hlabel) frame turn
    (by simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery,hmode,
      Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using heq.symm)

/-- The deleted set's mandatory excursion face rules out a closed-label source.
This is E exclusion, rather than an assumption about family disjointness. -/
theorem frozen_closed_not_E (tile : PhysicalTile 3 String)
    (closed : ∀ (e : Direction 3) (label : String),
      tile e = some label → Tile.Construction.Labels.SourceLabelGrammar.Closed label)
    (turn : Fin 4) :
    Tile.Construction.Frames.Frozen.tile turn tile ∉
        Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  intro hdeleted
  obtain ⟨e,mode,parity,phase,bit,first,final,index,frame,hface⟩ :=
    Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx _ hdeleted
  exact query_ne_frozen_closed tile closed turn
    (.excursion mode parity phase bit first final index) frame e hface

theorem bgate_source_closed (turn : Fin 4) (e : Direction 3) (label : String)
    (hface : Tile.Construction.Frames.FrozenBgate.sourceKey turn e = some label) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed label := by
  obtain ⟨stem,rfl⟩ :=
    Tile.Construction.Passes.Delay.BgateExclusion.sourceKey_closed turn e label hface
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.append_closed stem

theorem bgate_not_E (turn : Fin 4) :
    Tile.Construction.Frames.FrozenBgate.frameKey turn ∉
        Tile.Construction.Passes.Delay.DepositRepairStock.E :=
  frozen_closed_not_E (Tile.Construction.Frames.FrozenBgate.sourceKey turn)
      (bgate_source_closed turn) turn

theorem bgate_member_star (turn : Fin 4) :
    Tile.Construction.Frames.FrozenBgate.frameKey turn ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  (Tile.Construction.Orientation.Gates.member_star_iff turn).mpr (bgate_not_E turn)

/-- The installed side input is exactly the shared side/frame spelling, with
the source side and the outer frame kept separate. -/
theorem side_inputLabel (side turn : Fin 4) :
    Tile.Construction.Frames.FrozenBgateSides.inputLabel side turn =
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side
          "c43-r1-ret[D,gate]" side) turn := by
  unfold Tile.Construction.Frames.FrozenBgateSides.inputLabel
  rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame]
  apply congrArg (fun label => Tile.Construction.Labels.SourceSpell.frame label turn)
  change ("c43-r1-ret[D,gate]" ++ "#side") ++ toString side.val =
    "c43-r1-ret[D,gate]" ++ ("#side" ++ toString side.val)
  exact String.append_assoc

theorem query_ne_side (side turn : Fin 4)
    (query : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query) (frame : Fin 4)
        (e : Direction 3) :
    Tile.Construction.Frames.FrozenBgateSides.key side turn e ≠
      some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery query frame) := by
  intro h
  by_cases he : e = Tile.Construction.Frames.FrozenBgateSides.inputDir side turn
  · subst e
    have heq : Tile.Construction.Frames.FrozenBgateSides.inputLabel side turn =
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery query frame :=
      Option.some.inj ((Tile.Construction.Frames.FrozenBgateSides.key_input side turn).symm.trans h)
    obtain ⟨stem,mode,hmode⟩ := Tile.Construction.Passes.Delay.DepositProbeTailBoundary.query_mode
        query
    exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.mode_ne_side stem mode
      "c43-r1-ret[D,gate]" frame turn side
      (by simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery,hmode,
          side_inputLabel]
        using heq.symm)
  · rw [Tile.Construction.Frames.FrozenBgateSides.key_other side turn e he] at h
    exact query_ne_frozen_closed
      (Tile.Construction.Frames.FrozenBgate.sourceKey
          (Tile.Construction.Frames.FrozenBgateSides.totalFrame side turn))
      (bgate_source_closed (Tile.Construction.Frames.FrozenBgateSides.totalFrame side turn))
      (Tile.Construction.Frames.FrozenBgateSides.totalFrame side turn) query frame e h

theorem bgate_side_not_E (side turn : Fin 4) :
    Tile.Construction.Frames.FrozenBgateSides.key side turn ∉
        Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  intro hdeleted
  obtain ⟨e,mode,parity,phase,bit,first,final,index,frame,hface⟩ :=
    Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx _ hdeleted
  exact query_ne_side side turn
    (.excursion mode parity phase bit first final index) frame e hface

theorem side_support (side turn : Fin 4) (e : Direction 3)
    (h : Tile.Construction.Frames.FrozenBgateSides.key side turn e ≠ none) :
    e = Tile.Construction.Frames.FrozenBgateSides.inputDir side turn ∨ e = zp := by
  by_cases he : e = Tile.Construction.Frames.FrozenBgateSides.inputDir side turn
  · exact Or.inl he
  · rw [Tile.Construction.Frames.FrozenBgateSides.key_other side turn e he] at h
    exact Tile.Construction.Orientation.Gates.support
      (Tile.Construction.Frames.FrozenBgateSides.totalFrame side turn) e h

theorem bgate_side_member_U0 (side turn : Fin 4) :
    Tile.Construction.Frames.FrozenBgateSides.key side turn ∈
        Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  apply Tile.Construction.Family.Inventory.mem_stock.mpr
  refine ⟨.bgateSide side turn,?_⟩
  rw [Tile.Construction.Orientation.Gates.side_catalog_stock]
  exact Finset.mem_singleton_self _

theorem bgate_side_not_delete6 (side turn : Fin 4) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        (Tile.Construction.Frames.FrozenBgateSides.key side turn) := by
  intro hdelete
  obtain ⟨frame,parity,_,heq⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp
      hdelete
  have hcover : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
      (Tile.Construction.Frames.FrozenBgateSides.key side turn) :=
    ⟨Tile.Construction.Frames.FrozenBgateSides.inputDir side turn,zp,side_support side turn⟩
  rw [heq] at hcover
  exact Tile.Construction.Passes.Delay.DepositRepairStock.not_cover_of_three _
    (Tile.Construction.Passes.Delay.DepositRepairStock.oldFork_three frame parity) hcover

theorem bgate_side_member_U5 (side turn : Fin 4) :
    Tile.Construction.Frames.FrozenBgateSides.key side turn ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
  (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff _).mpr
    (Or.inl ⟨bgate_side_member_U0 side turn,bgate_side_not_delete6 side turn⟩)

theorem bgate_side_member_star (side turn : Fin 4) :
    Tile.Construction.Frames.FrozenBgateSides.key side turn ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star _ (bgate_side_member_U5 side turn)
    (bgate_side_not_E side turn)

/-- The smallest source constructors now have unconditional actual-U* roles.
Their contact obligation is intentionally not bundled into this datatype. -/
inductive Source where
  | gate (turn : Fin 4)
  | side (side turn : Fin 4)

def sourcePhysical : Source → PhysicalTile 3 String
  | .gate turn => Tile.Construction.Frames.FrozenBgate.frameKey turn
  | .side side turn => Tile.Construction.Frames.FrozenBgateSides.key side turn

def sourcePred : Source → Direction 3
  | .gate turn => Tile.Construction.Orientation.Gates.input turn
  | .side side turn => Tile.Construction.Frames.FrozenBgateSides.inputDir side turn

theorem source_input (source : Source) :
    ∃ label : String, sourcePhysical source (sourcePred source) = some label := by
  cases source with
  | gate turn => exact ⟨_,Tile.Construction.Orientation.Gates.input_face turn⟩
  | side side turn => exact ⟨_,Tile.Construction.Frames.FrozenBgateSides.key_input side turn⟩

theorem source_member_star (source : Source) :
    sourcePhysical source ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  cases source with
  | gate turn => exact bgate_member_star turn
  | side side turn => exact bgate_side_member_star side turn

end Tile.Construction.Orientation.Retention

#check Tile.Construction.Orientation.Retention.frozen_closed_not_E
#check Tile.Construction.Orientation.Retention.bgate_side_member_star
#print axioms Tile.Construction.Orientation.Retention.bgate_member_star
#print axioms Tile.Construction.Orientation.Retention.bgate_side_member_star
