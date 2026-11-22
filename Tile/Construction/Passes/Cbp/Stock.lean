/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Cbp.StationLinks
import Tile.Construction.Odd.RowStock
import Tile.Construction.Intake.Stock
import Tile.Construction.Family.CodebookPremisesProved

/-!
# CBP station tiles are U* tiles (`ScriptStock`, CBP part)

Every placed CBP station tile (`Tile.Construction.Passes.Cbp.StationLinks.stationMoves`) and every
handoff head of a live key (`headMove`, the tile of `CbpExit.extraMoves`) lies in the repaired stock
`Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock`:

* the raw tile is in the side data's stock (`Data.tile_mem_stock`; heads from `exitHeadB`);
* its rendering is in the `.cbp side` family of the pre-repair inventory
  (`Tile.Construction.Passes.Lift.ElbowRows.sourceString_mem`, as in
  `Tile.Construction.Odd.RowStock.render_mem_simulator`);
* the seam repair fixes it: every face of a rendering is a framed CBP spelling, which is
  guide-free (`Tile.Construction.Odd.RowStock.cbp_spell_gstem` with the proved codebook premise
  `Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced`), while every old fork
  shows a framed guide label (`Tile.Construction.Family.ApexSeamF0GuideFree.oldFork_guide`);
* the seam step `Tile.Construction.Intake.Stock.seam_mem_star` for the non-F family `.cbp side`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Stock

open Tile.ATAM Tile.Geometry
open Tile.Construction.Select.Select
open Tile.Construction.Passes.Cbp.StationLinks
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- The station rendering is the `Tile.Construction.Passes.Lift.ElbowRows` rendering. -/
theorem render_eq (side : Fin 4) (odd : Bool) (t : PTile) :
    Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
            t) =
      Tile.Construction.Passes.Lift.ElbowRows.render side odd t := by
  unfold Tile.Construction.Passes.Lift.ElbowRows.render
      Tile.Construction.Passes.Lift.ElbowRows.sourceString
  congr 1
  funext q
  simp only [GlueLift.liftTile_apply, Option.map_map]
  rfl

theorem source_stock (side : Fin 4) (odd : Bool) (t : PTile)
    (ht : t ∈ (cbpData side odd).stock) : t ∈ (Tile.Construction.Passes.Lift.ElbowRows.sourceData
        side odd).stock := by
  cases odd with
  | false => exact ht
  | true => rw [Tile.Construction.Passes.Lift.ElbowRows.data_odd_stock]; exact ht

/-- **No rendered CBP tile is an old fork.** -/
theorem render_ne_oldFork (side : Fin 4) (odd : Bool) (t : PTile) :
    ∀ (j : Fin 4) (p : Bool), Tile.Construction.Passes.Lift.ElbowRows.render side odd t ≠
        Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p := by
  intro j p he
  have hf := congrFun he (Tile.Construction.Race.Race55Source.rot j Tile.Checker.TreeStock.xm)
  rw [Tile.Construction.Family.ApexSeamF0GuideFree.oldFork_guide] at hf
  simp only [Tile.Construction.Passes.Lift.ElbowRows.render,
      Tile.Construction.Frames.Frozen.tile_apply,
      Tile.Construction.Passes.Lift.ElbowRows.sourceString,
    GlueLift.liftTile_apply, Option.map_map] at hf
  obtain ⟨l, -, hlab⟩ := Option.map_eq_some_iff.mp hf
  exact Tile.Construction.Family.ApexSeamF0GuideFree.GStem.guideFree
    (Tile.Construction.Odd.RowStock.cbp_spell_gstem
        Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced side (odd, l))
    _ _ p hlab

/-- **A rendered tile of the side's stock is a U* tile.** -/
theorem render_mem_star (side : Fin 4) (odd : Bool) (t : PTile)
    (ht : t ∈ (cbpData side odd).stock) :
    Tile.Construction.Passes.Lift.ElbowRows.render side odd t ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hfam : Tile.Construction.Passes.Lift.ElbowRows.render side odd t ∈
      (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp side)).stock := by
    change Tile.Construction.Passes.Lift.ElbowRows.render side odd t ∈
        (Tile.Construction.Family.Select.physicalFamily side).stock
    apply Tile.Construction.Frames.Frozen.mem_stock_image
    rw [Tile.Construction.Family.Select.stringFamily, Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union.mpr
    left
    exact Tile.Construction.Passes.Lift.ElbowRows.sourceString_mem side odd t
        (source_stock side odd t ht)
  have hfix := Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne _
      (render_ne_oldFork side odd t)
  rw [← hfix]
  exact Tile.Construction.Intake.Stock.seam_mem_star (f := .cbp side) trivial hfam

/-- The heads of the live keys are extras. -/
theorem exitHeadB_mem (D : Data) {κ : Kind} (h : D.exitHeadB κ = true) :
    ∀ k ∈ D.liveKeys, D.head k ∈ D.extras := by
  intro k hk
  unfold Data.exitHeadB at h
  simp only [Bool.and_eq_true] at h
  have hf := of_decide_eq_true (List.all_eq_true.mp h.2 k hk)
  have hmem : D.head k ∈ D.extras.filter fun v => decide (v ym = some (D.resetClass, [k])) := by
    rw [hf]; exact List.mem_singleton_self _
  exact (List.mem_filter.mp hmem).1

theorem wf_head_mem {D : Data} (hW : D.WF) : ∀ k ∈ D.liveKeys, D.head k ∈ D.extras := by
  obtain ⟨x, -, -, -, hhd⟩ := wf_exits hW false false
  exact exitHeadB_mem D hhd

theorem cbp_head_mem (side : Fin 4) (odd : Bool) :
    ∀ k ∈ (cbpData side odd).liveKeys, (cbpData side odd).head k ∈ (cbpData side odd).stock := by
  intro k hk
  apply ((cbpData side odd).mem_stock _).2 (Or.inr ?_)
  unfold cbpData at hk ⊢
  cases odd with
  | false => exact wf_head_mem (even_wf side) k hk
  | true => exact wf_head_mem (odd_wf side) k hk

end Tile.Construction.Passes.Cbp.Stock

#print axioms Tile.Construction.Passes.Cbp.Stock.render_ne_oldFork
#print axioms Tile.Construction.Passes.Cbp.Stock.render_mem_star
