/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarCbpStationLinks
import Tile.Section4.Round3.G10OddRowStockR
import Tile.Section4.Round3.R5StarIntakeStock
import Tile.Section4.Round3.R5CodebookPremisesProved

/-!
# CBP station tiles are U* tiles (`ScriptStock`, CBP part)

Every placed CBP station tile (`R5StarCbpStationLinks.stationMoves`) and every handoff head
of a live key (`headMove`, the tile of `CbpExit.extraMoves`) lies in the repaired stock
`DelayDepositRepairStock.starInventory.stock`:

* the raw tile is in the side data's stock (`Data.tile_mem_stock`; heads from `exitHeadB`);
* its rendering is in the `.cbp side` family of the pre-repair inventory
  (`ElbowRows.sourceString_mem`, as in `G10OddRowStockR.render_mem_simulator`);
* the seam repair fixes it: every face of a rendering is a framed CBP spelling, which is
  guide-free (`G10OddRowStockR.cbp_spell_gstem` with the proved codebook premise
  `R5CodebookPremisesProved.cbpCodebookNamespaced`), while every old fork shows a framed guide
  label (`P5SeamF0GuideFree.oldFork_guide`);
* the seam step `R5StarIntakeStock.seam_mem_star` for the non-F family `.cbp side`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarCbpStock

open Tile.ATAM Tile.Geometry
open Tile.Section4.U4
open PassDriverSelect
open R5StarCbpStationLinks
open R5StarOutgoingSource (NativeFrame cbpData cbpStationOrigin)

attribute [local irreducible] Inventory.stock Family.stock
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M

/-- The station rendering is the `ElbowRows` rendering. -/
theorem render_eq (side : Fin 4) (odd : Bool) (t : PTile) :
    FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
        (GlueLift.liftTile (fun l => FamilySelectSpelling.spell side (odd,l)) t) =
      ElbowRows.render side odd t := by
  unfold ElbowRows.render ElbowRows.sourceString
  congr 1
  funext q
  simp only [GlueLift.liftTile_apply, Option.map_map]
  rfl

theorem source_stock (side : Fin 4) (odd : Bool) (t : PTile)
    (ht : t ∈ (cbpData side odd).stock) : t ∈ (ElbowRows.sourceData side odd).stock := by
  cases odd with
  | false => exact ht
  | true => rw [ElbowRows.data_odd_stock]; exact ht

/-- **No rendered CBP tile is an old fork.** -/
theorem render_ne_oldFork (side : Fin 4) (odd : Bool) (t : PTile) :
    ∀ (j : Fin 4) (p : Bool), ElbowRows.render side odd t ≠ P5ForkReplacementDesign.oldFork j p := by
  intro j p he
  have hf := congrFun he (Race55Source.rot j Tile.Checker.TreeStock.xm)
  rw [P5SeamF0GuideFree.oldFork_guide] at hf
  simp only [ElbowRows.render, FrozenFrames.tile_apply, ElbowRows.sourceString,
    GlueLift.liftTile_apply, Option.map_map] at hf
  obtain ⟨l, -, hlab⟩ := Option.map_eq_some_iff.mp hf
  exact P5SeamF0GuideFree.GStem.guideFree
    (G10OddRowStockR.cbp_spell_gstem R5CodebookPremisesProved.cbpCodebookNamespaced side (odd, l))
    _ _ p hlab

/-- **A rendered tile of the side's stock is a U* tile.** -/
theorem render_mem_star (side : Fin 4) (odd : Bool) (t : PTile)
    (ht : t ∈ (cbpData side odd).stock) :
    ElbowRows.render side odd t ∈ DelayDepositRepairStock.starInventory.stock := by
  have hfam : ElbowRows.render side odd t ∈
      (R5Inventory.r5Inventory.family (.cbp side)).stock := by
    change ElbowRows.render side odd t ∈ (FamilySelect.physicalFamily side).stock
    apply FrozenFrames.mem_stock_image
    rw [FamilySelect.stringFamily, Family.stock_union]
    apply Finset.mem_union.mpr
    left
    exact ElbowRows.sourceString_mem side odd t (source_stock side odd t ht)
  have hfix := SeamRepairTransport.seamRepairAll_fixed_of_ne _ (render_ne_oldFork side odd t)
  rw [← hfix]
  exact R5StarIntakeStock.seam_mem_star (f := .cbp side) trivial hfam

/-- **(d) Every placed CBP station tile is a U* tile.** -/
theorem station_mem_star (side : Fin 4) (odd : Bool) (f : NativeFrame) (L c : Nat) (r : Row)
    (hr : r ∈ (cbpData side odd).rows) :
    ∀ m ∈ stationMoves side odd f L c r, m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  unfold stationMoves at hm
  obtain ⟨slot, hslot, rfl⟩ := List.mem_map.mp hm
  rw [render_eq]
  exact render_mem_star side odd _ ((cbpData side odd).tile_mem_stock r hr slot hslot)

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

/-- **(d) The handoff head of a live key is a U* tile.** -/
theorem head_mem_star (side : Fin 4) (odd : Bool) (f : NativeFrame) (L c k : Nat)
    (hk : k ∈ (cbpData side odd).liveKeys) :
    (headMove side odd f L c k).2 ∈ DelayDepositRepairStock.starInventory.stock := by
  unfold headMove
  rw [render_eq]
  exact render_mem_star side odd _ (cbp_head_mem side odd k hk)

end Tile.Section4.Round3.R5StarCbpStock

#print axioms Tile.Section4.Round3.R5StarCbpStock.render_ne_oldFork
#print axioms Tile.Section4.Round3.R5StarCbpStock.render_mem_star
#print axioms Tile.Section4.Round3.R5StarCbpStock.station_mem_star
#print axioms Tile.Section4.Round3.R5StarCbpStock.head_mem_star
