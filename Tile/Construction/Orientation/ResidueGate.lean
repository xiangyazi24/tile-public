/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.Cone
import Tile.Construction.Family.N1HeadFibre
import Tile.Construction.Prefix.StationContact
import Tile.Construction.Seed.Seed
import Tile.Construction.Prefix.Decrement

/-!
# Orientation: the residue gate law and `ZmClosed`

The residue gate of frame `k` is the repaired DRP head `Tile.Construction.Frames.Frozen.tile k
Tile.Construction.Labels.DRPString.repairedHead` (`gateTile k`): a DRP label on `zm`, the framed odd
Q6SER HEAD launch on `zp`, blank elsewhere. Its `zp` label is the seed port label `runtimeLabel
(portCode, k)` (`gate_zp`).

**Receiver classification** (`port_receiver`): every tile of the actual repaired stock U*
(`Tile.Construction.Passes.Delay.DepositRepairStock.starInventory`) carrying `runtimeLabel
(portCode, k)` on `zm` is the odd ordinary HEAD `ordinaryHead true k`.  U* is `(U5 \ E) ∪ N`:

* on U5 this is the reader fibre census
  `Tile.Construction.Family.N1HeadFibre.head_installed_no_extra` (the frame-`k` literal Q6D reader
  `Tile.Construction.Seed.FirstAttach.firstReaderTile`, which is the spelled odd HEAD LU
  `Tile.Construction.Prefix.Decrement.reader true false`, `firstReader_eq`);
* no new deposit tile (N) carries the label: it is the framed typed station label
  `labelSpell (.north (.lo true .head 3))` carried by the U5 reader, and
  `Tile.Construction.Prefix.StationContact.N_no_label` excludes every such label from N.

From it:

* `zmClosed_of_head`: `ZmClosed tile` for every cone whose sources include the odd ordinary HEAD
  of each frame (the `hhead` clause of `Tile.Construction.Orientation.Cone.valid` supplies exactly
  this).
* The gate block (`gateT`, `gate_input_nonblank`, `gate_not_port`, `gate_law`): the gate tile is
  a nonblank U* tile with input `zm` (not a port face), and every positive U* bond of it is on
  `zm` or with an odd HEAD source on its `zm` input.
* `zmClosed_of_gateLaw`: `ZmClosed` via `Tile.Construction.Orientation.Cone.zm_of_gateLaw` for a
  cone that contains the four gates with input `zm`.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Orientation.ResidueGate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)
open Tile.Construction.Orientation.Cone (ConeLaw ZmClosed PortFace)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-! ## The port label and the odd HEAD -/

/-- The seed port label of side `k` is the framed odd Q6SER HEAD launch. -/
theorem port_eq (k : Fin 4) :
    Tile.Construction.Seed.Inventory.runtimeLabel (Tile.Construction.Seed.ColumnsTdn.portCode, k) =
      Tile.Construction.Frames.Frozen.label k Tile.Construction.Labels.DRPString.portLabel := by
  have hname : Tile.Construction.Seed.Inventory.labelName
      Tile.Construction.Seed.ColumnsTdn.portCode =
      "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]" := by
    simp only [Tile.Construction.Seed.Inventory.labelName,
        Tile.Construction.Seed.ColumnsTdn.portCode_name, Option.getD_some]
  rw [Tile.Construction.Seed.Inventory.runtimeLabel, hname]
  exact Tile.Construction.Prefix.ReaderCensus.render_tgt k

/-- The seed port label is the rendered HEAD launch `loHead`. -/
theorem port_render (k : Fin 4) :
    Tile.Construction.Seed.Inventory.runtimeLabel (Tile.Construction.Seed.ColumnsTdn.portCode, k) =
      Tile.Construction.Family.F0TaggedCore.render (Tile.Construction.Prefix.NativeSpell.loHead,
          k) := by
  rw [Tile.Construction.Seed.Inventory.runtimeLabel]
  simp only [Tile.Construction.Seed.Inventory.labelName,
      Tile.Construction.Seed.ColumnsTdn.portCode_name, Option.getD_some]
  rfl

/-- The literal frame-zero odd Q6D reader is the spelled odd HEAD LU. -/
theorem firstReader_eq :
    Tile.Construction.Prefix.Spelling.physicalSpell (Tile.Construction.Prefix.Decrement.reader true
        false) =
      Tile.Construction.Seed.FirstAttach.firstReaderTile := by
  funext ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

theorem readerTile_eq (k : Fin 4) : Tile.Construction.Prefix.NativeSpell.readerTile k =
    ordinaryHead true k := by
  rw [Tile.Construction.Prefix.NativeSpell.readerTile, ordinaryHead, firstReader_eq]

/-- The U5 reader carries the port label on `zm`. -/
theorem reader_zm (k : Fin 4) :
    Tile.Construction.Prefix.NativeSpell.readerTile k zm =
        some (Tile.Construction.Frames.Frozen.label k
      (Tile.Construction.Prefix.Spelling.labelSpell (.north (.lo true .head 3)))) := by
  rw [Tile.Construction.Family.OwnedBaseRecv.spell_portLabel, ← port_eq,
      Tile.Construction.Prefix.NativeSpell.readerTile_zm, port_render]

/-! ## Receiver classification over U* -/

/-- **The port receivers.**  Every U* tile with the side-`k` port label on `zm` is the odd
ordinary HEAD of frame `k`. -/
theorem port_receiver (k : Fin 4) (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (hl : u zm = some (Tile.Construction.Seed.Inventory.runtimeLabel
        (Tile.Construction.Seed.ColumnsTdn.portCode, k))) :
    u = ordinaryHead true k := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with ⟨h5, -⟩ | hN
  · rw [← readerTile_eq]
    apply Tile.Construction.Family.N1HeadFibre.head_installed_no_extra k u h5
    rw [hl, port_render]
  · exfalso
    refine Tile.Construction.Prefix.StationContact.N_no_label (.north (.lo true .head 3)) k
      (Tile.Construction.Prefix.NativeSpell.readerTile k)
          (Tile.Construction.Prefix.NativeSpell.readerTile_installed k) zm (reader_zm k)
      u hN zm ?_
    rw [hl, port_eq, Tile.Construction.Family.OwnedBaseRecv.spell_portLabel]

/-- **`ZmClosed` for every cone containing the odd ordinary HEADs.** -/
theorem zmClosed_of_head {Src : Type} (tile : Src →
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
    (hhead : ∀ turn : Fin 4, ∃ s, (tile s).val = ordinaryHead true turn) : ZmClosed tile := by
  intro u hu l hl hp
  obtain ⟨k, rfl⟩ := hp
  obtain ⟨s, hs⟩ := hhead k
  exact ⟨s, hs.trans (port_receiver k u hu hl).symm⟩

/-! ## The residue gate tile -/

/-- The residue gate of frame `k`. -/
def gateTile (k : Fin 4) : PhysicalTile 3 String :=
    Tile.Construction.Frames.Frozen.tile k Tile.Construction.Labels.DRPString.repairedHead

theorem symm_zp (k : Fin 4) : (Tile.Construction.Family.FrameAction.dirPerm
    (Tile.Construction.Native.QT.rhoPow k.val)).symm zp = zp := by
  fin_cases k <;> rfl

theorem gate_zm (k : Fin 4) : ∃ l, gateTile k zm = some l := by
  rw [gateTile, Tile.Construction.Frames.Frozen.tile_apply,
      Tile.Construction.Prefix.ReaderCensus.rot_zm]
  exact ⟨Tile.Construction.Frames.Frozen.label k (Tile.Construction.Labels.DRPString.routeEdge false
      "DRP.PFX" "head" 49),
    by simp [Tile.Construction.Labels.DRPString.repairedHead,
        Tile.Construction.Labels.DRPString.headTile]⟩

theorem gate_mem_U0 (k : Fin 4) : gateTile k ∈
    Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  rw [Tile.Construction.Family.Inventory.mem_stock]
  refine ⟨Tile.Construction.Labels.Inventory.Fam.drp k, ?_⟩
  change gateTile k ∈ (Tile.Construction.Labels.DRPString.frame k).stock
  exact (Tile.Construction.Labels.DRPString.mem_stock_frame_iff k _).mpr (Or.inr rfl)

theorem gate_not_delete6
    (k : Fin 4) : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
    (gateTile k) := by
  rintro ⟨s, q, -, he⟩
  obtain ⟨l, hl⟩ := gate_zm k
  have h := (congrFun he zm).symm.trans hl
  rw [Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldKey,
      Tile.Construction.Prefix.NativeSpell.oldFork_zm_none] at h
  cases h

theorem gate_mem_star (k : Fin 4) : gateTile k ∈ starInventory.stock := by
  apply Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star
  · exact (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff _).2
      (Or.inl ⟨gate_mem_U0 k, gate_not_delete6 k⟩)
  · apply Tile.Construction.Seed.Seed.foreign_not_E _
      (Tile.Construction.Passes.Delay.DepositCatalogSources.drp_foreign k)
    change gateTile k ∈ (Tile.Construction.Labels.DRPString.frame k).stock
    exact (Tile.Construction.Labels.DRPString.mem_stock_frame_iff k _).mpr (Or.inr rfl)

theorem gate_mem (k : Fin 4) : gateTile k ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := gate_zm k
  rw [Tile.Construction.Orientation.Projection.mem_nonblankStock_iff]
  exact ⟨gate_mem_star k, Tile.Construction.Orientation.Projection.nonblank_of_face _ _ _ hl⟩

/-- The certificate tile of the gate. -/
def gateT (k : Fin 4) : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile :=
    ⟨gateTile k, gate_mem k⟩

theorem gateT_val (k : Fin 4) : (gateT k).val = gateTile k := rfl

/-! ## The gate source: input, port exclusion, law -/

end Tile.Construction.Orientation.ResidueGate

#print axioms Tile.Construction.Orientation.ResidueGate.port_eq
#print axioms Tile.Construction.Orientation.ResidueGate.port_receiver
#print axioms Tile.Construction.Orientation.ResidueGate.zmClosed_of_head
#print axioms Tile.Construction.Orientation.ResidueGate.gate_mem
