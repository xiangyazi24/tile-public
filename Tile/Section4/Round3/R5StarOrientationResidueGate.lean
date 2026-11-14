/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationCone
import Tile.Section4.Round3.N1HeadFibre
import Tile.Section4.Round3.R5StarQ6StationContact
import Tile.Section4.Round3.R5StarSeed
import Tile.Section4.U4.Q6DStructural

/-!
# Orientation: the residue gate law and `ZmClosed`

The residue gate of frame `k` is the repaired DRP head `FrozenFrames.tile k DRPString.repairedHead`
(`gateTile k`): a DRP label on `zm`, the framed odd Q6SER HEAD launch on `zp`, blank elsewhere.
Its `zp` label is the seed port label `runtimeLabel (portCode, k)` (`gate_zp`).

**Receiver classification** (`port_receiver`): every tile of the actual repaired stock U*
(`DelayDepositRepairStock.starInventory`) carrying `runtimeLabel (portCode, k)` on `zm` is the odd
ordinary HEAD `ordinaryHead true k`.  U* is `(U5 \ E) ∪ N`:

* on U5 this is the reader fibre census `N1HeadFibre.head_installed_no_extra` (the frame-`k`
  literal Q6D reader `R5SeedFirstAttach.firstReaderTile`, which is the spelled odd HEAD LU
  `Q6DStructural.reader true false`, `firstReader_eq`);
* no new deposit tile (N) carries the label: it is the framed typed station label
  `labelSpell (.north (.lo true .head 3))` carried by the U5 reader, and
  `R5StarQ6StationContact.N_no_label` excludes every such label from N.

From it:

* `zmClosed_of_head`: `ZmClosed tile` for every cone whose sources include the odd ordinary HEAD
  of each frame (the `hhead` clause of `R5StarOrientationCone.valid` supplies exactly this).
* The gate block (`gateT`, `gate_input_nonblank`, `gate_not_port`, `gate_law`): the gate tile is
  a nonblank U* tile with input `zm` (not a port face), and every positive U* bond of it is on
  `zm` or with an odd HEAD source on its `zm` input.
* `zmClosed_of_gateLaw`: `ZmClosed` via `R5StarOrientationCone.zm_of_gateLaw` for a cone that
  contains the four gates with input `zm`.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationResidueGate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open DelayDepositRepairStock (starInventory)
open R5StarOutgoingSource.PaperStatic (nonblankStock ordinaryHead)
open R5StarOrientationCone (ConeLaw ZmClosed PortFace)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N
  R5StarConstruction.simulator P5SeamRepair.r5InventorySeam

/-! ## The port label and the odd HEAD -/

/-- The seed port label of side `k` is the framed odd Q6SER HEAD launch. -/
theorem port_eq (k : Fin 4) :
    R5SeedInventory.runtimeLabel (SeedColumnsTdn.portCode, k) =
      FrozenFrames.label k DRPString.portLabel := by
  have hname : R5SeedInventory.labelName SeedColumnsTdn.portCode =
      "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]" := by
    simp only [R5SeedInventory.labelName, SeedColumnsTdn.portCode_name, Option.getD_some]
  rw [R5SeedInventory.runtimeLabel, hname]
  exact R5Q6ReaderCensus.render_tgt k

/-- The seed port label is the rendered HEAD launch `loHead`. -/
theorem port_render (k : Fin 4) :
    R5SeedInventory.runtimeLabel (SeedColumnsTdn.portCode, k) =
      FamilyF0TaggedCore.render (R5Q6NativeSpell.loHead, k) := by
  rw [R5SeedInventory.runtimeLabel]
  simp only [R5SeedInventory.labelName, SeedColumnsTdn.portCode_name, Option.getD_some]
  rfl

/-- The literal frame-zero odd Q6D reader is the spelled odd HEAD LU. -/
theorem firstReader_eq :
    Q6StructuralSpelling.physicalSpell (Q6DStructural.reader true false) =
      R5SeedFirstAttach.firstReaderTile := by
  funext ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

theorem readerTile_eq (k : Fin 4) : R5Q6NativeSpell.readerTile k = ordinaryHead true k := by
  rw [R5Q6NativeSpell.readerTile, ordinaryHead, firstReader_eq]

/-- The U5 reader carries the port label on `zm`. -/
theorem reader_zm (k : Fin 4) :
    R5Q6NativeSpell.readerTile k zm = some (FrozenFrames.label k
      (Q6StructuralSpelling.labelSpell (.north (.lo true .head 3)))) := by
  rw [OwnedBaseRecv.spell_portLabel, ← port_eq, R5Q6NativeSpell.readerTile_zm, port_render]

/-! ## Receiver classification over U* -/

/-- **The port receivers.**  Every U* tile with the side-`k` port label on `zm` is the odd
ordinary HEAD of frame `k`. -/
theorem port_receiver (k : Fin 4) (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (hl : u zm = some (R5SeedInventory.runtimeLabel (SeedColumnsTdn.portCode, k))) :
    u = ordinaryHead true k := by
  rcases (DelayDepositRepairStock.mem_star_iff u).mp hu with ⟨h5, -⟩ | hN
  · rw [← readerTile_eq]
    apply N1HeadFibre.head_installed_no_extra k u h5
    rw [hl, port_render]
  · exfalso
    refine R5StarQ6StationContact.N_no_label (.north (.lo true .head 3)) k
      (R5Q6NativeSpell.readerTile k) (R5Q6NativeSpell.readerTile_installed k) zm (reader_zm k)
      u hN zm ?_
    rw [hl, port_eq, OwnedBaseRecv.spell_portLabel]

/-- **`ZmClosed` for every cone containing the odd ordinary HEADs.** -/
theorem zmClosed_of_head {Src : Type} (tile : Src → R5StarOutgoingSource.PaperStatic.Tile)
    (hhead : ∀ turn : Fin 4, ∃ s, (tile s).val = ordinaryHead true turn) : ZmClosed tile := by
  intro u hu l hl hp
  obtain ⟨k, rfl⟩ := hp
  obtain ⟨s, hs⟩ := hhead k
  exact ⟨s, hs.trans (port_receiver k u hu hl).symm⟩

/-! ## The residue gate tile -/

/-- The residue gate of frame `k`. -/
def gateTile (k : Fin 4) : PhysicalTile 3 String := FrozenFrames.tile k DRPString.repairedHead

theorem perm_zp (k : Fin 4) : (FrameAction.dirPerm (QT.rhoPow k.val)) zp = zp := by
  fin_cases k <;> rfl

theorem perm_zm (k : Fin 4) : (FrameAction.dirPerm (QT.rhoPow k.val)) zm = zm := by
  fin_cases k <;> rfl

theorem symm_zp (k : Fin 4) : (FrameAction.dirPerm (QT.rhoPow k.val)).symm zp = zp := by
  fin_cases k <;> rfl

theorem gate_zp (k : Fin 4) :
    gateTile k zp = some (R5SeedInventory.runtimeLabel (SeedColumnsTdn.portCode, k)) := by
  rw [gateTile, FrozenFrames.tile_apply, symm_zp, port_eq]
  simp [DRPString.repairedHead, DRPString.headTile, zp, zm]

theorem gate_zm (k : Fin 4) : ∃ l, gateTile k zm = some l := by
  rw [gateTile, FrozenFrames.tile_apply, R5Q6ReaderCensus.rot_zm]
  exact ⟨FrozenFrames.label k (DRPString.routeEdge false "DRP.PFX" "head" 49),
    by simp [DRPString.repairedHead, DRPString.headTile]⟩

/-- Only `zm` and `zp` of the gate are nonblank. -/
theorem gate_face (k : Fin 4) (e : Direction 3) (l : String) (h : gateTile k e = some l) :
    e = zm ∨ e = zp := by
  rw [gateTile, FrozenFrames.tile_apply] at h
  obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.mp h
  have he := (Equiv.apply_symm_apply (FrameAction.dirPerm (QT.rhoPow k.val)) e).symm
  simp only [DRPString.repairedHead, DRPString.headTile] at ha
  split_ifs at ha with h1 h2
  · left; rw [he, h1, perm_zm]
  · right; rw [he, h2, perm_zp]

theorem gate_mem_U0 (k : Fin 4) : gateTile k ∈ R5Inventory.r5Inventory.stock := by
  rw [Inventory.mem_stock]
  refine ⟨R5Inventory.Fam.drp k, ?_⟩
  change gateTile k ∈ (DRPString.frame k).stock
  exact (DRPString.mem_stock_frame_iff k _).mpr (Or.inr rfl)

theorem gate_not_delete6 (k : Fin 4) : ¬ P5ForkReplacementDesign.Delete6 (gateTile k) := by
  rintro ⟨s, q, -, he⟩
  obtain ⟨l, hl⟩ := gate_zm k
  have h := (congrFun he zm).symm.trans hl
  rw [P5ForkReplacementDesign.oldKey, R5Q6NativeSpell.oldFork_zm_none] at h
  cases h

theorem gate_mem_star (k : Fin 4) : gateTile k ∈ starInventory.stock := by
  apply DelayDepositRepairStock.old_mem_star
  · exact (P5SeamRepair.mem_r5InventorySeam_stock_iff _).2
      (Or.inl ⟨gate_mem_U0 k, gate_not_delete6 k⟩)
  · apply R5StarSeed.foreign_not_E _ (DelayDepositCatalogSources.drp_foreign k)
    change gateTile k ∈ (DRPString.frame k).stock
    exact (DRPString.mem_stock_frame_iff k _).mpr (Or.inr rfl)

theorem gate_mem (k : Fin 4) : gateTile k ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := gate_zm k
  rw [R5StarOrientationProjection.mem_nonblankStock_iff]
  exact ⟨gate_mem_star k, R5StarOrientationProjection.nonblank_of_face _ _ _ hl⟩

/-- The certificate tile of the gate. -/
def gateT (k : Fin 4) : R5StarOutgoingSource.PaperStatic.Tile := ⟨gateTile k, gate_mem k⟩

theorem gateT_val (k : Fin 4) : (gateT k).val = gateTile k := rfl

/-! ## The gate source: input, port exclusion, law -/

/-- The gate's input `zm` is nonblank. -/
theorem gate_input_nonblank (k : Fin 4) : (gateTile k zm).isSome = true := by
  obtain ⟨l, hl⟩ := gate_zm k
  rw [hl]; rfl

/-- The gate's input `zm` is not a port face. -/
theorem gate_not_port (k : Fin 4) : ¬ PortFace (gateTile k) zm := by
  rintro ⟨h, -⟩
  exact absurd h (by decide)

/-- **The residue gate law.**  For every cone whose sources include the odd ordinary HEADs with
input `zm`, every positive U* bond of the gate is on its input `zm`, or with a HEAD source across
the HEAD's input. -/
theorem gate_law {Src : Type} (tile : Src → R5StarOutgoingSource.PaperStatic.Tile)
    (input : Src → Direction 3)
    (hhead : ∀ turn : Fin 4, ∃ s, (tile s).val = ordinaryHead true turn ∧ input s = zm)
    (k : Fin 4) (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (gateTile k) u e) :
    e = zm ∨ ∃ s, (tile s).val = u ∧ e.opposite = input s := by
  obtain ⟨label, hX, hT⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  rcases gate_face k e label hX with h | h
  · exact Or.inl h
  · subst h
    rw [gate_zp] at hX
    cases hX
    have hu' := port_receiver k u hu hT
    obtain ⟨s, hs, hi⟩ := hhead k
    exact Or.inr ⟨s, hs.trans hu'.symm, hi.symm⟩

/-- **`ZmClosed` via `zm_of_gateLaw`**, for a cone containing the four gates with input `zm`. -/
theorem zmClosed_of_gateLaw {Src : Type} (tile : Src → R5StarOutgoingSource.PaperStatic.Tile)
    (input : Src → Direction 3) (hlaw : ConeLaw tile input) (gate : Fin 4 → Src)
    (hg : ∀ k, (tile (gate k)).val = gateTile k) (hgi : ∀ k, input (gate k) = zm) :
    ZmClosed tile :=
  R5StarOrientationCone.zm_of_gateLaw tile input hlaw gate
    (fun k => by rw [hg]; exact gate_zp k)
    (fun k => by rw [hgi]; decide)

end Tile.Section4.Round3.R5StarOrientationResidueGate

#print axioms Tile.Section4.Round3.R5StarOrientationResidueGate.port_eq
#print axioms Tile.Section4.Round3.R5StarOrientationResidueGate.port_receiver
#print axioms Tile.Section4.Round3.R5StarOrientationResidueGate.zmClosed_of_head
#print axioms Tile.Section4.Round3.R5StarOrientationResidueGate.gate_mem
#print axioms Tile.Section4.Round3.R5StarOrientationResidueGate.gate_not_port
#print axioms Tile.Section4.Round3.R5StarOrientationResidueGate.gate_law
#print axioms Tile.Section4.Round3.R5StarOrientationResidueGate.zmClosed_of_gateLaw
