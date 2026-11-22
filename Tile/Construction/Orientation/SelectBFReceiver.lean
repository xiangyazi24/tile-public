/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.SelectKeyedClassifier

/-!
# BF receiver transport without a nonlaunch restriction

The accepted receiver-classifier proof is reused with its sole namespace
consequence made explicit. Actual BF launches will discharge this premise
from their source spelling. Receiver alternatives retain provenance and
do not assert or assume contact closure.
-/
set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectBFReceiver

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Select.Select (Label PTile)
open Tile.Construction.Family.SelectSpelling (spell)
open Tile.Construction.Native.SelectClassifier (renderSelect)
open Tile.Construction.Select.Fibres (render_face_opp)
open Tile.Construction.Labels.SelExhaustion (σk σk_symm σk_opp render_eq liftTile_comp DigitBF
    cbp_face_class)
open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)
open Tile.Construction.Orientation.SelectKeyedClassifier (Receiver queryLabel rendered_face)
open Tile.Construction.Family.SelectKeyedRoute (Key Port Index)
open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- Actual old-inventory provenance uses only the concrete BF namespace. -/
theorem receiver_U0_BF (k : Fin 4) (parity : Bool) (key : Key) (p : Port)
    (hLd : DigitBF k (queryLabel k parity key p)) (e : Direction 3) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock)
    (hul : u (σk k e).opposite = some (queryLabel k parity key p)) :
    Receiver k parity key p e u := by
  obtain ⟨fam, hfam⟩ := (Tile.Construction.Family.Inventory.mem_stock
      (I := Tile.Construction.Labels.Inventory.r5Inventory) (t := u)).1 hu
  by_cases hf : ∃ k', fam = .cbp k'
  · obtain ⟨k', rfl⟩ := hf
    by_cases hk : k' = k
    · subst hk
      have hfam' : u ∈ (Tile.Construction.Family.Select.physicalFamily k').stock := hfam
      have hfam'' := hfam'
      rw [Tile.Construction.Family.Select.stock_physicalFamily] at hfam''
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hfam''
      rw [Tile.Construction.Family.Select.stringFamily, Tile.Construction.Family.Family.stock_union,
          Finset.mem_union] at hv
      rcases hv with hv | hv
      · rw [Tile.Construction.Family.Select.stationStringFamily,
          Tile.Construction.Family.Family.stock_lift, Tile.Construction.Family.Select.cbp_data,
          Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily] at hv
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
        rcases Finset.mem_union.mp hw with hw | hw
        · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hw
          have hre :
              Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              k')
              (GlueLift.liftTile (spell k')
                (GlueLift.liftTile (fun l => (false, l)) s')) = renderSelect k' false s' :=
            (render_eq k' s').symm
          rw [hre] at hul ⊢
          rw [render_face_opp] at hul
          obtain ⟨l', hl', hL'⟩ := Option.map_eq_some_iff.mp hul
          have hsp := Tile.Construction.Frames.Frozen.label_injective _ hL'
          exact Or.inl ⟨s', hs', l', hl', hsp, rfl⟩
        · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hw
          have hre :
              Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              k')
              (GlueLift.liftTile (spell k')
                (GlueLift.liftTile (fun l => (true, l)) s')) = renderSelect k' true s' := by
            rw [liftTile_comp] <;> rfl
          rw [hre] at hul ⊢
          rw [render_face_opp] at hul
          obtain ⟨l', hl', hL'⟩ := Option.map_eq_some_iff.mp hul
          exact Or.inr (Or.inl ⟨s', hs', l', hl', Tile.Construction.Frames.Frozen.label_injective _
              hL', rfl⟩)
      · obtain ⟨idx, hidx⟩ := Tile.Construction.Family.Family.mem_stock.mp hv
        subst hidx
        rw [σk_opp, Tile.Construction.Frames.Frozen.tile_apply, σk_symm] at hul
        change ((Tile.Construction.Family.SelectKeyedRoute.sourceFaces idx.role e.opposite).map
          (Tile.Construction.Family.SelectKeyedRoute.spell k' idx.parity idx.key)).map
          (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              k')) = some (queryLabel k' parity key p) at hul
        obtain ⟨a, ha, hL'⟩ := Option.map_eq_some_iff.mp hul
        obtain ⟨pt, hpt, rfl⟩ := Option.map_eq_some_iff.mp ha
        exact Or.inr (Or.inr (Or.inl ⟨idx, pt, hpt,
          Tile.Construction.Frames.Frozen.label_injective _ hL', rfl⟩))
    · exfalso
      obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hfam
      rcases cbp_face_class Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced k'
          i _ _ hul with h1 | h1
      · exact hk (h1.inj hLd)
      · exact h1.not_BFNs hLd.BFNs
  · have hne : ∀ s, fam ≠ .cbp s := fun s h => hf ⟨s, h⟩
    obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hfam
    have hbf : Tile.Construction.Labels.BFNamespaceCensus.BFNs (queryLabel k parity key p) :=
        hLd.BFNs
    exact Or.inr (Or.inr (Or.inr ⟨fam, hne, hfam,
      Tile.Construction.Labels.BFNamespaceCensus.bf_census
          Tile.Construction.Family.CodebookPremisesProved.q6eCodebookBF
          Tile.Construction.Family.CodebookPremisesProved.retCodebookBF fam hne i _ _ hul hbf⟩))

private def reference (k : Fin 4) (idx : Index) : System 3 String :=
  Tile.Construction.Travel.TdnJ.oneTileSystem Tile.Construction.Platform.TileNumbering.glue
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock
    (renderKeyed k idx) (Tile.Construction.Orientation.SelectKeyedRoles.member_U5 k idx)

/-- The exact repaired-stock transfer applies to every actual BF source
face, including a BF launch. The subtraction by E is retained. -/
theorem bf_star_fibre (k : Fin 4) (idx : Index) (e : Direction 3) (p : Port)
    (h : Tile.Construction.Family.SelectKeyedRoute.sourceFaces idx.role e = some p)
    (hLd : DigitBF k (queryLabel k idx.parity idx.key p)) :
    starInventory.fibre (σk k e).opposite (some (queryLabel k idx.parity idx.key p)) =
      Tile.Construction.Labels.Inventory.r5Inventory.fibre (σk k e).opposite
        (some (queryLabel k idx.parity idx.key p)) \ E := by
  have hface := rendered_face k idx e p h
  have hbf : Tile.Construction.Labels.BFNamespaceCensus.BFNs (queryLabel k idx.parity idx.key p) :=
      hLd.BFNs
  have h5 := Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.incomingTiles_eq_fibre
    (reference k idx) rfl (fun _ => Nat.one_pos) (renderKeyed k idx) (σk k e)
    (queryLabel k idx.parity idx.key p) hface
  have h0 := Tile.Construction.Labels.SelExhaustion.installed_incoming_eq_oldFibre (reference k idx)
      rfl
    (fun _ => Nat.one_pos) (renderKeyed k idx) (σk k e)
    (queryLabel k idx.parity idx.key p) hface hbf
  have hU5 := h5.symm.trans h0
  rw [Tile.Construction.Passes.Delay.DepositRepairFibres.star_fibre, hU5,
    Tile.Construction.Orientation.SelectFibre.new_fibre_empty_of_cbp_owned k (renderKeyed k idx)
      (Tile.Construction.Orientation.SelectKeyedFibre.keyed_owning k idx) (σk k e)
      (queryLabel k idx.parity idx.key p) hface, Finset.union_empty]

/-- Exact whole-U* provenance with the source's proved BF namespace.
No old receiver survival or contact law is presumed. -/
theorem receiver_star_BF (k : Fin 4) (idx : Index) (e : Direction 3) (p : Port)
    (h : Tile.Construction.Family.SelectKeyedRoute.sourceFaces idx.role e = some p)
    (hLd : DigitBF k (queryLabel k idx.parity idx.key p))
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (hul : u (σk k e).opposite = some (queryLabel k idx.parity idx.key p)) :
    Receiver k idx.parity idx.key p e u := by
  have hf : u ∈ starInventory.fibre (σk k e).opposite
      (some (queryLabel k idx.parity idx.key p)) := Tile.Construction.Family.Inventory.mem_fibre.mpr
          ⟨hu, hul⟩
  rw [bf_star_fibre k idx e p h hLd] at hf
  have hold : u ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock :=
    (Tile.Construction.Family.Inventory.mem_fibre.mp (Finset.mem_sdiff.mp hf).1).1
  exact receiver_U0_BF k idx.parity idx.key p hLd e u hold hul

end Tile.Construction.Orientation.SelectBFReceiver

#print axioms Tile.Construction.Orientation.SelectBFReceiver.receiver_star_BF
