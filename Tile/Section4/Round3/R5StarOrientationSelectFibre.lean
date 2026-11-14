/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationSelectChecked

/-!
# Set-valued whole-U* fibres for every actual even SELECT station face

The final theorem
closes the installed certificate domain using slot_checked, then transports
its exact source receiver image through U5→U*. Every old receiver survives E
by actual CBP ownership; every inserted N alias is excluded structurally.
No singleton/unique-row assertion, reachable restriction, or external closure
hypothesis is used. Predecessor orientation of the source receiver image is
proved separately; this module does not claim PaperStatic.Valid.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationSelectFibre

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open PassDriverSelect PassDriverChoice
open R5NativeSelectClassifier R5SelExhaustion R5SelectCertNative
open R5StarOrientationSelectHeader R5StarOrientationSelectChecked
open DelayStructuralControl DelayDepositRepairStock DelayDepositRepairInternal

attribute [local irreducible] Inventory.stock Family.stock Data.stock Data.rows
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E
  DelayDepositRepairStock.N

/-- All faces of actual CBP members exclude new DELAY aliases. Membership in
U0 already suffices for the old-string length bound; no U5 premise is added. -/
theorem new_fibre_empty_of_cbp_owned (k : Fin 4) (witness : PhysicalTile 3 String)
    (hown : witness ∈ (FamilySelect.physicalFamily k).stock)
    (face : Direction 3) (label : String) (hface : witness face = some label)
    (e : Direction 3) : newFibre e (some label) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro tile htile
  obtain ⟨hN, hnew⟩ := (mem_newFibre _ _ tile).mp htile
  obtain ⟨a, frame, i, rfl⟩ := (mem_N_iff tile).mp hN
  rcases newTile_boundary_or_fresh a frame i e label hnew with
    ⟨_, _, hreset⟩ | ⟨n, hfresh⟩ | ⟨d, boundary, hfinal, _, hboundary⟩
  · rw [hreset, DelayDepositBoundaryEncoding.boundary_reset] at hface
    exact cbp_query_ne k witness hown face
      (.reset a.1 a.2.1 (.live (key a))) frame hface
  · have hold : witness ∈ DelayDepositRepairLabels.oldStock := by
      rw [DelayDepositRepairLabels.oldStock]
      apply Finset.mem_union_left
      exact Inventory.mem_stock.mpr ⟨.cbp k, hown⟩
    exact DelayDepositRepairLabels.freshRendered_ne_old_face
      (fields a n) frame witness hold face label hface hfresh.symm
  · obtain ⟨phase, bit, first, final, hkey⟩ := key_deposit a
    rw [hkey] at hfinal
    cases final with
    | false =>
      simp only [DelayStructuralRoutePrefix.prefixFinal] at hfinal
      have hlabel := congrArg Prod.snd (Option.some.inj hfinal)
      dsimp only [Prod.snd] at hlabel
      rw [hboundary, ← hlabel, DelayDepositBoundaryEncoding.boundary_tail] at hface
      exact cbp_query_ne k witness hown face
        (.tail a.1 a.2.1 (.deposit phase bit first false)) frame hface
    | true =>
      simp only [DelayStructuralRoutePrefix.prefixFinal] at hfinal
      have hlabel := congrArg Prod.snd (Option.some.inj hfinal)
      dsimp only [Prod.snd] at hlabel
      rw [hboundary, ← hlabel, DelayDepositRepairLabels.boundary_gate] at hface
      exact cbp_gate_ne k witness hown face a.1
        (uniformLaunch a.2.1 phase) ((1 : Fin 4) + frame) hface

/-- Auxiliary temperature-one system: only its exact U5 tile set is used. -/
private def reference : System 3 String :=
  TravelTdnJ.oneTileSystem R5Platform.glue P5SeamRepair.r5InventorySeam.stock
    (nextTile 0) (next_member_U5 0)

/-- Source-to-installed fibre transport on the precise Checked domain.
This helper's domain is discharged by the unconditional slot theorem below. -/
theorem checked_U5_fibre (k : Fin 4) (t : PTile) (e : Direction 3) (l : Label)
    (hface : t e = some l) (hchecked : Checked (tab k) t e) :
    P5SeamRepair.r5InventorySeam.fibre (σk k e).opposite
      (some (R5SelectFibres.rlab k l)) =
      (incomingTiles (srcSys (tab k)) t e).image (renderSelect k false) := by
  have hc := R5CertSelNativeProved.certSel_installed k reference rfl rfl
    (fun _ => Nat.one_pos)
  have hrecv := (exhaustion_of_certSel _ _ _ _ _ hc) t e hchecked
  have hphysical : renderSelect k false t (σk k e) =
      some (R5SelectFibres.rlab k l) := by
    rw [render_face, hface] <;> rfl
  have hf := P5SeamRepair.r5InventorySeam.incomingTiles_eq_fibre
    reference rfl (fun _ => Nat.one_pos) (renderSelect k false t) (σk k e)
    (R5SelectFibres.rlab k l) hphysical
  exact hf.symm.trans hrecv

/-- Set-valued transfer retains every actual source receiver, including
physical aliases and declared alternatives, without classifying its role. -/
theorem checked_star_fibre (k : Fin 4) (t : PTile)
    (ht : t ∈ (tab k).base.data.stock) (e : Direction 3) (l : Label)
    (hface : t e = some l) (hchecked : Checked (tab k) t e) :
    starInventory.fibre (σk k e).opposite (some (R5SelectFibres.rlab k l)) =
      (incomingTiles (srcSys (tab k)) t e).image (renderSelect k false) := by
  have hown := render_mem k (tab k).base.data (oddD k) (cbp_tab k) t ht
  have hphysical : renderSelect k false t (σk k e) =
      some (R5SelectFibres.rlab k l) := by
    rw [render_face, hface] <;> rfl
  rw [DelayDepositRepairFibres.star_fibre,
    checked_U5_fibre k t e l hface hchecked,
    new_fibre_empty_of_cbp_owned k _ hown _ _ hphysical,
    Finset.union_empty]
  ext u
  simp only [Finset.mem_sdiff]
  constructor
  · exact And.left
  · intro hu
    refine ⟨hu, ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    have hvstock : v ∈ (tab k).base.data.stock := (mem_incomingTiles.mp hv).1
    exact cbp_not_E k _
      (render_mem k (tab k).base.data (oddD k) (cbp_tab k) v hvstock)

/-- Exact whole-U* receiving fibre for every actual even station slot face
other than the initial LU input. No Checked or closure premise is supplied. -/
theorem slot_star_fibre (k : Fin 4) (s : Fin (tab k).base.data.n)
    (b a : Bool) (j : ℕ) (x : Slot)
    (hx : ((tab k).base.data.slots b ((tab k).base.data.pick s b a).1)[j]? = some x)
    (e : Direction 3) (l : Label)
    (hface : (tab k).base.data.tile x.2.1 ((tab k).base.data.rowOf s b a) e = some l)
    (hentry : ¬ (j = 0 ∧ e = zm)) :
    starInventory.fibre (σk k e).opposite (some (R5SelectFibres.rlab k l)) =
      (incomingTiles (srcSys (tab k))
        ((tab k).base.data.tile x.2.1 ((tab k).base.data.rowOf s b a)) e).image
        (renderSelect k false) := by
  have hxmem : x ∈ (tab k).base.data.slots b ((tab k).base.data.pick s b a).1 :=
    List.mem_of_getElem? hx
  apply checked_star_fibre
  · exact (tab k).base.wf.slot_mem_stock s s.isLt b a x hxmem
  · exact hface
  · apply slot_checked k s b a j x hx e
    · rw [hface]
      exact Option.some_ne_none l
    · exact hentry

end Tile.Section4.Round3.R5StarOrientationSelectFibre

#print axioms Tile.Section4.Round3.R5StarOrientationSelectFibre.slot_star_fibre
