/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationSelectSourceContact
import Tile.Section4.Round3.R5StarOrientationSelectOccurrenceChecked
import Tile.Section4.Round3.R5StarOrientationSelectFibre

/-!
# Whole-U* contact orientation for arbitrary even SELECT station occurrences

Every positive whole-stock contact is either on the actual predecessor,
or an actual even station occurrence with the correct predecessor,
or an actual head extra with its nonblank native ym input. All source
aliases remain available; neither unique-row nor reachable-row assumptions
are used. The returned head extras still need their own keyed-return
output law before the combined carrier can be called closed.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationSelectContact

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open PassDriverSelect PassDriverChoice R5SelExhaustion R5NativeSelectClassifier
open R5StarOrientationSelectOccurrence R5StarOrientationSelectOccurrenceChecked
open R5StarOrientationSelectSourceContact R5StarOrientationSelectFibre
open DelayDepositRepairStock

attribute [local irreducible] Inventory.stock Family.stock Data.stock Data.rows
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E
  DelayDepositRepairStock.N

/-- The exact source incoming set provides a stock witness and a matching
source face. The already proved source-index exactness is used symbolically. -/
theorem source_incoming_faces (k : Fin 4) (t v : PTile) (d : Direction 3)
    (l : Label) (ht : t d = some l)
    (hv : v ∈ incomingTiles (srcSys (tab k)) t d) :
    v ∈ (tab k).base.data.stock ∧ v d.opposite = some l := by
  have hi : v ∈ indexedIncoming (srcSys (tab k)) (selIndex (srcSys (tab k))) t d := by
    rw [exactAt_selIndex (srcSys (tab k)) rfl t d]
    exact hv
  exact (mem_indexedIncoming (srcSys (tab k)) rfl t d l ht v).mp hi

/-- Every positive contact of every actual even station occurrence is
classified over the entire repaired U* inventory. The final branch returns
real source extras with their correct input; their own outgoing law is not
assumed or asserted. -/
theorem positive_contact {k : Fin 4} (o : EvenOccurrence k)
    (other : PhysicalTile 3 String) (e : Direction 3)
    (hstock : other ∈ starInventory.stock)
    (hpositive : 0 < bondStrength R5Platform.glue.interactionLaw o.tile other e) :
    (e = o.pred ∧ ∃ label : String,
      o.tile o.pred = some label ∧ other o.pred.opposite = some label) ∨
    (∃ z : EvenOccurrence k, other = z.tile ∧ e.opposite = z.pred) ∨
    (∃ v : PTile, v ∈ (tab k).base.data.extras ∧
      other = renderSelect k false v ∧ e.opposite = σk k ym ∧ v ym ≠ none) := by
  obtain ⟨label, hsource, hother⟩ :=
    R5StarOrientationProjection.positive_faces _ _ _ hpositive
  let perm : Direction 3 ≃ Direction 3 :=
    FrameAction.dirPerm (QT.rhoPow (CBPElbow.cbpFrameIndex k).val)
  let d : Direction 3 := perm.symm e
  have he : σk k d = e := by
    change perm (perm.symm e) = e
    exact Equiv.apply_symm_apply _ _
  by_cases hd : d = o.sourcePred
  · have heq : e = o.pred := he.symm.trans (congrArg (σk k) hd)
    refine Or.inl ⟨heq, label, ?_, ?_⟩
    · rw [← heq]
      exact hsource
    · rw [← heq]
      exact hother
  · right
    change renderSelect k false o.sourceTile e = some label at hsource
    rw [← he, render_face] at hsource
    obtain ⟨l, hl, hlabel⟩ := Option.map_eq_some_iff.mp hsource
    have hlabel' : label = R5SelectFibres.rlab k l := hlabel.symm
    have hnonblank : o.sourceTile d ≠ none := by
      rw [hl]
      exact Option.some_ne_none l
    have hc := occurrence_checked o d hnonblank hd
    have hm : other ∈ starInventory.fibre (σk k d).opposite
        (some (R5SelectFibres.rlab k l)) := by
      apply Inventory.mem_fibre.mpr
      refine ⟨hstock, ?_⟩
      simpa only [he, hlabel'] using hother
    rw [checked_star_fibre k o.sourceTile o.source_mem d l hl hc] at hm
    obtain ⟨v, hv, hvphys⟩ := Finset.mem_image.mp hm
    obtain ⟨hvstock, hvface⟩ := source_incoming_faces k o.sourceTile v d l hl hv
    rcases source_receiver_orientation o d l hl hd v hvstock hvface with
      ⟨z, rfl, hpred⟩ | ⟨hextra, hpred, hin⟩
    · refine Or.inl ⟨z, hvphys.symm, ?_⟩
      change e.opposite = σk k z.sourcePred
      rw [← he, σk_opp, hpred]
    · refine Or.inr ⟨v, hextra, hvphys.symm, ?_, hin⟩
      rw [← he, σk_opp, hpred]

end Tile.Section4.Round3.R5StarOrientationSelectContact

#print axioms Tile.Section4.Round3.R5StarOrientationSelectContact.positive_contact
