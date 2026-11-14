/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationSelectExtras
import Tile.Section4.Round3.R5StarOrientationSelectHeadSeparation
import Tile.Section4.Round3.R5StarOrientationSelectKeyedTail

/-!
# Exact remaining whole-U* boundary at actual SELECT head outputs

Every actual head-output receiver is an actual odd station receiver or an
actual keyed tailRest-zero constructor. No odd exclusion is assumed, and
this disjunction is not a closed head contact theorem or a certificate.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationSelectHeadBoundary

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open PassDriverSelect R5SelExhaustion R5NativeSelectClassifier
open R5StarOrientationSelectExtras R5StarOrientationSelectKeyedFibre
open R5StarOrientationSelectKeyedTail
open DelayDepositRepairStock

attribute [local irreducible] Inventory.stock Family.stock Data.stock Data.rows
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E
  DelayDepositRepairStock.N

def keyClass (key : Key) : Fin 4 :=
  ⟨keyCode key, by cases key <;> simp [keyCode]⟩

theorem source_mem_even (k : Fin 4) (key : Key) :
    sourceHead key ∈ (FamilySelect.evenData k).stock := by
  rw [← R5CertSelNativeProved.tab_data k]
  exact source_mem k key

/-- The four semantic head outputs are precisely their even keyed tail-zero
spellings. Only the four fixed template constructors and frame parameter are
projected, not the station or physical stock. -/
theorem output_spelling (k : Fin 4) (key : Key) :
    FamilySelectSpelling.spell k (false, (keyCode key, [])) =
      FamilySelectKeyedRouteStructural.spell k false key (.tailEdge 0) := by
  change FamilySelectSpelling.spell k (false, ((keyClass key).val, [])) = _
  rw [R5StarOrientationSelectHeadSeparation.output_spell k (keyClass key)]
  cases key <;> fin_cases k <;> rfl

theorem output_label (k : Fin 4) (key : Key) :
    outputLabel k key = FrozenFrames.label (CBPElbow.cbpFrameIndex k)
      (FamilySelectKeyedRouteStructural.spell k false key (.tailEdge 0)) := by
  exact congrArg (FrozenFrames.label (CBPElbow.cbpFrameIndex k)) (output_spelling k key)

theorem output_bf (k : Fin 4) (key : Key) :
    R5BFNamespaceCensus.BFNs (outputLabel k key) := by
  have hstock : R5SelectFibres.StockLabel k (keyCode key, []) :=
    ⟨sourceHead key, source_mem_even k key, zp, source_output key⟩
  exact ((R5SelectStaticProved.h0 k _ hstock).append _).BFNs

/-- The reference system only supplies the already proved exact U5 stock
to the source's existing BF fibre transport theorem. -/
private def reference (k : Fin 4) (key : Key) : System 3 String :=
  TravelTdnJ.oneTileSystem R5Platform.glue P5SeamRepair.r5InventorySeam.stock
    (tile k key) (member_U5 k key)

/-- Complete U5-to-U0 transfer, with no exception for a reachable subset. -/
theorem output_U5_fibre (k : Fin 4) (key : Key) :
    P5SeamRepair.r5InventorySeam.fibre (output k).opposite
      (some (outputLabel k key)) =
      R5Inventory.r5Inventory.fibre (output k).opposite
        (some (outputLabel k key)) := by
  have h5 := P5SeamRepair.r5InventorySeam.incomingTiles_eq_fibre
    (reference k key) rfl (fun _ => Nat.one_pos) (tile k key) (output k)
    (outputLabel k key) (output_face k key)
  have h0 := installed_incoming_eq_oldFibre (reference k key) rfl
    (fun _ => Nat.one_pos) (tile k key) (output k) (outputLabel k key)
    (output_face k key) (output_bf k key)
  exact h5.symm.trans h0

/-- The exact whole-U* fibre is the old fibre with E removed. Every new N
alias is excluded using actual owning-family membership, not a shape scan.
No assertion that every old receiver survives E is needed for this equality. -/
theorem output_star_fibre (k : Fin 4) (key : Key) :
    starInventory.fibre (output k).opposite (some (outputLabel k key)) =
      R5Inventory.r5Inventory.fibre (output k).opposite
        (some (outputLabel k key)) \ E := by
  rw [DelayDepositRepairFibres.star_fibre, output_U5_fibre k key,
    R5StarOrientationSelectFibre.new_fibre_empty_of_cbp_owned k (tile k key)
      (owning k key) (output k) (outputLabel k key) (output_face k key),
    Finset.union_empty]

/-- Exact unresolved branch: an actual odd numeric station and its matching
downward face. Descriptor bodies and arbitrary templates do not occur here. -/
def OddReceiver (k : Fin 4) (key : Key) (other : PhysicalTile 3 String) : Prop :=
  ∃ v ∈ (FamilySelect.oddData k).elbow.stock, ∃ l : Label,
    v zm = some l ∧
    FamilySelectSpelling.spell k (true, l) =
      FamilySelectSpelling.spell k (false, (keyCode key, [])) ∧
    other = renderSelect k true v

/-- Every actual whole-U* receiver of the head output lies in one of the
two exact remaining source constructors. The odd alternative is retained,
not excluded by a new premise or relabelled as a correctly oriented child. -/
theorem output_receiver (k : Fin 4) (key : Key) (other : PhysicalTile 3 String)
    (hstock : other ∈ starInventory.stock)
    (hface : other (output k).opposite = some (outputLabel k key)) :
    OddReceiver k key other ∨
      ∃ idx : FamilySelectKeyedRouteStructural.Index,
        idx.role = .tailRest 0 ∧ other = renderKeyed k idx := by
  have hf : other ∈ starInventory.fibre (output k).opposite
      (some (outputLabel k key)) := Inventory.mem_fibre.mpr ⟨hstock, hface⟩
  rw [output_star_fibre k key] at hf
  have hold : other ∈ R5Inventory.r5Inventory.stock :=
    (Inventory.mem_fibre.mp (Finset.mem_sdiff.mp hf).1).1
  have hr := actual_receiver_fibre k (sourceHead key) (source_mem_even k key)
    zp (keyCode key, []) (source_output key) other hold hface
  rcases hr with ⟨v, hv, l, hvl, hcanon, _, _⟩ |
      ⟨v, hv, l, hvl, hspell, hphysical⟩ | ⟨idx, p, hp, hspell, hphysical⟩ |
      ⟨f, _, _, hforeign⟩
  · exact (R5StarOrientationSelectHeadSeparation.even_receiver_excluded
      k (keyClass key) v hv l hvl hcanon).elim
  · exact Or.inl ⟨v, hv, l, hvl, hspell, hphysical⟩
  · have hkeyed : renderKeyed k idx (σk k zp).opposite =
        some (FrozenFrames.label (CBPElbow.cbpFrameIndex k)
          (FamilySelectKeyedRouteStructural.spell k false key (.tailEdge 0))) := by
      rw [← hphysical, ← output_label k key]
      exact hface
    exact Or.inr ⟨idx, rendered_tail_zero_role k idx false key hkeyed, hphysical⟩
  · exact (R5StarOrientationSelectHeadSeparation.output_not_foreign
      k (keyClass key) (σk k zp).opposite hforeign).elim

end Tile.Section4.Round3.R5StarOrientationSelectHeadBoundary

#print axioms Tile.Section4.Round3.R5StarOrientationSelectHeadBoundary.output_star_fibre
#print axioms Tile.Section4.Round3.R5StarOrientationSelectHeadBoundary.output_receiver
