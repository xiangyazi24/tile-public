/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationSelectContact
import Tile.Section4.Round3.R5StarOrientationSelectSeed

/-!
# Actual even SELECT handoff-head carrier and initialized aliases

The four semantic return keys name the literal head constructors in the
installed extras list. The only other extra is the blank guard. This
module proves coverage of those source constructors, actual U* membership,
nonblank native input and all initialized-alias occupancy. It does not
assert the heads' outgoing keyed-return contact law.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationSelectExtras

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open PassDriverSelect R5SelExhaustion R5NativeSelectClassifier
open R5StarOrientationProjection R5StarOrientationSelectHeader
open DelayDepositRepairStock

attribute [local irreducible] Inventory.stock Family.stock Data.stock Data.rows
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E
  R5StarConstruction.simulator

abbrev Key := FamilySelectKeyedRouteStructural.Key

/-- The installed semantic key numbering, not a state-table index. -/
def keyCode : Key → Nat
  | .align => 0 | .pace => 2 | .fup => 1 | .bterm => 3

def sourceHead (key : Key) : PTile :=
  PassDriverSelect.mk none none (some (37, [keyCode key])) none none
    (some (keyCode key, []))

def sourceBlank : PTile := PassDriverSelect.mk none none none none none none

/-- Projection of the literal extras constructor of each installed frame.
No row, shape, physical stock or generated catalogue is evaluated. -/
theorem extras_eq (k : Fin 4) :
    (tab k).base.data.extras =
      [sourceBlank, sourceHead .align, sourceHead .pace,
        sourceHead .fup, sourceHead .bterm] := by
  fin_cases k <;> rfl

theorem sourceBlank_face (e : Direction 3) : sourceBlank e = none := by
  simp [sourceBlank, PassDriverSelect.mk]

theorem source_input (key : Key) : sourceHead key ym = some (37, [keyCode key]) := rfl

theorem source_output (key : Key) : sourceHead key zp = some (keyCode key, []) := rfl

theorem source_support (key : Key) (e : Direction 3)
    (hne : sourceHead key e ≠ none) : e = ym ∨ e = zp := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [sourceHead, PassDriverSelect.mk, xm, xp, ym, yp, zm, zp]

/-- Every nonblank actual extra is one of the four semantic heads. -/
theorem source_coverage (k : Fin 4) (v : PTile)
    (hv : v ∈ (tab k).base.data.extras) (e : Direction 3) (hne : v e ≠ none) :
    ∃ key : Key, v = sourceHead key := by
  rw [extras_eq] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne (sourceBlank_face e))
  · exact ⟨.align, rfl⟩
  · exact ⟨.pace, rfl⟩
  · exact ⟨.fup, rfl⟩
  · exact ⟨.bterm, rfl⟩

theorem source_mem_extras (k : Fin 4) (key : Key) :
    sourceHead key ∈ (tab k).base.data.extras := by
  rw [extras_eq]
  cases key <;> simp

theorem source_mem (k : Fin 4) (key : Key) :
    sourceHead key ∈ (tab k).base.data.stock :=
  ((tab k).base.data.mem_stock _).mpr (Or.inr (source_mem_extras k key))

def tile (k : Fin 4) (key : Key) : PhysicalTile 3 String :=
  renderSelect k false (sourceHead key)

def pred (k : Fin 4) : Direction 3 := σk k ym

def output (k : Fin 4) : Direction 3 := σk k zp

def inputLabel (k : Fin 4) (key : Key) : String :=
  R5SelectFibres.rlab k (37, [keyCode key])

def outputLabel (k : Fin 4) (key : Key) : String :=
  R5SelectFibres.rlab k (keyCode key, [])

theorem input_face (k : Fin 4) (key : Key) :
    tile k key (pred k) = some (inputLabel k key) := by
  rw [tile, pred, render_face, source_input] <;> rfl

theorem output_face (k : Fin 4) (key : Key) :
    tile k key (output k) = some (outputLabel k key) := by
  rw [tile, output, render_face, source_output] <;> rfl

theorem support (k : Fin 4) (key : Key) (e : Direction 3)
    (hne : tile k key e ≠ none) : e = pred k ∨ e = output k := by
  let perm : Direction 3 ≃ Direction 3 :=
    FrameAction.dirPerm (QT.rhoPow (CBPElbow.cbpFrameIndex k).val)
  let d := perm.symm e
  have he : σk k d = e := by
    change perm (perm.symm e) = e
    exact Equiv.apply_symm_apply _ _
  have hs : sourceHead key d ≠ none := by
    intro hblank
    apply hne
    rw [← he, tile, render_face, hblank] <;> rfl
  rcases source_support key d hs with hi | ho
  · exact Or.inl (he.symm.trans (congrArg (σk k) hi))
  · exact Or.inr (he.symm.trans (congrArg (σk k) ho))

theorem owning (k : Fin 4) (key : Key) :
    tile k key ∈ (FamilySelect.physicalFamily k).stock :=
  render_mem k (tab k).base.data (oddD k) (cbp_tab k)
    (sourceHead key) (source_mem k key)

theorem member_U0 (k : Fin 4) (key : Key) :
    tile k key ∈ R5Inventory.r5Inventory.stock :=
  Inventory.mem_stock.mpr ⟨.cbp k, owning k key⟩

theorem not_delete6 (k : Fin 4) (key : Key) :
    ¬ P5ForkReplacementDesign.Delete6 (tile k key) := by
  intro hd
  obtain ⟨j, p, _, he⟩ := (P5SeamRepair.delete6_iff _).mp hd
  have hc : PortCover (tile k key) := ⟨pred k, output k, support k key⟩
  rw [he] at hc
  exact not_cover_of_three _ (oldFork_three j p) hc

theorem member_U5 (k : Fin 4) (key : Key) :
    tile k key ∈ P5SeamRepair.r5InventorySeam.stock :=
  (P5SeamRepair.mem_r5InventorySeam_stock_iff _).mpr
    (Or.inl ⟨member_U0 k key, not_delete6 k key⟩)

theorem member_star (k : Fin 4) (key : Key) : tile k key ∈ starInventory.stock :=
  old_mem_star _ (member_U5 k key) (cbp_not_E k _ (owning k key))

theorem nonblank (k : Fin 4) (key : Key) :
    R5StarOutgoingSource.PaperStatic.nonblank (tile k key) = true :=
  nonblank_of_face _ _ _ (input_face k key)

noncomputable def physicalRole (k : Fin 4) (key : Key) :
    R5StarOutgoingSource.PaperStatic.Tile :=
  ⟨tile k key, (mem_nonblankStock_iff _).mpr ⟨member_star k key, nonblank k key⟩⟩

theorem pred_ne_zp (k : Fin 4) : pred k ≠ zp := by
  fin_cases k <;> intro h <;> cases h

/-- Every seed alias, including the initial root, has an occupied native input. -/
theorem seed_occupied (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (position : Position 3)
    (k : Fin 4) (key : Key)
    (hvalue : (R5StarConstruction.simulator code hcode hseed 0 []).seed position =
      some (tile k key)) :
    ∃ neighbour, (R5StarConstruction.simulator code hcode hseed 0 []).seed
      (nbr position (pred k)) = some neighbour :=
  R5StarOrientationSeed.occupied_of_input_ne_zp code hcode hseed position _ _ _
    hvalue (input_face k key) (pred_ne_zp k)


/-- The checked station contact law now names actual head roles, rather than
leaving its nonblank-extra branch as an unclassified source tile. -/
theorem station_contact {k : Fin 4}
    (o : R5StarOrientationSelectOccurrence.EvenOccurrence k)
    (other : PhysicalTile 3 String) (e : Direction 3)
    (hstock : other ∈ starInventory.stock)
    (hpositive : 0 < bondStrength R5Platform.glue.interactionLaw o.tile other e) :
    (e = o.pred ∧ ∃ label : String,
      o.tile o.pred = some label ∧ other o.pred.opposite = some label) ∨
    (∃ z : R5StarOrientationSelectOccurrence.EvenOccurrence k,
      other = z.tile ∧ e.opposite = z.pred) ∨
    (∃ key : Key, other = tile k key ∧ e.opposite = pred k) := by
  rcases R5StarOrientationSelectContact.positive_contact o other e hstock hpositive with
    hinput | hstation | ⟨v, hv, hphysical, hpred, hin⟩
  · exact Or.inl hinput
  · exact Or.inr (Or.inl hstation)
  · obtain ⟨key, rfl⟩ := source_coverage k v hv ym hin
    exact Or.inr (Or.inr ⟨key, hphysical, hpred⟩)

end Tile.Section4.Round3.R5StarOrientationSelectExtras

#print axioms Tile.Section4.Round3.R5StarOrientationSelectExtras.source_coverage
#print axioms Tile.Section4.Round3.R5StarOrientationSelectExtras.member_star
#print axioms Tile.Section4.Round3.R5StarOrientationSelectExtras.seed_occupied
#print axioms Tile.Section4.Round3.R5StarOrientationSelectExtras.station_contact
