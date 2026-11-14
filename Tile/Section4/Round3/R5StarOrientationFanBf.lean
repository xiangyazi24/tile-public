/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarFanOutWholeReceiver
import Tile.Section4.Round3.R5StarOrientationFan
import Tile.Section4.Round3.R5StarOrientationGateSelect
import Tile.Section4.Round3.R5StarOrientationOddsel

/-!
# the source analysis: repair of contextual FAN BF children

Source pin: 4add288384c845ac24e698dcbf7491ff928e2a20.

The actual FAN parent and its non-input contact force physical output zp.
The pinned whole-stock inverse then identifies the full original OUT LU.
Its actual index-zero even or odd occurrence supplies the source and input.
-/

set_option autoImplicit false

noncomputable section

namespace Tile.Section4.Round3.R5StarOrientationFanBf

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open PassDriverSelect hiding zp zm
open OwnedFrame (turnJ)
open R5StarOrientationSelectOccurrence (Occurrence EvenOccurrence)
open R5StarOrientationOddsel (OddOccurrence)
open R5SelExhaustion (tab σk)

/- Keep source-membership arguments opaque during local elaboration and
linter traversal, following the committed TRV block. The raw public
membership hypotheses and the original source constructors are unchanged. -/
attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N
  R5StarConstruction.simulator P5SeamRepair.r5InventorySeam

private theorem fan_rotate_zp (q : QuarterTurn) :
    QuarterTurn.rotateDirection q zp = zp := by
  cases q <;> rfl

private theorem fan_turn_zp (j : Fin 4) : turnJ j zp = zp :=
  fan_rotate_zp (QT.rhoPow j.val)

/-- At a non-input contact, a native FAN BF face is its actual producing zp face. -/
theorem native_noninput_bf_contact
    (side : Fin 4)
    (t : PhysicalTile 3 FanStructuralCore.Label)
    (ht : t ∈ FanString.ownFamily.stock)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (R5StarOrientationFan.fanTile side t) u e)
    (hne : e ≠ turnJ (FanString.outerFrame side)
      (R5StarFanOrientation.input t))
    (hb : R5StarOrientationFan.BFChild u e) :
    ∃ q : FanStructuralCore.Parity,
      t zp = some (.bfLaunch q) ∧ e = zp ∧
      u zm = some (FrozenFrames.label (FanString.outerFrame side)
        (FanString.labelName side (.bfLaunch q))) := by
  obtain ⟨L, hX, hT⟩ :=
    R5StarOrientationProjection.positive_faces _ _ _ hp
  obtain ⟨d, rfl⟩ : ∃ d, turnJ (FanString.outerFrame side) d = e :=
    ⟨(turnJ (FanString.outerFrame side)).symm e,
      Equiv.apply_symm_apply _ _⟩
  rw [R5StarOrientationFan.fanTile_face] at hX
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hX
  obtain ⟨side', q, hq⟩ := hb
  have hlabels := Option.some.inj (hT.symm.trans hq)
  have hgq := (R5StarOrientationFan.framed_inj hlabels).2
  subst g
  have hdi : d ≠ R5StarFanOrientation.input t := by
    intro h
    exact hne (congrArg (turnJ (FanString.outerFrame side)) h)
  have hd : d = zp :=
    (R5StarFanOrientation.input_spec t ht).2 d (.bfLaunch q) hdi hg
  subst d
  refine ⟨q, hg, fan_turn_zp _, ?_⟩
  simpa only [fan_turn_zp, R5StarOrientationCone.zp_opposite] using hT

/-- The original contextual BF case queries the whole-stock receiver on zm. -/
theorem contextual_bf_direction
    (a : R5StarOrientationFan.Src)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (R5StarOrientationFan.tileRaw a) u e)
    (hne : e ≠ R5StarOrientationFan.input a)
    (hb : R5StarOrientationFan.BFChild u e) :
    e = zp ∧ ∃ (side : Fin 4) (q : FanStructuralCore.Parity),
      u zm = some (FrozenFrames.label (FanString.outerFrame side)
        (FanString.labelName side (.bfLaunch q))) := by
  cases a with
  | fan side t ht hmem =>
    change 0 < bondStrength R5Platform.glue.interactionLaw
      (R5StarOrientationFan.fanTile side t) u e at hp
    change e ≠ turnJ (FanString.outerFrame side)
      (R5StarFanOrientation.input t) at hne
    obtain ⟨q, hprod, he, hrecv⟩ :=
      native_noninput_bf_contact side t ht u e hp hne hb
    exact ⟨he, side, q, hrecv⟩

private theorem even_one_lt (side : Fin 4) :
    1 < (tab side).base.data.n := by
  rw [R5CertSelNativeProved.tab_data]
  have h := R5StarSeamReification.evenData_three side
  omega

/-- Only the four original state-count fields are exposed. -/
private theorem odd_one_lt (side : Fin 4) :
    1 < (FamilySelect.oddData side).n := by
  fin_cases side <;> decide

private def evenOutOccurrence (side : Fin 4) : EvenOccurrence side where
  row := (tab side).base.data.rowOf 1 false false
  row_mem := (tab side).base.wf.rowOf_mem 1 (even_one_lt side) false false
  index := 0
  slot := (PassDriverSelect.pos (-1) 1 1,
    (tab side).base.data.luKind, Mode.plain)
  slot_at := by
    change ((tab side).base.data.slots false
      ((tab side).base.data.pick 1 false false).1)[0]? =
        some (PassDriverSelect.pos (-1) 1 1,
          (tab side).base.data.luKind, Mode.plain)
    have h := (tab side).base.wf.head false
      ((tab side).base.data.pick 1 false false).1
    rw [List.head?_eq_getElem?] at h
    exact h

private def oddOutOccurrence (side : Fin 4) : OddOccurrence side where
  row := (FamilySelect.oddData side).rowOf 1 false false
  row_mem := by
    rw [CBPElbow.rows_elbow]
    exact (R5StarCbpStationLinks.odd_wf side).rowOf_mem 1
      (odd_one_lt side) false false
  index := 0
  slot := (PassDriverSelect.pos (-1) 1 1,
    (FamilySelect.oddData side).luKind, Mode.plain)
  slot_at := by
    change ((FamilySelect.oddData side).elbow.slots false
      ((FamilySelect.oddData side).pick 1 false false).1)[0]? =
        some (PassDriverSelect.pos (-1) 1 1,
          (FamilySelect.oddData side).luKind, Mode.plain)
    have h := R5StarKeyedReturnLinks.slots_head side true false
      ((FamilySelect.oddData side).pick 1 false false).1
    dsimp only [R5StarOutgoingSource.cbpData] at h
    change ((FamilySelect.oddData side).elbow.slots false
      ((FamilySelect.oddData side).pick 1 false false).1).head? =
        some (PassDriverSelect.pos (-1) 1 1,
          (FamilySelect.oddData side).luKind, Mode.plain) at h
    rw [List.head?_eq_getElem?] at h
    exact h

private theorem evenOutOccurrence_tile (side : Fin 4) :
    (evenOutOccurrence side).tile =
      R5FanOutGateString.installedOutLU side false := by
  have ht : (evenOutOccurrence side).sourceTile =
      (FamilySelect.evenData side).luTile 1 := by
    change (tab side).base.data.tile (tab side).base.data.luKind
      ((tab side).base.data.rowOf 1 false false) = _
    rw [(tab side).base.wf.tile_lu]
    change (tab side).base.data.luTile 1 = _
    rw [R5CertSelNativeProved.tab_data]
  change R5NativeSelectClassifier.renderSelect side false
    (evenOutOccurrence side).sourceTile = _
  rw [ht]
  exact R5SelExhaustion.render_eq side ((FamilySelect.evenData side).luTile 1)

private theorem oddOutOccurrence_tile (side : Fin 4) :
    (oddOutOccurrence side).tile =
      R5FanOutGateString.installedOutLU side true := by
  change R5NativeSelectClassifier.renderSelect side true
    ((FamilySelect.oddData side).elbow.tile
      (FamilySelect.oddData side).luKind
      ((FamilySelect.oddData side).rowOf 1 false false)) = _
  rw [CBPElbow.tile_elbow, (R5StarCbpStationLinks.odd_wf side).tile_lu]
  change R5NativeSelectClassifier.renderSelect side true
    ((FamilySelect.oddData side).luTile 1) = _
  exact R5FanOutOddInverse.render_out_lu side

private theorem evenOutOccurrence_pred (side : Fin 4) :
    (evenOutOccurrence side).pred = PassDriverSelect.zm := by
  change σk side (evenOutOccurrence side).sourcePred = _
  rw [(evenOutOccurrence side).sourcePred_zero rfl]
  exact R5StarOrientationSelectHeader.frame_zm side

private theorem oddOutOccurrence_pred (side : Fin 4) :
    (oddOutOccurrence side).pred = PassDriverSelect.zm := by
  change σk side (oddOutOccurrence side).sourcePred = _
  rw [(oddOutOccurrence side).sourcePred_zero rfl]
  exact R5StarOrientationSelectHeader.frame_zm side

theorem even_out_lu_source (side : Fin 4) :
    ∃ a : R5StarOrientationGateSelect.Src,
      R5StarOrientationGateSelect.tileRaw a =
        R5FanOutGateString.installedOutLU side false ∧
      R5StarOrientationGateSelect.input a = PassDriverSelect.zm :=
  ⟨.station side (evenOutOccurrence side),
    evenOutOccurrence_tile side, evenOutOccurrence_pred side⟩

theorem odd_out_lu_source (side : Fin 4) :
    ∃ a : R5StarOrientationOddsel.Src,
      R5StarOrientationOddsel.tileRaw a =
        R5FanOutGateString.installedOutLU side true ∧
      R5StarOrientationOddsel.input a = PassDriverSelect.zm :=
  ⟨.station side (oddOutOccurrence side),
    oddOutOccurrence_tile side, oddOutOccurrence_pred side⟩

/-- Contextual FAN BF discharge with the original actual parent and bond.
Exactly the even and odd SELECT blocks occur. -/
theorem bfChild_source_ctx
    (s : R5StarOrientationFan.Src)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw
      (R5StarOrientationFan.tileRaw s) u e)
    (hne : e ≠ R5StarOrientationFan.input s)
    (h : R5StarOrientationFan.BFChild u e) :
    (∃ s' : R5StarOrientationGateSelect.Src,
      R5StarOrientationGateSelect.tileRaw s' = u ∧
        e.opposite = R5StarOrientationGateSelect.input s') ∨
    (∃ s' : R5StarOrientationOddsel.Src,
      R5StarOrientationOddsel.tileRaw s' = u ∧
        e.opposite = R5StarOrientationOddsel.input s') := by
  obtain ⟨he, side, q, hf⟩ :=
    contextual_bf_direction s u e hu hpos hne h
  have ht := R5StarFanOutWhole.star_launcher_receiver side q u hu hf
  have hd : e.opposite = PassDriverSelect.zm := by
    calc
      e.opposite = Tile.Checker.TreeStock.zm := by
        rw [he, R5StarOrientationCone.zp_opposite]
      _ = PassDriverSelect.zm := rfl
  cases q with
  | false =>
      obtain ⟨child, htile, hin⟩ := even_out_lu_source side
      exact Or.inl ⟨child, htile.trans ht.symm, hd.trans hin.symm⟩
  | true =>
      obtain ⟨child, htile, hin⟩ := odd_out_lu_source side
      exact Or.inr ⟨child, htile.trans ht.symm, hd.trans hin.symm⟩

end Tile.Section4.Round3.R5StarOrientationFanBf
#print axioms Tile.Section4.Round3.R5StarOrientationFanBf.native_noninput_bf_contact
#print axioms Tile.Section4.Round3.R5StarOrientationFanBf.contextual_bf_direction
#print axioms Tile.Section4.Round3.R5StarOrientationFanBf.even_out_lu_source
#print axioms Tile.Section4.Round3.R5StarOrientationFanBf.odd_out_lu_source
#print axioms Tile.Section4.Round3.R5StarOrientationFanBf.bfChild_source_ctx
