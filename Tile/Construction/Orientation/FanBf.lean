/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Out.WholeReceiver
import Tile.Construction.Orientation.Fan
import Tile.Construction.Orientation.GateSelect
import Tile.Construction.Orientation.Oddsel

/-!
# the source analysis: repair of contextual FAN BF children

Source pin: 4add288384c845ac24e698dcbf7491ff928e2a20.

The actual FAN parent and its non-input contact force physical output zp.
The pinned whole-stock inverse then identifies the full original OUT LU.
Its actual index-zero even or odd occurrence supplies the source and input.
-/

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Orientation.FanBf

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Select.Select hiding zp zm
open Tile.Construction.Family.OwnedFrame (turnJ)
open Tile.Construction.Orientation.SelectOccurrence (Occurrence EvenOccurrence)
open Tile.Construction.Orientation.Oddsel (OddOccurrence)
open Tile.Construction.Labels.SelExhaustion (tab σk)

/- Keep source-membership arguments opaque during local elaboration and
linter traversal, following the committed TRV block. The raw public
membership hypotheses and the original source constructors are unchanged. -/
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

private theorem fan_rotate_zp (q : QuarterTurn) :
    QuarterTurn.rotateDirection q zp = zp := by
  cases q <;> rfl

private theorem fan_turn_zp (j : Fin 4) : turnJ j zp = zp :=
  fan_rotate_zp (Tile.Construction.Native.QT.rhoPow j.val)

/-- At a non-input contact, a native FAN BF face is its actual producing zp face. -/
theorem native_noninput_bf_contact
    (side : Fin 4)
    (t : PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (ht : t ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Orientation.Fan.fanTile side t) u e)
    (hne : e ≠ turnJ (Tile.Construction.Passes.Fan.String.outerFrame side)
      (Tile.Construction.Passes.Fan.Orientation.input t))
    (hb : Tile.Construction.Orientation.Fan.BFChild u e) :
    ∃ q : Tile.Construction.Passes.Fan.Core.Parity,
      t zp = some (.bfLaunch q) ∧ e = zp ∧
      u zm = some (Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Fan.String.outerFrame side)
        (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch q))) := by
  obtain ⟨L, hX, hT⟩ :=
    Tile.Construction.Orientation.Projection.positive_faces _ _ _ hp
  obtain ⟨d, rfl⟩ : ∃ d, turnJ (Tile.Construction.Passes.Fan.String.outerFrame side) d = e :=
    ⟨(turnJ (Tile.Construction.Passes.Fan.String.outerFrame side)).symm e,
      Equiv.apply_symm_apply _ _⟩
  rw [Tile.Construction.Orientation.Fan.fanTile_face] at hX
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hX
  obtain ⟨side', q, hq⟩ := hb
  have hlabels := Option.some.inj (hT.symm.trans hq)
  have hgq := (Tile.Construction.Orientation.Fan.framed_inj hlabels).2
  subst g
  have hdi : d ≠ Tile.Construction.Passes.Fan.Orientation.input t := by
    intro h
    exact hne (congrArg (turnJ (Tile.Construction.Passes.Fan.String.outerFrame side)) h)
  have hd : d = zp :=
    (Tile.Construction.Passes.Fan.Orientation.input_spec t ht).2 d (.bfLaunch q) hdi hg
  subst d
  refine ⟨q, hg, fan_turn_zp _, ?_⟩
  simpa only [fan_turn_zp, Tile.Construction.Orientation.Cone.zp_opposite] using hT

/-- The original contextual BF case queries the whole-stock receiver on zm. -/
theorem contextual_bf_direction
    (a : Tile.Construction.Orientation.Fan.Src)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Orientation.Fan.tileRaw a) u e)
    (hne : e ≠ Tile.Construction.Orientation.Fan.input a)
    (hb : Tile.Construction.Orientation.Fan.BFChild u e) :
    e = zp ∧ ∃ (side : Fin 4) (q : Tile.Construction.Passes.Fan.Core.Parity),
      u zm = some (Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Fan.String.outerFrame side)
        (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch q))) := by
  cases a with
  | fan side t ht hmem =>
    change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Orientation.Fan.fanTile side t) u e at hp
    change e ≠ turnJ (Tile.Construction.Passes.Fan.String.outerFrame side)
      (Tile.Construction.Passes.Fan.Orientation.input t) at hne
    obtain ⟨q, hprod, he, hrecv⟩ :=
      native_noninput_bf_contact side t ht u e hp hne hb
    exact ⟨he, side, q, hrecv⟩

private theorem even_one_lt (side : Fin 4) :
    1 < (tab side).base.data.n := by
  rw [Tile.Construction.Orientation.CertSelNativeProved.tab_data]
  have h := Tile.Construction.Select.SeamReification.evenData_three side
  omega

/-- Only the four original state-count fields are exposed. -/
private theorem odd_one_lt (side : Fin 4) :
    1 < (Tile.Construction.Family.Select.oddData side).n := by
  fin_cases side <;> exact (show 1 < 2904 by decide)

private def evenOutOccurrence (side : Fin 4) : EvenOccurrence side where
  row := (tab side).base.data.rowOf 1 false false
  row_mem := (tab side).base.wf.rowOf_mem 1 (even_one_lt side) false false
  index := 0
  slot := (Tile.Construction.Select.Select.pos (-1) 1 1,
    (tab side).base.data.luKind, Mode.plain)
  slot_at := by
    change ((tab side).base.data.slots false
      ((tab side).base.data.pick 1 false false).1)[0]? =
        some (Tile.Construction.Select.Select.pos (-1) 1 1,
          (tab side).base.data.luKind, Mode.plain)
    have h := (tab side).base.wf.head false
      ((tab side).base.data.pick 1 false false).1
    rw [List.head?_eq_getElem?] at h
    exact h

private def oddOutOccurrence (side : Fin 4) : OddOccurrence side where
  row := (Tile.Construction.Family.Select.oddData side).rowOf 1 false false
  row_mem := by
    rw [Tile.Construction.Passes.Cbp.Elbow.rows_elbow]
    exact (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).rowOf_mem 1
      (odd_one_lt side) false false
  index := 0
  slot := (Tile.Construction.Select.Select.pos (-1) 1 1,
    (Tile.Construction.Family.Select.oddData side).luKind, Mode.plain)
  slot_at := by
    change ((Tile.Construction.Family.Select.oddData side).elbow.slots false
      ((Tile.Construction.Family.Select.oddData side).pick 1 false false).1)[0]? =
        some (Tile.Construction.Select.Select.pos (-1) 1 1,
          (Tile.Construction.Family.Select.oddData side).luKind, Mode.plain)
    have h := Tile.Construction.Return.KeyedReturnLinks.slots_head side true false
      ((Tile.Construction.Family.Select.oddData side).pick 1 false false).1
    dsimp only [Tile.Construction.Passes.Out.OutgoingSource.cbpData] at h
    change ((Tile.Construction.Family.Select.oddData side).elbow.slots false
      ((Tile.Construction.Family.Select.oddData side).pick 1 false false).1).head? =
        some (Tile.Construction.Select.Select.pos (-1) 1 1,
          (Tile.Construction.Family.Select.oddData side).luKind, Mode.plain) at h
    rw [List.head?_eq_getElem?] at h
    exact h

private theorem evenOutOccurrence_tile (side : Fin 4) :
    (evenOutOccurrence side).tile =
      Tile.Construction.Passes.Fan.OutGateString.installedOutLU side false := by
  have ht : (evenOutOccurrence side).sourceTile =
      (Tile.Construction.Family.Select.evenData side).luTile 1 := by
    change (tab side).base.data.tile (tab side).base.data.luKind
      ((tab side).base.data.rowOf 1 false false) = _
    rw [(tab side).base.wf.tile_lu]
    change (tab side).base.data.luTile 1 = _
    rw [Tile.Construction.Orientation.CertSelNativeProved.tab_data]
  change Tile.Construction.Native.SelectClassifier.renderSelect side false
    (evenOutOccurrence side).sourceTile = _
  rw [ht]
  exact Tile.Construction.Labels.SelExhaustion.render_eq side
      ((Tile.Construction.Family.Select.evenData side).luTile 1)

private theorem oddOutOccurrence_tile (side : Fin 4) :
    (oddOutOccurrence side).tile =
      Tile.Construction.Passes.Fan.OutGateString.installedOutLU side true := by
  change Tile.Construction.Native.SelectClassifier.renderSelect side true
    ((Tile.Construction.Family.Select.oddData side).elbow.tile
      (Tile.Construction.Family.Select.oddData side).luKind
      ((Tile.Construction.Family.Select.oddData side).rowOf 1 false false)) = _
  rw [Tile.Construction.Passes.Cbp.Elbow.tile_elbow,
      (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).tile_lu]
  change Tile.Construction.Native.SelectClassifier.renderSelect side true
    ((Tile.Construction.Family.Select.oddData side).luTile 1) = _
  exact Tile.Construction.Passes.Out.FanOutOddInverse.render_out_lu side

private theorem evenOutOccurrence_pred (side : Fin 4) :
    (evenOutOccurrence side).pred = Tile.Construction.Select.Select.zm := by
  change σk side (evenOutOccurrence side).sourcePred = _
  rw [(evenOutOccurrence side).sourcePred_zero rfl]
  exact Tile.Construction.Orientation.SelectHeader.frame_zm side

private theorem oddOutOccurrence_pred (side : Fin 4) :
    (oddOutOccurrence side).pred = Tile.Construction.Select.Select.zm := by
  change σk side (oddOutOccurrence side).sourcePred = _
  rw [(oddOutOccurrence side).sourcePred_zero rfl]
  exact Tile.Construction.Orientation.SelectHeader.frame_zm side

theorem even_out_lu_source (side : Fin 4) :
    ∃ a : Tile.Construction.Orientation.GateSelect.Src,
      Tile.Construction.Orientation.GateSelect.tileRaw a =
        Tile.Construction.Passes.Fan.OutGateString.installedOutLU side false ∧
      Tile.Construction.Orientation.GateSelect.input a = Tile.Construction.Select.Select.zm :=
  ⟨.station side (evenOutOccurrence side),
    evenOutOccurrence_tile side, evenOutOccurrence_pred side⟩

theorem odd_out_lu_source (side : Fin 4) :
    ∃ a : Tile.Construction.Orientation.Oddsel.Src,
      Tile.Construction.Orientation.Oddsel.tileRaw a =
        Tile.Construction.Passes.Fan.OutGateString.installedOutLU side true ∧
      Tile.Construction.Orientation.Oddsel.input a = Tile.Construction.Select.Select.zm :=
  ⟨.station side (oddOutOccurrence side),
    oddOutOccurrence_tile side, oddOutOccurrence_pred side⟩

/-- Contextual FAN BF discharge with the original actual parent and bond.
Exactly the even and odd SELECT blocks occur. -/
theorem bfChild_source_ctx
    (s : Tile.Construction.Orientation.Fan.Src)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Orientation.Fan.tileRaw s) u e)
    (hne : e ≠ Tile.Construction.Orientation.Fan.input s)
    (h : Tile.Construction.Orientation.Fan.BFChild u e) :
    (∃ s' : Tile.Construction.Orientation.GateSelect.Src,
      Tile.Construction.Orientation.GateSelect.tileRaw s' = u ∧
        e.opposite = Tile.Construction.Orientation.GateSelect.input s') ∨
    (∃ s' : Tile.Construction.Orientation.Oddsel.Src,
      Tile.Construction.Orientation.Oddsel.tileRaw s' = u ∧
        e.opposite = Tile.Construction.Orientation.Oddsel.input s') := by
  obtain ⟨he, side, q, hf⟩ :=
    contextual_bf_direction s u e hu hpos hne h
  have ht := Tile.Construction.Passes.Out.FanOutWhole.star_launcher_receiver side q u hu hf
  have hd : e.opposite = Tile.Construction.Select.Select.zm := by
    calc
      e.opposite = Tile.Checker.TreeStock.zm := by
        rw [he, Tile.Construction.Orientation.Cone.zp_opposite]
      _ = Tile.Construction.Select.Select.zm := rfl
  cases q with
  | false =>
      obtain ⟨child, htile, hin⟩ := even_out_lu_source side
      exact Or.inl ⟨child, htile.trans ht.symm, hd.trans hin.symm⟩
  | true =>
      obtain ⟨child, htile, hin⟩ := odd_out_lu_source side
      exact Or.inr ⟨child, htile.trans ht.symm, hd.trans hin.symm⟩

end Tile.Construction.Orientation.FanBf
#print axioms Tile.Construction.Orientation.FanBf.native_noninput_bf_contact
#print axioms Tile.Construction.Orientation.FanBf.contextual_bf_direction
#print axioms Tile.Construction.Orientation.FanBf.even_out_lu_source
#print axioms Tile.Construction.Orientation.FanBf.odd_out_lu_source
#print axioms Tile.Construction.Orientation.FanBf.bfChild_source_ctx
