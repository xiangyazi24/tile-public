/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Cbp.FupLaunch
import Tile.Construction.Orientation.SelectKeyedLaunch
import Tile.Construction.Odd.AlignHeaderAndEntry
import Tile.Construction.Align.PaceDeterminism
import Tile.Construction.Passes.Cbp.TakeExclusion
import Tile.Construction.Select.ReturnRegistration
import Tile.Construction.Dispatch.GuideOccupied
import Tile.Construction.Orientation.SelectInput

/-!
# SourceRegistration: births whose raw parent is a dispatch CBP extra or keyed-return cell

Case `AuthSourceEdge.dispatch` with parent source `cbpExtra root phase exit key` or a non-final
`cbpReturn root phase exit key`: the child is the next return move of the same exit, as a
`Dispatch.SourceSuccessor` (`SourceGraph.serial` along the return, `SourceGraph.join cbpBody`
from the extra). The final odd return head of a nonfinal phase is also covered
below: its actual next even phase entry retains the full tile, output word and binding.
The final-phase return also produces the first FUP node below. Both parity
transitions of nonfinal phases are covered; the total CBP extra/return
producer derives its case split from the original index and phase bounds.

The contact analysis is that of the SELECT return (`Tile.Construction.Select.ReturnRegistration`),
placed by `root.phaseFrame phase`:

* return body cell: `Tile.Construction.Return.KeyedReturnContact.body_contact`; the stop is a strip
  need of the phase, earlier body cells are in `prior`; the head cell is the registered extra of the
  same exit and the station guides are cells of registered last-slot stations
  (`Tile.Construction.Dispatch.GuideOccupied.return_anc`), all of smaller rank, so not the vacant
  birth cell;
* extra: its `-y` face looks at its producer (`predCell`), its `+z` face carries `tailEdge 0`,
  received in U* only by `tailRest 0` (`Tile.Construction.Return.KeyedFibre.star_fibre`).
-/

set_option autoImplicit false

namespace Tile.Construction.Dispatch.ReturnRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Select.SeamLifts Tile.Construction.Tower.EntryAncestry
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef
    CbpColumn)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit keyId Occurrence SourcePiece)
open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)
open Tile.Construction.Passes.Out.BtermLiftJ (bodyM blockers blockersL P sh headCell)
open Tile.Construction.Family.OwnedFrame (turnJ)
open Tile.Construction.Return.KeyedReturnContact (placeMove place_nbr)
open Tile.Construction.Select.ReturnRegistration (cell_head cell_stop cell_guide cell_tail0
  head_blank not_earlier_cell)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-! ## 1. Moves -/

theorem returnMoves_length {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool}
    {start : Nat} (exit : CbpExit word side odd start) :
    exit.returnMoves.length = (bodyM (word.bits.length - 1)).length := by
  simp [CbpExit.returnMoves]

theorem returnMoves_get {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool}
    {start : Nat} (exit : CbpExit word side odd start) (i : Nat)
    (h : i < exit.returnMoves.length) :
    exit.returnMoves[i]'h =
      (((bodyM (word.bits.length - 1))[i]'(returnMoves_length exit ▸ h)).1,
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (spell side odd exit.key)
            ((bodyM (word.bits.length - 1))[i]'(returnMoves_length exit ▸ h)).2)) := by
  simp [CbpExit.returnMoves]

theorem phaseFrame_turn (root : Root) (k : Nat) :
    (root.phaseFrame k).turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex root.side :=
        root.frame_eq

/-- Local geometry of a source step, placed: the child's input face looks back at the parent
and both facing faces carry one label. -/
theorem succ_geometry {α β : Type} (F : NativeFrame) (j : Fin 4) (hj : F.turn = j)
    (x y : Position 3) (out : Direction 3)
    (hxy : nbr x out = y) (ta : PhysicalTile 3 α) (tb : PhysicalTile 3 β) (ga : α → String)
    (gb : β → String) (s : String) (ha : (ta out).map ga = some s)
    (hb : (tb out.opposite).map gb = some s) :
    nbr (F.place y) (F.direction (Tile.Construction.Select.Select.routeDirection y x)) = F.place x ∧
      ∃ g : String,
        Tile.Construction.Frames.Frozen.tile j (GlueLift.liftTile gb tb)
            (F.direction (Tile.Construction.Select.Select.routeDirection y x)) = some g ∧
        Tile.Construction.Frames.Frozen.tile j (GlueLift.liftTile ga ta)
            (F.direction (Tile.Construction.Select.Select.routeDirection y x)).opposite =
                some g := by
  subst hj
  have hyx : nbr y out.opposite = x := by
    rw [← hxy]
    exact nbr_nbr_opposite _ _
  have hrd : Tile.Construction.Select.Select.routeDirection y x = out.opposite :=
    Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr y x out.opposite hyx
  rw [hrd]
  refine ⟨?_, Tile.Construction.Frames.Frozen.label F.turn s, ?_, ?_⟩
  · rw [← hyx]
    exact place_nbr F y out.opposite
  · change Tile.Construction.Frames.Frozen.tile F.turn _ (turnJ F.turn out.opposite) = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face, GlueLift.liftTile_apply, hb]
    rfl
  · change Tile.Construction.Frames.Frozen.tile F.turn _ (turnJ F.turn out.opposite).opposite = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face_opp, Direction.opposite_opposite,
        GlueLift.liftTile_apply, ha]
    rfl


theorem cell_pred (O : Position 3) :
    nbr (Position.translate O (Tile.Construction.Select.Select.pos 31 2 0))
        Tile.Construction.Family.SelectKeyedRoute.ym =
      Position.translate O (Tile.Construction.Select.Select.pos 31 1 0) := by
  funext axis
  fin_cases axis <;>
    simp [nbr, Position.translate, Tile.Construction.Select.Select.pos, Direction.step,
        AxisSign.coefficient,
      Matrix.vecHead, Matrix.vecTail] <;>
    omega

/-! ## The original nonfinal phase boundary -/

/-- The original option path retains the exact deterministic written prefix. -/
theorem phase_prefix (root : Root) (ph : Fin (root.content.n + 1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col) :
    tr.writtenPrefix = (Tile.Construction.Transport.TrunkTraces.phaseTrace root ph
        col).writtenPrefix := by
  have hM := Tile.Construction.Transport.TrunkTraces.sideTable_machine root.side
      (root.phaseParity ph.val)
  obtain ⟨mask, hdet, hm⟩ := Tile.Construction.Align.PaceDeterminism.phaseStart_det root ph.val
  have hp := hM.outputPath tr.path
  have hscan := (Tile.Construction.Passes.Out.PrefixEffect.path_scan hdet hp hm).1
  exact (congrArg Prod.snd hscan).symm

/-- A genuine exit writes the next original phase word, including every prefix bit. -/
theorem phase_output (root : Root) (ph next : Fin (root.content.n + 1))
    (step : next.val = ph.val + 1)
    (ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) : ex.output = (root.phaseWord next.val).bits := by
  have hout : ex.output = (Tile.Construction.Transport.TrunkTraces.phaseExit root ph).output := by
    change ex.trace.writtenPrefix ++ [ex.trace.row.bp] =
      (Tile.Construction.Transport.TrunkTraces.phaseExit root ph).trace.writtenPrefix ++
        [(Tile.Construction.Transport.TrunkTraces.phaseExit root ph).trace.row.bp]
    rw [phase_prefix root ph ex.column ex.trace,
      Tile.Construction.Align.PaceDeterminism.exit_row root ph ex,
      Tile.Construction.Align.PaceDeterminism.exit_column root ph ex,
      Tile.Construction.Transport.TrunkTraces.phaseExit_trace]
  exact hout.trans (Tile.Construction.Transport.TrunkTraces.phaseExit_output_next root ph next step)

/-- The unchanged source body ends with its original two full head cells. -/
theorem phase_body_suffix (m : Nat) :
    ∃ front : List (PhysicalMove 3 Port), bodyM m = front ++
      [(Tile.Checker.TreeStock.pos (-1) 18 (-1), sourceFaces (.head 49)),
       (Tile.Checker.TreeStock.pos (-1) 18 0, sourceFaces (.head 50))] := by
  have hh : Tile.Construction.Passes.Out.BtermLiftJ.headPiece =
      Tile.Construction.Passes.Out.BtermLiftJ.headPiece.take 49 ++
      [(((0, 18, -1) : Tile.Construction.Passes.Out.BtermLiftJ.Pt),
          Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.head 49)),
       (((0, 18, 0) : Tile.Construction.Passes.Out.BtermLiftJ.Pt),
           Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.head 50))] := rfl
  refine ⟨Tile.Construction.Passes.Out.BtermLiftJ.tailPiece.map
      (Tile.Construction.Passes.Out.BtermLiftJ.toMove (sh (m+1))) ++
    ((Tile.Construction.Passes.Out.BtermLiftJ.segPiece .first).map
        (Tile.Construction.Passes.Out.BtermLiftJ.toMove (sh (m+1))) ++
      (Tile.Construction.Passes.Out.BtermLiftJ.segsM m ++
          (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.take 49).map
        (Tile.Construction.Passes.Out.BtermLiftJ.toMove (sh 0)))), ?_⟩
  unfold bodyM
  rw [hh, List.map_append]
  simp only [List.map_cons, List.map_nil, List.append_assoc]
  rfl

/-- The two original launch controls have distinct installed spellings. -/
theorem launch_control (side : Fin 4) (s t : Nat)
    (hs : s = 0 ∨ s = 2) (ht : t = 0 ∨ t = 2)
    (he : Tile.Construction.Family.SelectSpelling.spell side (false, (5, [s])) =
      Tile.Construction.Family.SelectSpelling.spell side (false, (5, [t]))) : s = t := by
  have hn : Tile.Construction.Family.SelectSpelling.spell side (false, (5, [0])) ≠
      Tile.Construction.Family.SelectSpelling.spell side (false, (5, [2])) := by
    intro heq
    have ha := Tile.Construction.Return.KeyedReturnLinks.launch_align side true
    have hp := Tile.Construction.Return.KeyedReturnLinks.launch_pace side true
    obtain ⟨hclass, halign, hpace⟩ := Tile.Construction.Return.KeyedReturnLinks.launch_data side
        false
    change Tile.Construction.Family.SelectSpelling.spell side
        (false, ((cbpData side false).launchClass,
      [(Tile.Construction.Align.Chain.sideTable side false).alignStart])) = _ at ha
    change Tile.Construction.Family.SelectSpelling.spell side
        (false, ((cbpData side false).launchClass,
      [(Tile.Construction.Align.Chain.sideTable side false).paceStart])) = _ at hp
    rw [hclass, halign] at ha
    rw [hclass, hpace] at hp
    have hh := ha.symm.trans (heq.trans hp)
    change spell side true .align .launch = spell side true .pace .launch at hh
    rw [Tile.Construction.Select.StoreSpelling.keyed_align,
        Tile.Construction.Select.StoreSpelling.keyed_pace] at hh
    simp only [String.append_right_inj, String.append_left_inj] at hh
    exact (by decide : "H.al" ≠ "H.pa") hh
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · rfl
  · exact False.elim (hn he)
  · exact False.elim (hn he.symm)
  · rfl

/-- The whole-U* launch receiver is the original even LU at one of the
actual ALIGN/PACE controls, with the exact launch label retained. -/
theorem odd_launch_header (side : Fin 4)
    (key : Tile.Construction.Orientation.SelectKeyedLaunch.LaunchKey)
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hface : x (Tile.Construction.Orientation.SelectKeyedLaunch.output side).opposite =
      some (Tile.Construction.Orientation.SelectKeyedLaunch.query side key)) :
    ∃ s : Nat, (s = 0 ∨ s = 2) ∧
      x = Tile.Construction.Select.SeamReification.cbpHeader side false s ∧
      Tile.Construction.Family.SelectSpelling.spell side (false, (5, [s])) =
        Tile.Construction.Family.SelectKeyedRoute.launchSpell side true
          (Tile.Construction.Orientation.SelectKeyedLaunch.sourceKey key) := by
  obtain ⟨o, htile, hpred⟩ :=
    Tile.Construction.Orientation.SelectKeyedLaunch.output_receiver side key x hx hface
  rw [htile] at hface
  have hf : o.tile (Tile.Construction.Labels.SelExhaustion.σk side
      Tile.Construction.Family.SelectKeyedRoute.zm) =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side)
        (spell side true (Tile.Construction.Orientation.SelectKeyedLaunch.sourceKey
            key) .launch)) := by
    simpa only [Tile.Construction.Orientation.SelectKeyedLaunch.output,
      Tile.Construction.Orientation.SelectKeyedLaunch.query,
          Tile.Construction.Orientation.SelectKeyedClassifier.queryLabel,
      Tile.Construction.Labels.SelExhaustion.σk_opp,
      show Tile.Construction.Family.SelectKeyedRoute.zp.opposite =
          Tile.Construction.Family.SelectKeyedRoute.zm by rfl] using hface
  change Tile.Construction.Native.SelectClassifier.renderSelect side false o.sourceTile
    (Tile.Construction.Labels.SelExhaustion.σk side Tile.Construction.Family.SelectKeyedRoute.zm) =
        _ at hf
  rw [Tile.Construction.Labels.SelExhaustion.render_face] at hf
  obtain ⟨label, hl, he⟩ := Option.map_eq_some_iff.mp hf
  have hspell := (Tile.Construction.Frames.Frozen.label_injective _ he).symm
  obtain ⟨hzero, _, hlabel, hs⟩ :=
    Tile.Construction.Orientation.SelectKeyedEvenBoundary.station_keyed_match_launch o
      Tile.Construction.Family.SelectKeyedRoute.zm label hl true
      (Tile.Construction.Orientation.SelectKeyedLaunch.sourceKey key) .launch hspell
  refine ⟨o.row.s, hs, ?_, ?_⟩
  · rw [htile]
    have hdata : (Tile.Construction.Labels.SelExhaustion.tab side).base.data =
        cbpData side false := by
      fin_cases side <;> rfl
    obtain ⟨rest, hslots⟩ := List.head?_eq_some_iff.mp
      (Tile.Construction.Return.KeyedReturnLinks.slots_head side false o.row.b o.row.bp)
    let row := o.row
    let slot := o.slot
    have hslotsO : (Tile.Construction.Labels.SelExhaustion.tab side).base.data.slots row.b row.bp =
        (Tile.Checker.TreeStock.pos (-1) 1 1,
          (cbpData side false).luKind, Tile.Construction.Select.Select.Mode.plain) :: rest := by
      have he := congrArg (fun D : Tile.Construction.Select.Select.Data => D.slots row.b row.bp)
          hdata
      exact he.trans hslots
    have hslot := o.slot_at
    rw [hzero, hslotsO] at hslot
    have hslot' := Option.some.inj hslot
    change Tile.Construction.Native.SelectClassifier.renderSelect side false
      ((Tile.Construction.Labels.SelExhaustion.tab side).base.data.tile o.slot.2.1 o.row) = _
    rw [← hslot']
    have ht := congrArg (fun D : Tile.Construction.Select.Select.Data =>
        D.tile (cbpData side false).luKind row) hdata
    rw [ht, Tile.Construction.Odd.InitialDispatchReification.cbp_tile_lu]
    rfl
  · exact (hspell.trans (congrArg (fun l => Tile.Construction.Family.SelectSpelling.spell side
      (false, l)) hlabel)).symm

/-- The original root supplies the exact phase-entry occurrence at column zero.
No receiver row, bit, metadata, frame or choice is inferred from labels. -/
theorem phase_entry (root : Root) (ph : Fin (root.content.n + 1))
    (ref parent : EntryRef) :
    ∃ (col : Fin (root.phaseWord ph.val).bits.length) (a : Occurrence),
      col.val = 0 ∧ a.ref = ref ∧ a.parent = parent ∧
      a.source = .cbpStation root ph col (Tile.Construction.Transport.TrunkTraces.phaseTrace root ph
          col) ∧
      a.index.val = 0 ∧ a.choice = none ∧
      (a.position, a.tile) =
        ((root.phaseFrame ph.val).place (Tile.Checker.TreeStock.pos (-1) 1 1),
          Tile.Construction.Select.SeamReification.cbpHeader root.side (root.phaseParity ph.val)
              (root.phaseStart ph.val)) ∧
      a.predecessorPosition =
        (root.phaseFrame ph.val).place (Tile.Checker.TreeStock.pos (-1) 1 0) ∧
      a.inputFace = Tile.Construction.Labels.SelExhaustion.σk root.side
          Tile.Construction.Family.SelectKeyedRoute.zm := by
  let col : Fin (root.phaseWord ph.val).bits.length :=
      ⟨0, Tile.Construction.Transport.TrunkTraces.phaseWord_pos root ph.val⟩
  let tr := Tile.Construction.Transport.TrunkTraces.phaseTrace root ph col
  obtain ⟨rest, hslots⟩ := List.head?_eq_some_iff.mp
    (Tile.Construction.Return.KeyedReturnLinks.slots_head root.side (root.phaseParity ph.val)
        tr.row.b tr.row.bp)
  have hlen : 0 < (SourcePiece.cbpStation root ph col tr).moves.length := by
    simp only [SourcePiece.moves, List.length_map]
    rw [hslots]
    exact Nat.zero_lt_succ _
  let a : Occurrence :=
    { ref := ref
      parent := parent
      source := .cbpStation root ph col tr
      index := ⟨0, hlen⟩
      choice := none
      choice_eq := by
        show false = (((cbpData root.side (root.phaseParity ph.val)).slots
          tr.row.b tr.row.bp).take (0 + 1)).any
            (fun slot => decide (slot.2.2 = Tile.Construction.Select.Select.Mode.choice))
        rw [hslots]
        rfl }
  have hs : tr.row.s = root.phaseStart ph.val := by
    rw [tr.source_eq]
    simp only [tr, Tile.Construction.Transport.TrunkTraces.phaseTrace,
        Tile.Construction.Transport.TrunkTraces.scanColumn, col, List.take_zero]
    rfl
  have hmove : a.localMove =
      (Tile.Checker.TreeStock.pos (-1) 1 1,
        Tile.Construction.Select.SeamReification.cbpHeader root.side (root.phaseParity ph.val)
            (root.phaseStart ph.val)) := by
    show (SourcePiece.cbpStation root ph col tr).moves[0]'hlen = _
    rw [List.getElem_eq_iff]
    simp only [SourcePiece.moves]
    rw [hslots]
    change some (Position.translate
      (cbpStationOrigin root.side (root.phaseParity ph.val) (root.phaseWord ph.val).bits.length 0)
      (Tile.Checker.TreeStock.pos (-1) 1 1), _) = _
    rw [Tile.Construction.Tower.PredCell.cbpStationOrigin_zero,
        Tile.Construction.Odd.InitialDispatchReification.cbp_tile_lu, hs]
    change some (0 + Tile.Checker.TreeStock.pos (-1) 1 1, _) = _
    rw [zero_add]
    rfl
  have hpred : a.predecessorLocal = Tile.Checker.TreeStock.pos (-1) 1 0 := by
    change Position.translate
      (cbpStationOrigin root.side (root.phaseParity ph.val) (root.phaseWord ph.val).bits.length 0)
      (Tile.Checker.TreeStock.pos (-1) 1 0) = _
    rw [Tile.Construction.Tower.PredCell.cbpStationOrigin_zero]
    change 0 + Tile.Checker.TreeStock.pos (-1) 1 0 = _
    exact zero_add _
  refine ⟨col, a, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change ((root.phaseFrame ph.val).place a.localMove.1, a.localMove.2) = _
    rw [hmove]
  · change (root.phaseFrame ph.val).place a.predecessorLocal = _
    rw [hpred]
  · change (root.phaseFrame ph.val).direction
      (Tile.Construction.Select.Select.routeDirection a.localMove.1 a.predecessorLocal) = _
    rw [hmove, hpred]
    change (root.phaseFrame ph.val).direction Tile.Construction.Family.SelectKeyedRoute.zm = _
    rw [Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.direction, phaseFrame_turn]
    rfl

/-- Map the unchanged full head suffix through the actual exit spelling. -/
theorem return_suffix {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4}
    {odd : Bool} {start : Nat} (ex : CbpExit word side odd start) :
    ∃ front : List Tile.Construction.Passes.Out.OutgoingSource.StringMove, ex.returnMoves = front ++
      [(Tile.Checker.TreeStock.pos (-1) 18 (-1),
          Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side)
            (GlueLift.liftTile (spell side odd ex.key) (sourceFaces (.head 49)))),
       (Tile.Checker.TreeStock.pos (-1) 18 0,
          Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side)
            (GlueLift.liftTile (spell side odd ex.key) (sourceFaces (.head 50))))] := by
  obtain ⟨front, hf⟩ := phase_body_suffix (word.bits.length - 1)
  refine ⟨front.map (fun m => (m.1, Tile.Construction.Frames.Frozen.tile
                                  (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
    (GlueLift.liftTile (spell side odd ex.key) m.2))), ?_⟩
  rw [CbpExit.returnMoves, hf, List.map_append]
  rfl

private theorem last_pair {α : Type} (l pre : List α) (a b : α)
    (he : l = pre ++ [a,b]) (i : Fin l.length) (last : i.val + 1 = l.length) :
    0 < i.val ∧ l.get i = b ∧
      l.get ⟨i.val - 1, by have := i.isLt; omega⟩ = a := by
  have hlen : l.length = pre.length + 2 := by simp only [he, List.length_append,
    List.length_cons, List.length_nil]
  have hi : i.val = pre.length + 1 := by omega
  have hread (j : Nat) : l[j]? = (pre ++ [a,b])[j]? :=
    congrArg (fun xs : List α => xs[j]?) he
  have hfirst : l[i.val - 1]? = some a := by
    rw [hread (i.val-1), List.getElem?_append_right (by omega)]
    have hz : i.val - 1 - pre.length = 0 := by omega
    rw [hz]
    rfl
  have hsecond : l[i.val]? = some b := by
    rw [hread i.val, List.getElem?_append_right (by omega)]
    have hz : i.val - pre.length = 1 := by omega
    rw [hz]
    rfl
  rw [List.getElem?_eq_getElem i.isLt] at hsecond
  rw [List.getElem?_eq_getElem (by omega)] at hfirst
  exact ⟨by omega, Option.some.inj hsecond, Option.some.inj hfirst⟩

/-- Original indexed terminal return node and its actual source predecessor. -/
theorem return_endpoint (root : Root) (ph : Fin (root.content.n + 1))
    (ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : ex.key = root.phaseKey ph.val)
    (d : Occurrence) (source : d.source = .cbpReturn root ph ex key)
    (last : d.index.val + 1 = d.source.moves.length) :
    d.position = (root.phaseFrame ph.val).place (Tile.Checker.TreeStock.pos (-1) 18 0) ∧
    d.tile = Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        root.side)
      (GlueLift.liftTile (spell root.side (root.phaseParity ph.val) ex.key)
        (sourceFaces (.head 50))) ∧
    d.predecessorPosition =
      (root.phaseFrame ph.val).place (Tile.Checker.TreeStock.pos (-1) 18 (-1)) := by
  obtain ⟨dr, dp, ds, i, dc, hdc⟩ := d
  dsimp only at source
  subst ds
  obtain ⟨front, hf⟩ := return_suffix ex
  have hi := last_pair ex.returnMoves front _ _ hf i last
  refine ⟨?_, ?_, ?_⟩
  · change (root.phaseFrame ph.val).place (ex.returnMoves.get i).1 = _
    rw [hi.2.1]
  · change (ex.returnMoves.get i).2 = _
    rw [hi.2.1]
  · change (root.phaseFrame ph.val).place
      (if h : i.val = 0 then _ else (ex.returnMoves[i.val-1]'(by have := i.isLt; omega)).1) = _
    rw [dif_neg (show i.val ≠ 0 by omega)]
    change (root.phaseFrame ph.val).place
      (ex.returnMoves.get ⟨i.val-1, by have := i.isLt; omega⟩).1 = _
    rw [hi.2.2]

theorem occurrence_placed (d : Occurrence) :
    ((Tile.Construction.Return.KeyedReturnLinks.placed d.frame d.source.moves)[d.index.val]'
      (by simp only [Tile.Construction.Return.KeyedReturnLinks.placed, List.length_map]; exact
              d.index.isLt)) =
        (d.position, d.tile) := by
  simp only [Tile.Construction.Return.KeyedReturnLinks.placed, List.getElem_map]
  rfl

/-- Reconstruct the true whole-phase source successor, including fresh
references, exact output word, and all physical predecessor/port fields. -/
theorem phase_successor (root : Root) (ph next : Fin (root.content.n + 1))
    (step : next.val = ph.val + 1)
    (ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : ex.key = root.phaseKey ph.val)
    (d : Occurrence) (source : d.source = .cbpReturn root ph ex key)
    (last : d.index.val + 1 = d.source.moves.length) (ref : EntryRef) :
    ∃ (col : Fin (root.phaseWord next.val).bits.length) (a : Occurrence),
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceSuccessor d a ∧ a.ref = ref ∧
      a.parent = d.ref ∧
      a.source = .cbpStation root next col (Tile.Construction.Transport.TrunkTraces.phaseTrace root
                                          next col) ∧
      a.index.val = 0 ∧ a.choice = none ∧
      (a.position, a.tile) =
        ((root.phaseFrame next.val).place (Tile.Checker.TreeStock.pos (-1) 1 1),
          Tile.Construction.Select.SeamReification.cbpHeader root.side (root.phaseParity next.val)
            (root.phaseStart next.val)) := by
  obtain ⟨col, a, hc, href, hpar, hsrc, hi, hnone, hnode, hpred, hinput⟩ :=
    phase_entry root next ref d.ref
  have old := return_endpoint root ph ex key d source last
  have hposition : d.position = a.predecessorPosition := by
    rw [old.1, hpred]
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseFrame
    rw [Tile.Construction.Return.KeyedReturnLinks.shift_place,
        Tile.Construction.Return.KeyedReturnLinks.shift_place]
    congr 1
    funext axis
    fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos, step] <;> omega
  have oldMoves : (SourcePiece.cbpReturn root ph (Tile.Construction.Transport.TrunkTraces.phaseExit
      root ph) rfl).moves =
      d.source.moves := by
    rw [source]
    exact (Tile.Construction.Align.PaceDeterminism.return_moves root ph ex key).symm
  have holdlen : d.index.val + 1 = (Tile.Construction.Return.KeyedReturnLinks.placed
      (root.phaseFrame ph.val)
      (SourcePiece.cbpReturn root ph (Tile.Construction.Transport.TrunkTraces.phaseExit root ph)
          rfl).moves).length := by
    rw [oldMoves]
    simpa only [Tile.Construction.Return.KeyedReturnLinks.placed, List.length_map] using last
  have newlen : 0 < (Tile.Construction.Return.KeyedReturnLinks.placed (root.phaseFrame next.val)
      (SourcePiece.cbpStation root next col (Tile.Construction.Transport.TrunkTraces.phaseTrace root
          next col)).moves).length := by
    have hh := a.index.isLt
    rw [hi, hsrc] at hh
    simpa only [Tile.Construction.Return.KeyedReturnLinks.placed, List.length_map] using hh
  have sl := Tile.Construction.Return.KeyedReturnLinks.phase_seam root ph next
      step col hc d.index.val holdlen newlen
  have hleft : ((Tile.Construction.Return.KeyedReturnLinks.placed (root.phaseFrame ph.val)
      (SourcePiece.cbpReturn root ph (Tile.Construction.Transport.TrunkTraces.phaseExit root ph)
          rfl).moves)[d.index.val]'
        (by omega)) = (d.position,d.tile) := by
    have he := congrArg (fun l : List Tile.Construction.Passes.Out.OutgoingSource.StringMove =>
      (Tile.Construction.Return.KeyedReturnLinks.placed (root.phaseFrame ph.val) l)[d.index.val]?)
          oldMoves
    have hframe : d.frame = root.phaseFrame ph.val := by rw [Occurrence.frame, source]; rfl
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by
      simp only [Tile.Construction.Return.KeyedReturnLinks.placed,List.length_map]; exact
          d.index.isLt)] at he
    have he' := Option.some.inj he
    rw [he', ← hframe]
    exact occurrence_placed d
  have hright : ((Tile.Construction.Return.KeyedReturnLinks.placed (root.phaseFrame next.val)
      (SourcePiece.cbpStation root next col (Tile.Construction.Transport.TrunkTraces.phaseTrace root
          next col)).moves)[0]'newlen) =
        (a.position,a.tile) := by
    have hframe : a.frame = root.phaseFrame next.val := by rw [Occurrence.frame, hsrc]; rfl
    have haopt : (Tile.Construction.Return.KeyedReturnLinks.placed a.frame
        a.source.moves)[a.index.val]? =
        some (a.position,a.tile) := by
      rw [List.getElem?_eq_getElem (by simp only [Tile.Construction.Return.KeyedReturnLinks.placed,
                                          List.length_map]; exact a.index.isLt)]
      exact congrArg some (occurrence_placed a)
    rw [hi, hframe] at haopt
    have heq := congrArg (fun src : SourcePiece =>
      (Tile.Construction.Return.KeyedReturnLinks.placed (root.phaseFrame next.val) src.moves)[0]?)
          hsrc.symm
    have hh := heq.trans haopt
    rw [List.getElem?_eq_getElem newlen] at hh
    exact Option.some.inj hh
  rw [hleft, hright] at sl
  obtain ⟨e, he, hpositive⟩ := sl
  change nbr a.position e = d.position at he
  have hinputpos : nbr a.position a.inputFace = d.position := by
    have hapos : a.position = (root.phaseFrame next.val).place
        (Tile.Checker.TreeStock.pos (-1) 1 1) := congrArg Prod.fst hnode
    rw [hapos, hinput, hposition, hpred]
    have hd : Tile.Construction.Labels.SelExhaustion.σk root.side
        Tile.Construction.Family.SelectKeyedRoute.zm =
        turnJ (root.phaseFrame next.val).turn Tile.Construction.Family.SelectKeyedRoute.zm := by
      rw [phaseFrame_turn]
    rw [hd, place_nbr]
    congr 1
    funext axis
    fin_cases axis <;> rfl
  have heq : e = a.inputFace :=
    (Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr a.position d.position e
        he).symm.trans
      (Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr a.position d.position
          a.inputFace hinputpos)
  obtain ⟨g, ha, hb⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpositive
  rw [heq] at ha hb
  refine ⟨col, a, ?_, href, hpar, hsrc, hi, hnone, hnode⟩
  refine ⟨?_, hpar, hposition, hinputpos, g, ha, hb⟩
  apply Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceGraph.join d a
  · rw [source, hsrc]
    exact .cbpPhase root ph next ex key step (phase_output root ph next step ex) col hc _
  · exact last
  · exact hi
  · rw [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.JoinChoice, source, hsrc]
    exact hnone

/-! ## 2. The child node and its source successor -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

theorem prior_mem_Blk (d : Occurrence) (q : Position 3)
    (h : q ∈ (d.source.moves.take d.index.val).map fun m => d.frame.place m.1) :
    q ∈ (AuthSource.dispatch d : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  exact List.mem_cons_of_mem _ (List.mem_append_right _ h)

/-- An occurrence registered in the tower below `c` occupies its cell before `c`. -/
theorem reg_cell (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (e : Occurrence) (hreg : Reg T (.dispatch e : AuthSource code hcode hseed))
    (h : e.position = (history.placement c).position) : False := by
  obtain ⟨a, ha, hsa⟩ := hreg
  have hnode := (T.1 a ha).node_eq
  rw [hsa] at hnode
  have hpos : (history.placement a).position = e.position := (congrArg Prod.fst hnode).symm
  exact not_earlier_cell c a (by omega) (hpos.trans h)

theorem guide_cell (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (root : Root) (ph : Fin (root.content.n + 1)) (j : Nat)
    (hreg : Tile.Construction.Dispatch.GuideOccupied.DLast (code := code) (hcode := hcode)
        (hseed := hseed)
      T root ph.val j)
    (h : (root.phaseFrame ph.val).place (Position.translate
        (cbpStationOrigin root.side (root.phaseParity ph.val) (root.phaseWord ph.val).bits.length j)
        (Tile.Construction.Select.Select.pos 31 8 6)) = (history.placement c).position) :
            False := by
  obtain ⟨d', ph', col', tr', ⟨a, ha, hsa⟩, hd', hph, hcol, hlast⟩ := hreg
  have hq := Tile.Construction.Dispatch.GuideOccupied.guide_mem_prior (code := code)
      (hcode := hcode)
    (hseed := hseed) d' root ph' col' tr' hd' hlast
  rw [hcol] at hq
  rw [hph] at hq
  rw [← hsa] at hq
  obtain ⟨g, hg, hgpos⟩ := Tile.Construction.Tower.BlockedOccupied.prior_cells_earlier T _ a ha rfl
      _ hq
  exact not_earlier_cell c g (by omega) (hgpos.trans h)

theorem choiceStep_of_eq (a b : Occurrence) (h : b.choice = a.choice) :
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.ChoiceStep a b := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.ChoiceStep
  rw [← h]
  rcases b.choice with _ | r <;> simp

theorem stop_mem_Blk (d : Occurrence) (root : Root) (ph : Fin (root.content.n + 1))
    (exit : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : exit.key = root.phaseKey ph.val)
    (hd : d.source = .cbpReturn root ph exit key) :
    (root.phaseFrame ph.val).place (Tile.Checker.TreeStock.pos (-1) 8 4) ∈
      (AuthSource.dispatch d : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  have hst : stage (AuthSource.dispatch d : AuthSource code hcode hseed) =
      some (.dispatch root (.cbp ph)) := by
    obtain ⟨dref, dpar, dsrc, didx, dch, dceq⟩ := d
    simp only at hd
    subst hd
    rfl
  rw [hst]
  change _ ∈ (needs hcode hseed (.dispatch root (.cbp ph))).map Need.position
  unfold needs
  refine List.mem_map.mpr ⟨⟨.stop, (root.phaseFrame ph.val).place
    (Tile.Checker.TreeStock.pos (-1) 8 4)⟩, ?_, rfl⟩
  simp [strip]

/-- **The child of a dispatch CBP extra or non-final return cell.** -/
theorem dispatch_return_node (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n + 1))
    (exit : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : exit.key = root.phaseKey ph.val)
    (hd : d.source = .cbpExtra root ph exit key ∨
      (d.source = .cbpReturn root ph exit key ∧ d.index.val + 1 < d.source.moves.length)) :
    ∃ after : Occurrence, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceSuccessor d
        after ∧
      after.ref = .birth (history.rank c) ∧ after.parent = d.ref ∧
      after.source = .cbpReturn root ph exit key ∧ after.choice = d.choice ∧
      ((history.placement c).position, (history.placement c).tile) =
        (after.position, after.tile) := by
  obtain ⟨position, stock, positive, fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T
      c hc p hp hpar
  rw [hs] at position positive fresh
  have hp' : history.rank p < n := by omega
  have hs' : (T.1 p hp').source = .dispatch d := hs
  have hL : 0 < (root.phaseWord ph.val).bits.length := by have := exit.final; omega
  have hcol : exit.column.val = (root.phaseWord ph.val).bits.length - 1 := by
    have := exit.final; omega
  have hanc := Tile.Construction.Dispatch.GuideOccupied.return_anc T _ p hp' rfl d hs' root ph exit
      key
    (hd.imp id And.left)
  obtain ⟨dref, dpar, dsrc, didx, dch, dceq⟩ := d
  simp only at hd hanc
  rcases hd with hd | ⟨hd, hlast⟩ <;> subst hd
  · -- the extra
    obtain ⟨i0, hi0⟩ := didx
    have h0 : i0 = 0 := by
      have := hi0
      simp [SourcePiece.moves, CbpExit.extraMoves] at this
      omega
    subst h0
    set F := root.phaseFrame ph.val with hF
    set j := Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex root.side with hj
    set O := cbpStationOrigin root.side (root.phaseParity ph.val)
      (root.phaseWord ph.val).bits.length exit.column.val with hO
    have hmpos : (AuthSource.dispatch (⟨dref, dpar, .cbpExtra root ph exit key, ⟨0, hi0⟩, dch,
        dceq⟩ :
        Occurrence) : AuthSource code hcode hseed).move.1 =
        F.place (Position.translate O (Tile.Construction.Select.Select.pos 31 2 0)) := rfl
    have hdtile : (⟨dref, dpar, .cbpExtra root ph exit key, ⟨0, hi0⟩, dch, dceq⟩ :
        Occurrence).tile =
        Tile.Construction.Frames.Frozen.tile j (GlueLift.liftTile
          (fun l => Tile.Construction.Family.SelectSpelling.spell root.side
              (root.phaseParity ph.val, l))
          ((cbpData root.side (root.phaseParity ph.val)).head (keyId exit.key))) := by
      change Tile.Construction.Frames.Frozen.tile j (GlueLift.liftTile
          (fun l => Tile.Construction.Family.SelectSpelling.spell root.side
              (root.phaseParity ph.val, l))
          ((cbpData root.side (root.phaseParity ph.val)).head
            ((cbpData root.side (root.phaseParity ph.val)).keyOf exit.trace.row.t))) = _
      rw [exit.live]
    have hmtile : (AuthSource.dispatch (⟨dref, dpar, .cbpExtra root ph exit key, ⟨0, hi0⟩, dch,
        dceq⟩ :
        Occurrence) : AuthSource code hcode hseed).move.2 =
        Tile.Construction.Frames.Frozen.tile j (GlueLift.liftTile
          (fun l => Tile.Construction.Family.SelectSpelling.spell root.side
              (root.phaseParity ph.val, l))
          ((cbpData root.side (root.phaseParity ph.val)).head (keyId exit.key))) := hdtile
    have hpred : (AuthSource.dispatch (⟨dref, dpar, .cbpExtra root ph exit key, ⟨0, hi0⟩, dch,
        dceq⟩ :
        Occurrence) : AuthSource code hcode hseed).predCell =
        F.place (Position.translate O (Tile.Construction.Select.Select.pos 31 1 0)) := rfl
    rw [hmpos] at position
    rw [hmtile] at positive
    obtain ⟨e, he⟩ : ∃ e, turnJ j e = (raw.parent c).direction.opposite :=
      ⟨_, Equiv.apply_symm_apply _ _⟩
    rw [← he] at positive position
    obtain ⟨l, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
    rw [Tile.Construction.Family.OwnedFrame.tile_face, GlueLift.liftTile_apply] at hX
    have hnb : ∀ q, nbr (F.place (Position.translate O
        (Tile.Construction.Select.Select.pos 31 2 0))) (turnJ j q) =
        F.place (nbr (Position.translate O (Tile.Construction.Select.Select.pos 31 2 0)) q) := by
      intro q
      rw [hj, ← phaseFrame_turn root ph.val]
      exact place_nbr F _ q
    by_cases hym : e = Tile.Construction.Family.SelectKeyedRoute.ym
    · exfalso
      subst hym
      apply fresh
      rw [position, hnb, cell_pred, ← hpred]
      exact Tile.Construction.Tower.PredCell.predCell_mem_Blk _
    by_cases hzp : e = Tile.Construction.Family.SelectKeyedRoute.zp
    · subst hzp
      rw [Tile.Construction.Return.KeyedReturnLinks.head_zp, Option.map_some] at hX
      have hopp : (turnJ j Tile.Construction.Family.SelectKeyedRoute.zp).opposite =
          turnJ j Tile.Construction.Family.SelectKeyedRoute.zm :=
        (Tile.Construction.Family.OwnedFrame.turnJ_opp _
            Tile.Construction.Family.SelectKeyedRoute.zp).symm
      rw [hopp, ← Option.some.inj hX] at hT
      have hc' := Tile.Construction.Return.KeyedFibre.star_fibre root.side (root.phaseParity ph.val)
          exit.key
        (.tailEdge 0) (by decide) _ stock _ hT
      have hs'' : (Tile.Construction.Return.KeyedFibre.σ root.side).symm
          (turnJ j Tile.Construction.Family.SelectKeyedRoute.zm) =
          Tile.Construction.Family.SelectKeyedRoute.zm := Equiv.symm_apply_apply _ _
      rw [Tile.Construction.Return.KeyedFibre.Concl, hs''] at hc'
      have hxt : (history.placement c).tile =
          Tile.Construction.Return.KeyedFibre.keyedTile root.side (root.phaseParity ph.val) exit.key
              (.tailRest 0) := by
        rcases hc' with ⟨r', hr', hxr⟩ | ⟨-, hz⟩
        · rcases Tile.Construction.Passes.Out.BtermLiftJ.face_spec (.role r') _ _ hr' with ⟨h1, -⟩ | h2
          · simp only [Tile.Construction.Passes.Out.BtermLiftJ.recvR,
              Tile.Construction.Passes.Out.BtermLiftJ.RT.role.injEq] at h1
            subst h1
            exact hxr
          · exact absurd h2 (by decide)
        · exact absurd hz (by decide)
      obtain ⟨C, hC⟩ := Tile.Construction.Return.KeyedReturnLinks.bodyM_cons
          ((root.phaseWord ph.val).bits.length - 1)
      have hb0 : 0 < exit.returnMoves.length := by
        rw [returnMoves_length, hC]; simp
      have hget0 := returnMoves_get exit 0 hb0
      rw [Tile.Construction.Return.KeyedReturnLinks.getElem_zero_of_eq hC] at hget0
      let after : Occurrence := ⟨.birth (history.rank c), dref, .cbpReturn root ph exit key,
        ⟨0, hb0⟩, dch, dceq⟩
      have hapos : after.position = F.place (P ((0, 2, 1) +
          sh ((root.phaseWord ph.val).bits.length - 1 + 1))) := by
        change F.place (exit.returnMoves[0]'hb0).1 = _
        rw [hget0]
        rfl
      have hatile : after.tile = Tile.Construction.Frames.Frozen.tile j (GlueLift.liftTile
          (spell root.side (root.phaseParity ph.val) exit.key) (sourceFaces (.tailRest 0))) := by
        change (exit.returnMoves[0]'hb0).2 = _
        rw [hget0]
        rfl
      have hcell : nbr (Position.translate O (Tile.Construction.Select.Select.pos 31 2 0))
          Tile.Construction.Family.SelectKeyedRoute.zp =
          P ((0, 2, 1) + sh ((root.phaseWord ph.val).bits.length - 1 + 1)) := by
        rw [hO, hcol]
        exact cell_tail0 root.side (root.phaseParity ph.val) _ hL
      have hgeo := succ_geometry F j (phaseFrame_turn root ph.val)
        (Position.translate O (Tile.Construction.Select.Select.pos 31 2 0))
        (P ((0, 2, 1) + sh ((root.phaseWord ph.val).bits.length - 1 + 1)))
        Tile.Construction.Family.SelectKeyedRoute.zp hcell
        ((cbpData root.side (root.phaseParity ph.val)).head (keyId exit.key))
        (sourceFaces (.tailRest 0))
        (fun l => Tile.Construction.Family.SelectSpelling.spell root.side
            (root.phaseParity ph.val, l))
        (spell root.side (root.phaseParity ph.val) exit.key)
        (spell root.side (root.phaseParity ph.val) exit.key (.tailEdge 0))
        (Tile.Construction.Return.KeyedReturnLinks.head_zp _ _ _) (by
          have h := Tile.Construction.Return.KeyedReturnLinks.tail0_zm
          change sourceFaces (.tailRest 0) Tile.Construction.Family.SelectKeyedRoute.zm = _ at h
          change Option.map _
              (sourceFaces (.tailRest 0) Tile.Construction.Family.SelectKeyedRoute.zm) = _
          rw [h]
          rfl)
      have hin : after.inputFace = F.direction (Tile.Construction.Select.Select.routeDirection
          (P ((0, 2, 1) + sh ((root.phaseWord ph.val).bits.length - 1 + 1)))
          (Position.translate O (Tile.Construction.Select.Select.pos 31 2 0))) := by
        change F.direction (Tile.Construction.Select.Select.routeDirection
            (exit.returnMoves[0]'hb0).1
          (Position.translate O (Tile.Construction.Select.Select.pos 31 2 0))) = _
        rw [hget0]
        rfl
      refine ⟨after, ⟨?_, rfl, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, ?_⟩
      · refine .join _ _ (.cbpBody root ph exit key) ?_ rfl ?_
        · rfl
        · rfl
      · rfl
      · rw [hin, hapos]
        exact hgeo.1
      · obtain ⟨g, hg1, hg2⟩ := hgeo.2
        refine ⟨g, ?_, ?_⟩
        · rw [hin, hatile]
          exact hg1
        · rw [hin, hdtile]
          exact hg2
      · refine Prod.ext ?_ ?_
        · rw [position, hnb, hcell, hapos]
        · rw [hxt, hatile]
          rfl
    · exfalso
      rw [head_blank root.side (root.phaseParity ph.val) exit.key e hym hzp] at hX
      cases hX
  · -- a return body cell
    set F := root.phaseFrame ph.val with hF
    set j := Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex root.side with hj
    obtain ⟨i, hi⟩ := didx
    have hlast' : i + 1 < exit.returnMoves.length := hlast
    have hiB : i + 1 < (bodyM ((root.phaseWord ph.val).bits.length - 1)).length := by
      rw [← returnMoves_length exit]; exact hlast'
    have hget := returnMoves_get exit i hi
    have hget1 := returnMoves_get exit (i + 1) hlast'
    have hpos : (AuthSource.dispatch (⟨dref, dpar, .cbpReturn root ph exit key, ⟨i, hi⟩, dch,
        dceq⟩ :
        Occurrence) : AuthSource code hcode hseed).move.1 =
        (placeMove root.side (root.phaseParity ph.val) exit.key F
          ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i]'(by omega))).1 := by
      change F.place (exit.returnMoves[i]'hi).1 = _
      rw [hget]
      rfl
    have hdtile : (⟨dref, dpar, .cbpReturn root ph exit key, ⟨i, hi⟩, dch, dceq⟩ :
        Occurrence).tile =
        (placeMove root.side (root.phaseParity ph.val) exit.key F
          ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i]'(by omega))).2 := by
      change (exit.returnMoves[i]'hi).2 = _
      rw [hget]
      rfl
    have htile : (AuthSource.dispatch (⟨dref, dpar, .cbpReturn root ph exit key, ⟨i, hi⟩, dch,
        dceq⟩ :
        Occurrence) : AuthSource code hcode hseed).move.2 =
        (placeMove root.side (root.phaseParity ph.val) exit.key F
          ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i]'(by omega))).2 := hdtile
    rw [htile] at positive
    rw [hpos] at position
    rcases Tile.Construction.Return.KeyedReturnContact.body_contact root.side
        (root.phaseParity ph.val) exit.key F
        (phaseFrame_turn root ph.val) ((root.phaseWord ph.val).bits.length - 1) i hiB
        (history.placement c).tile stock _ positive with
      ⟨hnb, hxt⟩ | ⟨q, hq, hnb⟩ | ⟨q, hq, hnb⟩
    · let after : Occurrence := ⟨.birth (history.rank c), dref, .cbpReturn root ph exit key,
        ⟨i + 1, hlast'⟩, dch, dceq⟩
      have hapos : after.position = (placeMove root.side (root.phaseParity ph.val) exit.key F
          ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i + 1]'hiB)).1 := by
        change F.place (exit.returnMoves[i + 1]'hlast').1 = _
        rw [hget1]
        rfl
      have hatile : after.tile = (placeMove root.side (root.phaseParity ph.val) exit.key F
          ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i + 1]'hiB)).2 := by
        change (exit.returnMoves[i + 1]'hlast').2 = _
        rw [hget1]
        rfl
      have hpl : after.predecessorLocal =
          ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i]'(by omega)).1 := by
        rw [Occurrence.predecessorLocal,
          dif_neg (show ¬ after.index.val = 0 from Nat.succ_ne_zero i)]
        change (exit.returnMoves[i]'hi).1 = _
        rw [hget]
      have hin : after.inputFace = F.direction (Tile.Construction.Select.Select.routeDirection
          ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i + 1]'hiB).1
          ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i]'(by omega)).1) := by
        rw [Occurrence.inputFace, hpl]
        change F.direction (Tile.Construction.Select.Select.routeDirection
            (exit.returnMoves[i + 1]'hlast').1 _) = _
        rw [hget1]
      obtain ⟨out, l, hxy, ha, hb⟩ := Tile.Construction.Return.KeyedReturnLinks.body_chain
        ((root.phaseWord ph.val).bits.length - 1) i hiB
      have hgeo := succ_geometry F j (phaseFrame_turn root ph.val)
        ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i]'(by omega)).1
        ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i + 1]'hiB).1 out hxy
        ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i]'(by omega)).2
        ((bodyM ((root.phaseWord ph.val).bits.length - 1))[i + 1]'hiB).2
        (spell root.side (root.phaseParity ph.val) exit.key)
        (spell root.side (root.phaseParity ph.val) exit.key)
        (spell root.side (root.phaseParity ph.val) exit.key l)
        (by rw [ha]; rfl) (by rw [hb]; rfl)
      refine ⟨after, ⟨?_, rfl, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, ?_⟩
      · exact .serial _ _ rfl rfl (choiceStep_of_eq _ _ rfl)
      · change F.place (exit.returnMoves[i]'hi).1 = F.place after.predecessorLocal
        rw [hpl, hget]
      · rw [hin, hapos]
        change _ = F.place (exit.returnMoves[i]'hi).1
        rw [hget]
        exact hgeo.1
      · obtain ⟨g, hg1, hg2⟩ := hgeo.2
        refine ⟨g, ?_, ?_⟩
        · rw [hin, hatile]
          exact hg1
        · rw [hin, hdtile]
          exact hg2
      · refine Prod.ext ?_ ?_
        · rw [position, hnb, hapos]
        · rw [hxt, hatile]
    · exfalso
      have hcp := position.trans hnb
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
      simp only [blockersL, List.mem_cons, List.mem_map, List.mem_range] at hc'
      rcases hc' with rfl | rfl | ⟨k, hk, rfl⟩
      · obtain ⟨e, hreg, he⟩ := hanc.2 rfl
        apply reg_cell T c hc e hreg
        rw [hcp, cell_head root.side (root.phaseParity ph.val) _ hL, ← hcol]
        obtain ⟨eref, epar, esrc, ⟨ei, hei⟩, ech, eceq⟩ := e
        simp only at he
        subst he
        have he0 : ei = 0 := by
          have := hei
          simp [SourcePiece.moves, CbpExit.extraMoves] at this
          omega
        subst he0
        rfl
      · apply fresh
        rw [hcp, cell_stop]
        exact stop_mem_Blk _ root ph exit key rfl
      · apply guide_cell T c hc root ph k (hanc.1 k (by omega))
        rw [hcp, cell_guide root.side (root.phaseParity ph.val) _ k (by omega)]
        try rfl
    · exfalso
      apply fresh
      rw [position, hnb]
      apply prior_mem_Blk
      change _ ∈ (exit.returnMoves.take i).map _
      simp only [CbpExit.returnMoves, ← List.map_take, List.map_map]
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      exact List.mem_map.mpr ⟨y, hy, rfl⟩

/-- The choice binding of the extra or a return cell is that of the exit: it moves to the next
return cell of the same exit with the same retained choice. -/
theorem bind_transfer (D A : Occurrence) (root : Root) (ph : Fin (root.content.n + 1))
    (exit : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : exit.key = root.phaseKey ph.val)
    (hD : D.source = .cbpExtra root ph exit key ∨ D.source = .cbpReturn root ph exit key)
    (hA : A.source = .cbpReturn root ph exit key) (hch : A.choice = D.choice)
    (seed : RawAssembly 3 (GluePort String))
    (event : Nat → Option (Position 3 × PhysicalTile 3 String))
    (h : D.ChoiceBinding seed event) : A.ChoiceBinding seed event := by
  obtain ⟨dref, dpar, dsrc, didx, dch, dceq⟩ := D
  obtain ⟨aref, apar, asrc, aidx, ach, aceq⟩ := A
  simp only at hD hA hch
  subst hA hch
  rcases hD with hD | hD <;> subst hD <;> rcases ach with _ | ref <;> first | trivial | exact h

/-- **Dispatch CBP extra / return parent.**  A birth whose registered raw parent is a dispatch
CBP extra or a non-final keyed-return cell is admitted, as the next return cell of the same
exit, along `AuthSourceEdge.dispatch`. -/
theorem raw_dispatch_return_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n + 1))
    (exit : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : exit.key = root.phaseKey ph.val)
    (hd : d.source = .cbpExtra root ph exit key ∨
      (d.source = .cbpReturn root ph exit key ∧ d.index.val + 1 < d.source.moves.length)) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨after, succ, href, hparent, hsrc, hch, node⟩ :=
    dispatch_return_node T c hc p hp hpar d hs root ph exit key hd
  have hcb := (prevOf T c hc p hp).choice_bound
  rw [hs] at hcb
  obtain ⟨hdref, hbind, hearl⟩ := hcb
  refine admit_birth raw c p hp (prevOf T c hc) hpar (.dispatch after) node.symm
    ⟨href, ?_, ?_⟩ trivial ?_ ?_ ?_
  · exact bind_transfer d after root ph exit key (hd.imp id And.left) hsrc hch _ _ hbind
  · intro ref h
    rw [hch] at h
    left
    rcases hearl ref h with h1 | h1
    · cases ref with
      | seed _ => trivial
      | birth k =>
        change k < history.rank c
        have : k < history.rank p := h1
        omega
    · rw [h1, hdref]
      exact hp
  · change after.parent = _
    rw [hparent, hdref]
  · rw [hs]
    exact AuthSourceEdge.dispatch d after succ
  · intro d' h'
    cases h'
    exact Tile.Construction.Tower.BirthStep.dispatch_root T hc p hp d after hs succ

/-- A genuine odd final-return birth in a nonfinal phase is precisely the
next original even phase entry. All word/control/frame data are produced. -/
theorem raw_dispatch_phase_node (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence)
    (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n + 1))
    (ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : ex.key = root.phaseKey ph.val)
    (source : d.source = .cbpReturn root ph ex key)
    (last : d.index.val + 1 = d.source.moves.length)
    (odd : root.phaseParity ph.val = true) (nonfinal : ph.val < root.content.n) :
    ∃ a : Occurrence, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceSuccessor d a ∧
      a.ref = .birth (history.rank c) ∧ a.parent = d.ref ∧ a.choice = none ∧
      ((history.placement c).position, (history.placement c).tile) = (a.position,a.tile) := by
  let next : Fin (root.content.n+1) := ⟨ph.val+1, by omega⟩
  have step : next.val = ph.val+1 := rfl
  have neweven : root.phaseParity next.val = false := by
    rw [step]
    change Bool.not (root.phaseParity ph.val) = false
    rw [odd]
    rfl
  obtain ⟨col, a, succ, href, hparent, hasrc, hi, hnone, hanode⟩ :=
    phase_successor root ph next step ex key d source last (.birth (history.rank c))
  obtain ⟨lk, hlk⟩ : ∃ lk : Tile.Construction.Orientation.SelectKeyedLaunch.LaunchKey,
      ex.key = Tile.Construction.Orientation.SelectKeyedLaunch.sourceKey lk := by
    rw [key]
    by_cases ha : ph.val+1 ≤ root.chosen.val
    · exact ⟨.align, by simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseKey,
        ha, Tile.Construction.Orientation.SelectKeyedLaunch.sourceKey]⟩
    · have hb : ph.val+1 ≤ root.content.n := by omega
      exact ⟨.pace, by simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseKey, ha,
          hb, Tile.Construction.Orientation.SelectKeyedLaunch.sourceKey]⟩
  have old := return_endpoint root ph ex key d source last
  have htile : d.tile = Tile.Construction.Orientation.SelectKeyedLaunch.tile root.side lk := by
    rw [old.2.1, hlk, odd]
    rfl
  obtain ⟨position, stock, positive, fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T
      c hc p hp hpar
  rw [hs] at position positive fresh
  change (history.placement c).position = nbr d.position (raw.parent c).direction.opposite
      at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw d.tile
      (history.placement c).tile
    (raw.parent c).direction.opposite at positive
  rw [htile] at positive
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position = nbr d.position e at position
  have inputBack : nbr d.position (Tile.Construction.Orientation.SelectKeyedLaunch.input
      root.side) =
      d.predecessorPosition := by
    rw [old.1, old.2.2]
    have hd : Tile.Construction.Orientation.SelectKeyedLaunch.input root.side =
        turnJ (root.phaseFrame ph.val).turn Tile.Construction.Family.SelectKeyedRoute.zm := by
      rw [phaseFrame_turn]
      rfl
    rw [hd, place_nbr]
    congr 1
    funext axis
    fin_cases axis <;> rfl
  by_cases hin : e = Tile.Construction.Orientation.SelectKeyedLaunch.input root.side
  · apply False.elim
    apply fresh
    rw [position, hin, inputBack]
    exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
        (AuthSource.dispatch d : AuthSource code hcode hseed)
  obtain ⟨label, parentFace, childFace⟩ :=
    Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  change Tile.Construction.Orientation.SelectKeyedLaunch.tile root.side lk e =
      some label at parentFace
  change (history.placement c).tile e.opposite = some label at childFace
  have hout := Tile.Construction.Orientation.SelectKeyedLaunch.noninput_face root.side lk e label
      parentFace hin
  have hlabel : label = Tile.Construction.Orientation.SelectKeyedLaunch.query root.side lk := by
    rw [hout] at parentFace
    exact Option.some.inj (parentFace.symm.trans
      (Tile.Construction.Orientation.SelectKeyedLaunch.output_face root.side lk))
  have received : (history.placement c).tile
      (Tile.Construction.Orientation.SelectKeyedLaunch.output root.side).opposite =
      some (Tile.Construction.Orientation.SelectKeyedLaunch.query root.side lk) := by
    simpa only [hout, hlabel] using childFace
  obtain ⟨s, hscontrol, hwhole, hlaunch⟩ := odd_launch_header root.side lk
    (history.placement c).tile stock received
  have targetControl : root.phaseStart next.val = 0 ∨ root.phaseStart next.val = 2 := by
    have hh := Tile.Construction.Align.PaceDeterminism.phaseStart_cases
      (Tile.Construction.Align.Chain.sideTable root.side (root.phaseParity next.val))
          root.chosen.val next.val
    have hst := Tile.Construction.Passes.Cbp.TakeExclusion.sideTable_starts root.side
        (root.phaseParity next.val)
    exact hh.imp (fun h => h.trans hst.1) (fun h => h.trans hst.2)
  have expectedLaunch := Tile.Construction.Return.KeyedReturnLinks.next_launch_label root ph next
      step
  rw [neweven, odd, ← key, hlk,
    (Tile.Construction.Return.KeyedReturnLinks.launch_data root.side false).1] at expectedLaunch
  have hstate : s = root.phaseStart next.val :=
    launch_control root.side s (root.phaseStart next.val) hscontrol targetControl
      (hlaunch.trans expectedLaunch.symm)
  rw [hstate] at hwhole
  have childPosition : (history.placement c).position =
      (root.phaseFrame next.val).place (Tile.Checker.TreeStock.pos (-1) 1 1) := by
    rw [position, hout, old.1]
    have hd : Tile.Construction.Orientation.SelectKeyedLaunch.output root.side =
        turnJ (root.phaseFrame ph.val).turn Tile.Construction.Family.SelectKeyedRoute.zp := by
      rw [phaseFrame_turn]
      rfl
    rw [hd, place_nbr]
    have hstep : nbr (Tile.Checker.TreeStock.pos (-1) 18 0)
        Tile.Construction.Family.SelectKeyedRoute.zp = Tile.Checker.TreeStock.pos (-1) 18 1 := by
      funext axis; fin_cases axis <;> rfl
    rw [hstep]
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseFrame
    rw [Tile.Construction.Return.KeyedReturnLinks.shift_place,
        Tile.Construction.Return.KeyedReturnLinks.shift_place]
    congr 1
    funext axis
    fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos, step] <;> omega
  refine ⟨a, succ, href, hparent, hnone, ?_⟩
  rw [hanode, neweven]
  exact Prod.ext childPosition hwhole

/-- Original SourceRegistration branch: no successor, word, control,
geometry, source-registration or future-completion premise is supplied. -/
theorem raw_dispatch_phase_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n + 1))
    (ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : ex.key = root.phaseKey ph.val)
    (source : d.source = .cbpReturn root ph ex key)
    (last : d.index.val + 1 = d.source.moves.length)
    (odd : root.phaseParity ph.val = true) (nonfinal : ph.val < root.content.n) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨a, succ, href, hparent, hnone, node⟩ :=
    raw_dispatch_phase_node T c hc p hp hpar d hs root ph ex key source last odd nonfinal
  have hdref := (prevOf T c hc p hp).choice_bound
  rw [hs] at hdref
  refine admit_birth raw c p hp (prevOf T c hc) hpar (.dispatch a) node.symm
    (dispatch_none_bound a c href hnone) trivial ?_ ?_ ?_
  · change a.parent = .birth (history.rank p)
    exact hparent.trans hdref.1
  · rw [hs]
    exact AuthSourceEdge.dispatch d a succ
  · intro d' h'
    cases h'
    exact Tile.Construction.Tower.BirthStep.dispatch_root T hc p hp d a hs succ

/-! ## The actual terminal-phase FUP entry -/

/-- Reuse the already checked original receiver index. These are two
lookups in its existing bucket array, with no new stock scan. -/
private theorem fup_launch_bucket (p : Bool) :
    indexBucket Tile.Construction.Passes.Fup.PieceGenerated.portZmRows
      (Tile.Construction.Passes.Fup.PieceGenerated.faceCode
        (some (Tile.Construction.Passes.Cbp.FupLaunch.launchCode p))) =
      #[if p then 0 else 433] := by
  cases p
  · exact Tile.Construction.Passes.Fup.FanTables.zm_bucket_lu .odd
  · exact Tile.Construction.Passes.Fup.FanTables.zm_bucket_lu .even

theorem fup_launch_receiver (side : Fin 4) (parity : Bool)
    (t : PhysicalTile 3 String) (e : Direction 3)
    (stock : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (positive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Passes.Cbp.FupLaunch.launchTile side parity) t e)
    (not_input : e ≠ Tile.Construction.Family.SelectKeyedRoute.zm) :
    e = Tile.Construction.Family.SelectKeyedRoute.zp ∧
      t = Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile side
        (Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt
            (if parity then 0 else 433)) := by
  rcases Tile.Construction.Passes.Cbp.FupLaunch.launch_positive_contact side parity t e stock
      positive with
    hin | ⟨k, hk, _, ht, he⟩
  · exact False.elim (not_input hin.1)
  have he' : e = Tile.Construction.Family.SelectKeyedRoute.zp := by
    rw [Tile.Construction.Passes.Cbp.FupLaunch.R_zm] at he
    have hh := congrArg Direction.opposite he
    simpa only
        [Direction.opposite_opposite, show Tile.Construction.Passes.Cbp.FupLaunch.zm.opposite =
        Tile.Construction.Family.SelectKeyedRoute.zp from by decide] using hh
  refine ⟨he', ?_⟩
  obtain ⟨label, hp, hc⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  rw [he', Tile.Construction.Passes.Cbp.FupLaunch.launchTile_zp] at hp
  have hl := Option.some.inj hp
  rw [he', ht, ← hl, show Tile.Construction.Family.SelectKeyedRoute.zp.opposite =
      Tile.Construction.Family.SelectKeyedRoute.zm from by decide,
      Tile.Construction.Passes.Fup.Contact.fupTile_apply,
    Tile.Construction.Passes.Fup.Contact.R_symm_zm] at hc
  obtain ⟨a, ha, hb⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨c, hrow, hname⟩ := Option.map_eq_some_iff.mp ha
  rw [Tile.Construction.Passes.Cbp.FupLaunch.launchSpell_eq,
      Tile.Construction.Passes.Fup.Contact.cbpFrame_eq] at hb
  rw [← hname] at hb
  have hlabel : c = Tile.Construction.Passes.Cbp.FupLaunch.launchCode parity :=
    (Tile.Construction.Passes.Fup.Contact.fupLabel_inj side side _ _ hb).2
  rw [hlabel] at hrow
  have hklen : k < Tile.Construction.Passes.Fup.PieceGenerated.tileRows.length := by
    rw [Tile.Construction.Passes.Fup.PieceGenerated.tileRows_length]
    change k < 7886
    omega
  have hsame : Tile.Construction.Passes.Fup.Check.rowTile k =
      Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt k := by
    rw [Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt_eq_get k hklen]
    unfold Tile.Construction.Passes.Fup.Check.rowTile
    rw [Tile.Construction.Passes.Fup.Contact.nth_eq _ k _ hklen]
  rw [hsame] at hrow
  have hmem : Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt k ∈
      Tile.Construction.Passes.Fup.PieceGenerated.portFiber
        (Tile.Construction.Family.SelectKeyedRoute.zm, some
            (Tile.Construction.Passes.Cbp.FupLaunch.launchCode parity)) := by
    rw [← Tile.Construction.Passes.Fup.PieceGenerated.portIndex_lookup,
      PortIndex.mem_lookup_iff Tile.Construction.Passes.Fup.PieceGenerated.portIndex
          Tile.Construction.Passes.Fup.PieceGenerated.tileSet
          Tile.Construction.Passes.Fup.PieceGenerated.portIndex_check]
    exact ⟨Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt_mem k
        (by change k < 7886; omega), hrow⟩
  change Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt k ∈
    ((indexBucket (Tile.Construction.Passes.Fup.PieceGenerated.directionRows
        Tile.Construction.Family.SelectKeyedRoute.zm)
      (Tile.Construction.Passes.Fup.PieceGenerated.faceCode
          (some (Tile.Construction.Passes.Cbp.FupLaunch.launchCode parity)))).toList.map
        Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt).toFinset at hmem
  have hdirs : Tile.Construction.Passes.Fup.PieceGenerated.directionRows
      Tile.Construction.Family.SelectKeyedRoute.zm =
      Tile.Construction.Passes.Fup.PieceGenerated.portZmRows := by
    simp only [Tile.Construction.Passes.Fup.PieceGenerated.directionRows_eq,
        Tile.Construction.Passes.Fup.PieceGenerated.portZmRows,
      Tile.Construction.Passes.Fup.PieceGenerated.zm, Tile.Construction.Family.SelectKeyedRoute.zm]
  rw [hdirs, fup_launch_bucket] at hmem
  have htile : Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt k =
      Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt (if parity then 0 else 433) := by
    simpa using hmem
  rw [ht]
  change Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile side
      (Tile.Construction.Passes.Fup.Check.rowTile k) = _
  rw [hsame, htile]

theorem phase_output_fup (root : Root) (ph : Fin (root.content.n+1))
    (final : ph.val = root.content.n)
    (ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) : ex.output = (root.fupWord 0).bits := by
  have hout : ex.output = (Tile.Construction.Transport.TrunkTraces.phaseExit root ph).output := by
    change ex.trace.writtenPrefix ++ [ex.trace.row.bp] =
      (Tile.Construction.Transport.TrunkTraces.phaseExit root ph).trace.writtenPrefix ++
        [(Tile.Construction.Transport.TrunkTraces.phaseExit root ph).trace.row.bp]
    rw [phase_prefix root ph ex.column ex.trace,
      Tile.Construction.Align.PaceDeterminism.exit_row root ph ex,
      Tile.Construction.Align.PaceDeterminism.exit_column root ph ex,
      Tile.Construction.Transport.TrunkTraces.phaseExit_trace]
  exact hout.trans (Tile.Construction.Transport.TrunkTraces.phaseExit_output_fup root ph final)

/-- The complete first source move, before any birth contact is inspected. -/
theorem fup_entry (root : Root) (ref parent : EntryRef) :
    ∃ (col : Fin (root.fupWord 0).bits.length) (a : Occurrence),
      col.val = 0 ∧ a.ref = ref ∧ a.parent = parent ∧
      a.source = .fupStation root 0 col ∧ a.index.val = 0 ∧ a.choice = none ∧
      (a.position,a.tile) =
        ((root.fupFrame 0).place (Tile.Checker.TreeStock.pos (-1) 1 1),
          Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile root.side
            (Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt
                (if root.fupParity 0 then 433 else 0))) ∧
      a.predecessorPosition = (root.fupFrame 0).place (Tile.Checker.TreeStock.pos (-1) 1 0) ∧
      a.inputFace = Tile.Construction.Family.SelectKeyedRoute.zm := by
  have hpos : 0 < (root.fupWord 0).bits.length :=
    Tile.Construction.Transport.TrunkTraces.phaseWord_pos root (root.content.n+1)
  let col : Fin (root.fupWord 0).bits.length := ⟨0,hpos⟩
  have hb : (root.fupWord 0).bits[0]'hpos = true := by rfl
  obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp
    (Tile.Construction.Return.KeyedReturnLinks.fup_first (root.fupParity 0))
  have hlist : (SourcePiece.fupStation root 0 col).moves =
      (Tile.Checker.TreeStock.pos (-1) 1 1,
        Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile root.side
          (Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt
              (if root.fupParity 0 then 433 else 0))) ::
        (Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves root.side 0 rest) := by
    simp only [SourcePiece.moves, show col.val = 0 from rfl,
      Tile.Construction.Return.KeyedReturnLinks.stationOrigin_zero]
    rw [hb,hrest]
    have hz : Position.translate (0 : Position 3)
        (Tile.Construction.Passes.Fup.PieceGenerated.cellPos ((-1),1,1)) =
            Tile.Checker.TreeStock.pos (-1) 1 1 := by
      funext axis
      fin_cases axis <;> norm_num
                          [Position.translate,Tile.Construction.Passes.Fup.PieceGenerated.cellPos,
          Tile.Construction.Passes.Fup.PieceGenerated.pos,Tile.Checker.TreeStock.pos]
    change (Position.translate 0 (Tile.Construction.Passes.Fup.PieceGenerated.cellPos ((-1),1,1)),
        _) ::
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves root.side 0 rest = _
    rw [hz]
    rfl
  have hlen : 0 < (SourcePiece.fupStation root 0 col).moves.length := by
      rw [hlist]; exact Nat.zero_lt_succ _
  let a : Occurrence := ⟨ref,parent,.fupStation root 0 col,⟨0,hlen⟩,none,rfl⟩
  have hm : a.localMove =
      (Tile.Checker.TreeStock.pos (-1) 1 1,
        Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile root.side
          (Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt
              (if root.fupParity 0 then 433 else 0))) := by
    change (SourcePiece.fupStation root 0 col).moves[0]'hlen = _
    rw [List.getElem_eq_iff, hlist]
    rfl
  have hpred : a.predecessorLocal = Tile.Checker.TreeStock.pos (-1) 1 0 := by
    change Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin _ _ 0) _ =
        _
    rw [Tile.Construction.Return.KeyedReturnLinks.stationOrigin_zero]
    exact zero_add _
  refine ⟨col,a,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · change ((root.fupFrame 0).place a.localMove.1,a.localMove.2) = _
    rw [hm]
  · change (root.fupFrame 0).place a.predecessorLocal = _
    rw [hpred]
  · change (root.fupFrame 0).direction (Tile.Construction.Select.Select.routeDirection a.localMove.1
      a.predecessorLocal) = _
    rw [hm,hpred]
    change (root.fupFrame 0).direction Tile.Construction.Family.SelectKeyedRoute.zm = _
    have hv : ∀ j : Fin 4, turnJ j Tile.Construction.Family.SelectKeyedRoute.zm =
        Tile.Construction.Family.SelectKeyedRoute.zm := by decide
    exact hv _

theorem fup_frame_place (root : Root) (ph : Fin (root.content.n+1))
    (final : ph.val = root.content.n) (q : Position 3) :
    (root.fupFrame 0).place q = (root.phaseFrame ph.val).place
      (Position.translate (Tile.Checker.TreeStock.pos 0 17 0) q) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fupFrame,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fupFirstFrame,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseFrame,
    Tile.Construction.Return.KeyedReturnLinks.shift_place]
  congr 1
  funext axis
  fin_cases axis <;>
    simp [Position.translate, Tile.Checker.TreeStock.pos, Tile.Construction.Passes.Fup.Stage.ofsAt,
        final, Matrix.vecHead, Matrix.vecTail] <;> omega

/-- The terminal dispatch phase produces the actual first FUP full node.
The matching word, flipped parity, tile and occupied input are all derived. -/
theorem raw_dispatch_fup_node (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence)
    (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : ex.key = root.phaseKey ph.val)
    (source : d.source = .cbpReturn root ph ex key)
    (last : d.index.val+1 = d.source.moves.length) (final : ph.val = root.content.n) :
    ∃ a : Occurrence, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceSuccessor d a ∧
      a.ref = .birth (history.rank c) ∧ a.parent = d.ref ∧ a.choice = none ∧
      ((history.placement c).position,(history.placement c).tile) = (a.position,a.tile) := by
  obtain ⟨col,a,hcol,href,hparent,hsrc,hi,hnone,hnode,hpred,hinput⟩ :=
    fup_entry root (.birth (history.rank c)) d.ref
  have hkey : ex.key = .fup := by
    rw [key]
    have hh := root.chosen.isLt
    simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseKey,final]
    split_ifs <;> first | rfl | omega
  have old := return_endpoint root ph ex key d source last
  have htile : d.tile = Tile.Construction.Passes.Cbp.FupLaunch.launchTile root.side
      (root.phaseParity ph.val) := by
    rw [old.2.1,hkey]
    rfl
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc p hp hpar
  rw [hs] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position = nbr d.position e at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw d.tile
      (history.placement c).tile e at positive
  have inputBack : nbr d.position Tile.Construction.Family.SelectKeyedRoute.zm =
      d.predecessorPosition := by
    rw [old.1,old.2.2]
    have hd : turnJ (root.phaseFrame ph.val).turn Tile.Construction.Family.SelectKeyedRoute.zm =
        Tile.Construction.Family.SelectKeyedRoute.zm := by
      have hh : ∀ j : Fin 4, turnJ j Tile.Construction.Family.SelectKeyedRoute.zm =
          Tile.Construction.Family.SelectKeyedRoute.zm := by decide
      exact hh _
    rw [← hd,place_nbr]
    congr 1
    funext axis
    fin_cases axis <;> rfl
  have notin : e ≠ Tile.Construction.Family.SelectKeyedRoute.zm := by
    intro he
    apply fresh
    rw [position,he,inputBack]
    exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
        (AuthSource.dispatch d : AuthSource code hcode hseed)
  have poslaunch := positive
  rw [htile] at poslaunch
  obtain ⟨he,ht⟩ := fup_launch_receiver root.side (root.phaseParity ph.val)
    (history.placement c).tile e stock poslaunch notin
  have hparity : (if root.phaseParity ph.val then 0 else 433) =
      (if root.fupParity 0 then 433 else 0) := by
    rw [Tile.Construction.Return.KeyedReturnLinks.fupParity_zero,← congrArg root.phaseParity final]
    cases root.phaseParity ph.val <;> rfl
  rw [hparity] at ht
  have hapos : a.position = (root.phaseFrame ph.val).place
      (Tile.Checker.TreeStock.pos (-1) 18 1) := by
    have hh : a.position = (root.fupFrame 0).place (Tile.Checker.TreeStock.pos (-1) 1 1) :=
        congrArg Prod.fst hnode
    rw [hh,fup_frame_place root ph final]
    congr 1
    funext axis
    fin_cases axis <;> norm_num [Position.translate,Tile.Checker.TreeStock.pos]
  have hapred : a.predecessorPosition = d.position := by
    rw [hpred,fup_frame_place root ph final,old.1]
    congr 1
    funext axis
    fin_cases axis <;> norm_num [Position.translate,Tile.Checker.TreeStock.pos]
  have actualPosition : (history.placement c).position = a.position := by
    rw [position,he,old.1,hapos]
    have hd : turnJ (root.phaseFrame ph.val).turn Tile.Construction.Family.SelectKeyedRoute.zp =
        Tile.Construction.Family.SelectKeyedRoute.zp := by
      have hh : ∀ j : Fin 4, turnJ j Tile.Construction.Family.SelectKeyedRoute.zp =
          Tile.Construction.Family.SelectKeyedRoute.zp := by decide
      exact hh _
    rw [← hd,place_nbr]
    congr 1
    funext axis
    fin_cases axis <;> rfl
  have actualTile : (history.placement c).tile = a.tile := ht.trans (congrArg Prod.snd hnode).symm
  have hadj : nbr a.position a.inputFace = d.position := by
    rw [hinput,hapos,old.1]
    have hd : turnJ (root.phaseFrame ph.val).turn Tile.Construction.Family.SelectKeyedRoute.zm =
        Tile.Construction.Family.SelectKeyedRoute.zm := by
      have hh : ∀ j : Fin 4, turnJ j Tile.Construction.Family.SelectKeyedRoute.zm =
          Tile.Construction.Family.SelectKeyedRoute.zm := by decide
      exact hh _
    rw [← hd,place_nbr]
    congr 1
    funext axis
    fin_cases axis <;> rfl
  obtain ⟨g,hpface,hcface⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  change d.tile e = some g at hpface
  change (history.placement c).tile e.opposite = some g at hcface
  have hsucc : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceSuccessor d a := by
    refine ⟨?_,hparent,hapred.symm,hadj,g,?_,?_⟩
    · apply Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceGraph.join d a
      · rw [source,hsrc]
        exact .cbpFup root ph final ex key (phase_output_fup root ph final ex) col hcol
      · exact last
      · exact hi
      · rw [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.JoinChoice,source,hsrc]
        exact hnone
    · rw [hinput,← actualTile]
      simpa only [he, show Tile.Construction.Family.SelectKeyedRoute.zp.opposite =
          Tile.Construction.Family.SelectKeyedRoute.zm from by decide] using hcface
    · rw [hinput]
      simpa only [he, show Tile.Construction.Family.SelectKeyedRoute.zm.opposite =
          Tile.Construction.Family.SelectKeyedRoute.zp from by decide] using hpface
  exact ⟨a,hsucc,href,hparent,hnone,Prod.ext actualPosition actualTile⟩

theorem raw_dispatch_fup_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : ex.key = root.phaseKey ph.val)
    (source : d.source = .cbpReturn root ph ex key)
    (last : d.index.val+1 = d.source.moves.length) (final : ph.val = root.content.n) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨a,succ,href,hparent,hnone,node⟩ :=
    raw_dispatch_fup_node T c hc p hp hpar d hs root ph ex key source last final
  have hdref := (prevOf T c hc p hp).choice_bound
  rw [hs] at hdref
  refine admit_birth raw c p hp (prevOf T c hc) hpar (.dispatch a) node.symm
    (dispatch_none_bound a c href hnone) trivial ?_ ?_ ?_
  · change a.parent = .birth (history.rank p)
    exact hparent.trans hdref.1
  · rw [hs]
    exact AuthSourceEdge.dispatch d a succ
  · intro d' h'
    cases h'
    exact Tile.Construction.Tower.BirthStep.dispatch_root T hc p hp d a hs succ


/-! ## The remaining even-to-odd phase boundary and total CBP cases -/

/-- The two actual head-50 faces, with arbitrary original key and parity.
Only the direction permutation and original source constructor are used. -/
theorem head50_noninput (side : Fin 4) (odd : Bool) (key : Key)
    (e : Direction 3) (label : String)
    (face : Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
      (GlueLift.liftTile (spell side odd key) (sourceFaces (.head 50))) e = some label)
    (not_input : e ≠ Tile.Construction.Family.SelectKeyedRoute.zm) :
    e = Tile.Construction.Family.SelectKeyedRoute.zp ∧
      label =
          Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side)
        (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd key) := by
  let perm : Direction 3 ≃ Direction 3 :=
    Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side).val)
  let d := perm.symm e
  have he : Tile.Construction.Labels.SelExhaustion.σk side d = e := by
    change perm (perm.symm e) = e
    exact Equiv.apply_symm_apply perm e
  have hf : Tile.Construction.Orientation.SelectKeyedFibre.renderKeyed side ⟨odd,key,.head 50⟩
      (Tile.Construction.Labels.SelExhaustion.σk side d) = some label := by
    rw [he]
    exact face
  obtain ⟨port,hport,hlabel⟩ :=
    Tile.Construction.Orientation.SelectKeyedContact.rendered_face_some side ⟨odd,key,.head 50⟩ d
        label hf
  change sourceFaces (.head 50) d = some port at hport
  rw [Tile.Construction.Orientation.SelectKeyedLaunch.last_source_faces] at hport
  rcases Tile.Construction.Family.SelectKeyedRoute.serial_elim
    (Tile.Construction.Family.SelectKeyedRoute.zm,.headEdge 49)
    (Tile.Construction.Family.SelectKeyedRoute.zp,.launch) d port hport with
      ⟨hd,hp⟩ | ⟨hd,hp⟩
  · have hz : Tile.Construction.Labels.SelExhaustion.σk side
      Tile.Construction.Family.SelectKeyedRoute.zm =
        Tile.Construction.Family.SelectKeyedRoute.zm := by fin_cases side <;> rfl
    exact False.elim (not_input (he.symm.trans ((congrArg
        (Tile.Construction.Labels.SelExhaustion.σk side) hd).trans hz)))
  · have hz : Tile.Construction.Labels.SelExhaustion.σk side
      Tile.Construction.Family.SelectKeyedRoute.zp =
        Tile.Construction.Family.SelectKeyedRoute.zp := by fin_cases side <;> rfl
    refine ⟨he.symm.trans ((congrArg (Tile.Construction.Labels.SelExhaustion.σk side) hd).trans hz),
        ?_⟩
    rw [hp] at hlabel
    exact hlabel.symm

/-- Both genuine odd LU controls follow directly from the original phase
start definition, rather than reconstructing metadata from labels. -/
theorem next_phase_start (root : Root) (ph next : Fin (root.content.n+1))
    (step : next.val = ph.val+1) :
    root.phaseStart next.val = if ph.val+1 ≤ root.chosen.val then 0 else 2 := by
  change ((Tile.Construction.Align.Chain.sideTable root.side (root.phaseParity next.val)).phaseStart
    root.chosen.val next.val).val = _
  unfold Tile.Construction.Select.Select.BFTable.phaseStart
  rw [step]
  split_ifs with h
  · exact (Tile.Construction.Return.KeyedReturnLinks.launch_data root.side
      (root.phaseParity (ph.val+1))).2.1
  · exact (Tile.Construction.Return.KeyedReturnLinks.launch_data root.side
      (root.phaseParity (ph.val+1))).2.2

theorem raw_dispatch_even_phase_node (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence)
    (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : ex.key = root.phaseKey ph.val)
    (source : d.source = .cbpReturn root ph ex key)
    (last : d.index.val+1 = d.source.moves.length)
    (even : root.phaseParity ph.val = false) (nonfinal : ph.val < root.content.n) :
    ∃ a : Occurrence, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceSuccessor d a ∧
      a.ref = .birth (history.rank c) ∧ a.parent = d.ref ∧ a.choice = none ∧
      ((history.placement c).position,(history.placement c).tile) = (a.position,a.tile) := by
  let next : Fin (root.content.n+1) := ⟨ph.val+1,by omega⟩
  have step : next.val = ph.val+1 := rfl
  have newodd : root.phaseParity next.val = true := by
    rw [step]
    change Bool.not (root.phaseParity ph.val) = true
    rw [even]
    rfl
  obtain ⟨col,a,succ,href,hparent,hasrc,hi,hnone,hanode⟩ :=
    phase_successor root ph next step ex key d source last (.birth (history.rank c))
  have old := return_endpoint root ph ex key d source last
  let actualKey : Key := ex.key
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc p hp hpar
  rw [hs] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position = nbr d.position e at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw d.tile
      (history.placement c).tile e at positive
  have inputBack : nbr d.position Tile.Construction.Family.SelectKeyedRoute.zm =
      d.predecessorPosition := by
    rw [old.1,old.2.2]
    have hd : turnJ (root.phaseFrame ph.val).turn Tile.Construction.Family.SelectKeyedRoute.zm =
        Tile.Construction.Family.SelectKeyedRoute.zm := by
      have hh : ∀ j : Fin 4, turnJ j Tile.Construction.Family.SelectKeyedRoute.zm =
          Tile.Construction.Family.SelectKeyedRoute.zm := by decide
      exact hh _
    rw [← hd,place_nbr]
    congr 1
    funext axis
    fin_cases axis <;> rfl
  have notin : e ≠ Tile.Construction.Family.SelectKeyedRoute.zm := by
    intro he
    apply fresh
    rw [position,he,inputBack]
    exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
        (AuthSource.dispatch d : AuthSource code hcode hseed)
  obtain ⟨label,parentFace,childFace⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _
      _ positive
  change d.tile e = some label at parentFace
  rw [old.2.1] at parentFace
  change Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      root.side)
    (GlueLift.liftTile (spell root.side (root.phaseParity ph.val) actualKey)
        (sourceFaces (.head 50))) e = some label at parentFace
  rw [even] at parentFace
  obtain ⟨hout,hlabel⟩ := head50_noninput root.side false actualKey e label parentFace notin
  change (history.placement c).tile e.opposite = some label at childFace
  have received : (history.placement c).tile Tile.Construction.Family.SelectKeyedRoute.zm =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          root.side)
        (Tile.Construction.Family.SelectKeyedRoute.launchSpell root.side false actualKey)) := by
    simpa only [hout,hlabel,show Tile.Construction.Family.SelectKeyedRoute.zp.opposite =
      Tile.Construction.Family.SelectKeyedRoute.zm from by decide] using childFace
  have hwhole : (history.placement c).tile =
      Tile.Construction.Select.SeamReification.cbpHeader root.side true
          (root.phaseStart next.val) := by
    rw [next_phase_start root ph next step]
    by_cases ha : ph.val+1 ≤ root.chosen.val
    · rw [if_pos ha]
      have hk : actualKey = .align := by
        change ex.key = _
        rw [key]
        simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseKey,if_pos ha]
      rw [hk] at received
      exact Tile.Construction.Odd.AlignInventory.star_odd_align_header root.side _ stock received
    · rw [if_neg ha]
      have hn : ph.val+1 ≤ root.content.n := by omega
      have hk : actualKey = .pace := by
        change ex.key = _
        rw [key]
        simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseKey,if_neg ha,
            if_pos hn]
      rw [hk] at received
      exact Tile.Construction.Odd.AlignInventory.star_odd_pace_header root.side _ stock received
  have childPosition : (history.placement c).position =
      (root.phaseFrame next.val).place (Tile.Checker.TreeStock.pos (-1) 1 1) := by
    rw [position,hout,old.1]
    have hd : turnJ (root.phaseFrame ph.val).turn Tile.Construction.Family.SelectKeyedRoute.zp =
        Tile.Construction.Family.SelectKeyedRoute.zp := by
      have hh : ∀ j : Fin 4, turnJ j Tile.Construction.Family.SelectKeyedRoute.zp =
          Tile.Construction.Family.SelectKeyedRoute.zp := by decide
      exact hh _
    rw [← hd,place_nbr]
    have hstep : nbr (Tile.Checker.TreeStock.pos (-1) 18 0)
        Tile.Construction.Family.SelectKeyedRoute.zp = Tile.Checker.TreeStock.pos (-1) 18 1 := by
      funext axis
      fin_cases axis <;> rfl
    rw [hstep]
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseFrame
    rw [Tile.Construction.Return.KeyedReturnLinks.shift_place,
        Tile.Construction.Return.KeyedReturnLinks.shift_place]
    congr 1
    funext axis
    fin_cases axis <;> simp [Position.translate,Tile.Checker.TreeStock.pos,step] <;> omega
  refine ⟨a,succ,href,hparent,hnone,?_⟩
  rw [hanode,newodd]
  exact Prod.ext childPosition hwhole

theorem raw_dispatch_even_phase_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : ex.key = root.phaseKey ph.val)
    (source : d.source = .cbpReturn root ph ex key)
    (last : d.index.val+1 = d.source.moves.length)
    (even : root.phaseParity ph.val = false) (nonfinal : ph.val < root.content.n) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨a,succ,href,hparent,hnone,node⟩ :=
    raw_dispatch_even_phase_node T c hc p hp hpar d hs root ph ex key source last even nonfinal
  have hdref := (prevOf T c hc p hp).choice_bound
  rw [hs] at hdref
  refine admit_birth raw c p hp (prevOf T c hc) hpar (.dispatch a) node.symm
    (dispatch_none_bound a c href hnone) trivial ?_ ?_ ?_
  · change a.parent = .birth (history.rank p)
    exact hparent.trans hdref.1
  · rw [hs]
    exact AuthSourceEdge.dispatch d a succ
  · intro d' h'
    cases h'
    exact Tile.Construction.Tower.BirthStep.dispatch_root T hc p hp d a hs succ

/-- Total original CBP extra/return parent coverage, including both
parities of nonfinal phase boundaries and the actual final FUP launch. -/
theorem raw_dispatch_cbp_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : ex.key = root.phaseKey ph.val)
    (source : d.source = .cbpExtra root ph ex key ∨ d.source = .cbpReturn root ph ex key) :
    Admitted raw c (prevOf T c hc) := by
  rcases source with extra | body
  · exact raw_dispatch_return_admitted raw T c hc p hp hpar d hs root ph ex key (Or.inl extra)
  · by_cases nonlast : d.index.val+1 < d.source.moves.length
    · exact raw_dispatch_return_admitted raw T c hc p hp hpar d hs root ph ex key
        (Or.inr ⟨body,nonlast⟩)
    · have last : d.index.val+1 = d.source.moves.length := by have := d.index.isLt; omega
      by_cases nonfinal : ph.val < root.content.n
      · cases parity : root.phaseParity ph.val with
        | false => exact raw_dispatch_even_phase_admitted raw T c hc p hp hpar d hs root ph ex key
                    body last parity nonfinal
        | true => exact raw_dispatch_phase_admitted raw T c hc p hp hpar d hs root ph ex key body
                    last parity nonfinal
      · have final : ph.val = root.content.n := by have := ph.isLt; omega
        exact raw_dispatch_fup_admitted raw T c hc p hp hpar d hs root ph ex key body last final

end

end Tile.Construction.Dispatch.ReturnRegistration

#print axioms Tile.Construction.Dispatch.ReturnRegistration.succ_geometry
#print axioms Tile.Construction.Dispatch.ReturnRegistration.dispatch_return_node
#print axioms Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_return_admitted

#check Tile.Construction.Dispatch.ReturnRegistration.phase_output
#print axioms Tile.Construction.Dispatch.ReturnRegistration.phase_output
#check Tile.Construction.Dispatch.ReturnRegistration.odd_launch_header
#print axioms Tile.Construction.Dispatch.ReturnRegistration.odd_launch_header

#check Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_phase_node
#check Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_phase_admitted
#print axioms Tile.Construction.Dispatch.ReturnRegistration.phase_entry
#print axioms Tile.Construction.Dispatch.ReturnRegistration.phase_successor
#print axioms Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_phase_node
#print axioms Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_phase_admitted

#check @Tile.Construction.Dispatch.ReturnRegistration.fup_launch_receiver
#print axioms Tile.Construction.Dispatch.ReturnRegistration.fup_launch_receiver

#check @Tile.Construction.Dispatch.ReturnRegistration.phase_output_fup
#print axioms Tile.Construction.Dispatch.ReturnRegistration.phase_output_fup

#check @Tile.Construction.Dispatch.ReturnRegistration.fup_entry
#print axioms Tile.Construction.Dispatch.ReturnRegistration.fup_entry

#check @Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_fup_node
#print axioms Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_fup_node

#check @Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_fup_admitted
#print axioms Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_fup_admitted

#check @Tile.Construction.Dispatch.ReturnRegistration.head50_noninput
#print axioms Tile.Construction.Dispatch.ReturnRegistration.head50_noninput

#check @Tile.Construction.Dispatch.ReturnRegistration.next_phase_start
#print axioms Tile.Construction.Dispatch.ReturnRegistration.next_phase_start

#check @Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_even_phase_node
#print axioms Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_even_phase_node

#check @Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_even_phase_admitted
#print axioms Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_even_phase_admitted

#check @Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_cbp_admitted
#print axioms Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_cbp_admitted
