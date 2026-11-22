/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.DeliveryPrefixParents
import Tile.Construction.Arm.Parents
import Tile.Construction.Intake.ProductiveOut
import Tile.Construction.Return.KeyedReturnLinks
import Tile.Construction.Passes.Fan.Links
import Tile.Construction.Passes.Fan.OutGateString

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.TrunkArmSeam
noncomputable section
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Checker.TreeStock (pos zm zp)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0
open Tile.Construction.Passes.Out.OutgoingSource
  (WordVersion NativeFrame cbpData cbpStationOrigin OutExit)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)
open Tile.Construction.Intake.DeliveryLinks (Move SLink)
open Tile.Construction.Intake.DeliveryMoves (pieceMoves trunkMoves delivery)
open Tile.Construction.Passes.Fup.Links (Seam)

/-- The real FAN gate is the last element of the exact FAN and trunk lists. -/
private theorem trunk_last_gate (root : Root) (bay : Fin 3) :
    (trunkMoves root bay).getLast? =
      some (root.fanFrame.place (pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ bay)),
        Tile.Construction.Passes.Fan.OutGateString.installedGate root.side root.fanParity bay) := by
  have hg :
      (pieceMoves (.fanGate root (Tile.Construction.Transport.BayWord.fanFinalState_done root)
          bay)).getLast? =
        some (root.fanFrame.place
          (pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ bay)),
          Tile.Construction.Passes.Fan.OutGateString.installedGate root.side root.fanParity
              bay) := by
    rfl
  unfold trunkMoves Tile.Construction.Intake.DeliveryMoves.fanMoves
  simp only [List.getLast?_append, hg, Option.some_or]

private theorem delivery_last_gate
    {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1}
    {G : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
    {alpha : (code.system hcode).State}
    {cert : LineageCertificate code hcode hseed G alpha}
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3) :
    (delivery sel bay).getLast? =
      some (sel.root.fanFrame.place
        (pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ bay)),
        Tile.Construction.Passes.Fan.OutGateString.installedGate sel.root.side sel.root.fanParity
            bay) := by
  unfold delivery
  rw [List.getLast?_append, trunk_last_gate]
  rfl

/-- A first nonempty block determines the head of an exact flatMap. -/
private theorem flat_head {α β : Type} (L : List α) (F : α → List β)
    {x : α} {y : β}
    (hx : L.head? = some x) (hy : (F x).head? = some y) :
    (L.flatMap F).head? = some y := by
  cases L with
  | nil => simp at hx
  | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hx
      subst a
      simp only [List.flatMap_cons]
      rw [List.head?_append,hy]
      rfl

private theorem bay_bits_pos (root : Root) (bay : Fin 3)
    (fork : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) :
    0 < (root.bayWord bay fork).bits.length := by
  rw [Tile.Construction.Transport.BayWord.bayWord_bits]
  simp

/-- An empty original input path leaves its source state unchanged. -/
private theorem nil_path_state {D : Tile.Construction.Select.Select.Data} {s t : Nat}
    {out : List Bool} (hp : Tile.Construction.Select.PrefixEffect.OutputPath D s [] out t) :
    t=s := by
  cases hp
  rfl

/-- Empty OUT prefix: the real source's current state is exactly H.out=1. -/
private theorem first_out_row_s
    (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (hL : 0 < w.bits.length) :
    (Tile.Construction.Arm.Passes.outTrace ex (⟨0,hL⟩ : Fin w.bits.length)).row.s = 1 := by
  let c : Fin w.bits.length := ⟨0,hL⟩
  let tr := Tile.Construction.Arm.Passes.outTrace ex c
  have hp : Tile.Construction.Select.PrefixEffect.OutputPath (cbpData side odd) 1 []
      tr.writtenPrefix tr.state := by
    simpa [c, tr] using tr.path
  have hs : tr.state = 1 := nil_path_state hp
  exact tr.source_eq.trans hs

/-- The source full LU tile at row-source 1 equals the installed BF LU.
    Even and odd cases use original WF.tile_lu, never a new stock census. -/
private theorem native_lu_eq (side : Fin 4) (odd : Bool)
    (r : Tile.Construction.Select.Select.Row) (hs : r.s = 1) :
    (cbpData side odd).tile (cbpData side odd).luKind r =
      Tile.Construction.Passes.Fan.OutGateString.nativeOutLU side odd := by
  cases odd with
  | false =>
      change (Tile.Construction.Family.Select.evenData side).tile
        (Tile.Construction.Family.Select.evenData side).luKind r =
        (Tile.Construction.Family.Select.evenData side).luTile 1
      rw [(Tile.Construction.Passes.Cbp.StationLinks.even_wf side).tile_lu r, hs]
  | true =>
      change (Tile.Construction.Family.Select.oddData side).elbow.tile
        (Tile.Construction.Family.Select.oddData side).luKind r =
        (Tile.Construction.Family.Select.oddData side).elbow.luTile 1
      rw [Tile.Construction.Passes.Cbp.Elbow.tile_elbow,
          (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).tile_lu r, hs]
      rfl

/-- Complete original BF spelling on the actual first LU; the nesting of
    the source (odd, label) tagging is not discarded. -/
private theorem lu_render_eq (side : Fin 4) (odd : Bool) :
    Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (GlueLift.liftTile
        (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
        (Tile.Construction.Passes.Fan.OutGateString.nativeOutLU side odd)) =
      Tile.Construction.Passes.Fan.OutGateString.installedOutLU side odd := by
  funext e
  simp [Tile.Construction.Passes.Fan.OutGateString.installedOutLU,
    Tile.Construction.Passes.Fan.OutGateString.taggedOutLU, GlueLift.liftTile_apply,
    Option.map_map, Function.comp_def]

/-- Full actual first station move from the actual chosen OutExit trace. -/
private theorem first_out_station_head
    (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (hL : 0 < w.bits.length)
    (f : NativeFrame) :
    (Tile.Construction.Intake.DeliveryMoves.placed f
      ((Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.outStation w side odd
        (⟨0,hL⟩ : Fin w.bits.length)
        (Tile.Construction.Arm.Passes.outTrace ex ⟨0,hL⟩)).moves f.turn)).head? =
      some (f.place (pos (-1) 1 1),
        Tile.Construction.Passes.Fan.OutGateString.installedOutLU side odd) := by
  let tr := Tile.Construction.Arm.Passes.outTrace ex (⟨0,hL⟩ : Fin w.bits.length)
  have hs := first_out_row_s w side odd ex hL
  have hslot := Tile.Construction.Return.KeyedReturnLinks.slots_head side odd tr.row.b tr.row.bp
  have ht := native_lu_eq side odd tr.row hs
  simp only [Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.moves,
    Tile.Construction.Intake.DeliveryMoves.placed, List.head?_map]
  rw [hslot]
  simp only [Option.map_some]
  rw [Tile.Construction.Return.KeyedReturnLinks.origin_zero, ht, lu_render_eq]
  simp [Position.translate,Tile.Construction.Select.Select.pos,pos]

/-- The actual OUT pass's flattened head (all stations, extra, BTERM). -/
private theorem out_pass_head
    (w : WordVersion) (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hex : Nonempty (OutExit w side odd)) (hL : 0 < w.bits.length) :
    ((Tile.Construction.Arm.Passes.passPieces
        (⟨w,.out side odd⟩ : Tile.Construction.Passes.Out.OutgoingSource.RunContext)).flatMap
       (fun P => Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn))).head? =
      some (f.place (pos (-1) 1 1),
        Tile.Construction.Passes.Fan.OutGateString.installedOutLU side odd) := by
  classical
  let ex : OutExit w side odd := Classical.choice hex
  let c : Fin w.bits.length := ⟨0,hL⟩
  let P := Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.outStation w side odd c
    (Tile.Construction.Arm.Passes.outTrace ex c)
  have hfirst : (Tile.Construction.Arm.Passes.outPieces w side odd).head? = some P := by
    unfold Tile.Construction.Arm.Passes.outPieces
    rw [dif_pos hex]
    have hfin := Tile.Construction.Arm.Parents.finRange_head hL
    simp only [List.head?_append, List.head?_map, hfin]
    rfl
  exact flat_head (Tile.Construction.Arm.Passes.outPieces w side odd)
    (fun P => Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn))
    hfirst (first_out_station_head w side odd ex hL f)

/-- The arm fuel is positive for any bay; no future event/liveness axiom. -/
private theorem arm_fuel_pos (root : Root) (bay : Fin 3) :
    0 < Tile.Construction.Arm.Passes.armFuel root.content.n bay := by
  unfold Tile.Construction.Arm.Passes.armFuel
  apply Nat.mul_pos
  · have h := Tile.Construction.Passes.Out.OutgoingLegs.len_ge bay
    omega
  · unfold Tile.Construction.Arm.Passes.passBound
    omega

/-- The first original OUT move is the first of the complete *armMoves*
    regardless of later handoffs; uses exact positive arm fuel. -/
private theorem armMoves_head
    (root : Root) (bay : Fin 3)
    (fork : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hex : Nonempty (OutExit (root.bayWord bay fork)
          root.side (!root.fanParity))) :
    (Tile.Construction.Arm.Passes.armMoves root bay fork).head? =
      some (root.bayFrame bay |>.place (pos (-1) 1 1),
        Tile.Construction.Passes.Fan.OutGateString.installedOutLU root.side (!root.fanParity)) := by
  let w := root.bayWord bay fork
  have hw : 0 < w.bits.length := bay_bits_pos root bay fork
  have hpass := out_pass_head w root.side (!root.fanParity)
    (root.bayFrame bay) hex hw
  obtain ⟨k,hk⟩ : ∃ k : Nat,
      Tile.Construction.Arm.Passes.armFuel root.content.n bay = k+1 :=
    ⟨Tile.Construction.Arm.Passes.armFuel root.content.n bay - 1,
      by have := arm_fuel_pos root bay; omega⟩
  unfold Tile.Construction.Arm.Passes.armMoves Tile.Construction.Arm.Passes.arm
  rw [hk, Tile.Construction.Arm.Passes.armFrom, List.flatMap_append]
  apply Tile.Construction.Passes.Fup.Links.head?_append_of
  simpa only [List.flatMap_map, Function.comp_def,
    Tile.Construction.Arm.Passes.outCtx] using hpass

/-- The original source shift establishes the exact one-step cell
    adjacency. Quarter-turns around z fix the zm direction. -/
private theorem gate_lu_neighbor (root : Root) (bay : Fin 3) :
    Position.translate zm.step
      ((root.bayFrame bay).place (pos (-1) 1 1)) =
      root.fanFrame.place (pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ bay)) := by
  let Z := Tile.Construction.Passes.Fan.Core.bayZ bay
  let v : Position 3 := pos 0 17 Z
  let a : Position 3 := v + pos (-1) 1 1
  have he : Position.translate zm.step a = pos (-1) 18 Z := by
    funext d
    fin_cases d <;>
      simp [a,v,Position.translate, pos, zm,
        Direction.step, AxisSign.coefficient, Pi.single_apply]
  have hz : Tile.Construction.Family.OwnedFrame.turnJ root.fanFrame.turn zm = zm := by
    generalize root.fanFrame.turn = t
    fin_cases t <;> decide
  have hs := Tile.Construction.Intake.DeliveryLinks.place_step root.fanFrame a zm
  rw [hz] at hs
  change Position.translate zm.step
    ((root.fanFrame.shift v).place (pos (-1) 1 1)) = _
  rw [Tile.Construction.Return.KeyedReturnLinks.shift_place]
  exact hs.symm.trans (congrArg root.fanFrame.place he)

/-- Positive one-face contact between the two exact six-face tiles,
    with the FAN → OUT original rotated/translated positions. -/
private theorem native_gate_to_outLU (root : Root) (bay : Fin 3) :
    SLink
      (root.fanFrame.place
        (pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ bay)),
        Tile.Construction.Passes.Fan.OutGateString.installedGate root.side root.fanParity bay)
      ((root.bayFrame bay).place (pos (-1) 1 1),
        Tile.Construction.Passes.Fan.OutGateString.installedOutLU root.side (!root.fanParity)) := by
  let odd := !root.fanParity
  let lab := Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      root.side)
    (Tile.Construction.Family.SelectSpelling.spell root.side (odd, (5,[1])))
  have hr : Tile.Construction.Passes.Fan.OutGateString.installedOutLU root.side odd zm =
      some lab := Tile.Construction.Passes.Fan.OutGateString.installedOutLU_zm_code root.side odd
  have hg : Tile.Construction.Passes.Fan.OutGateString.installedGate root.side root.fanParity bay
      zp =
      some lab := (Tile.Construction.Passes.Fan.OutGateString.gate_out_string_bond
        root.side root.fanParity bay).trans hr
  exact Tile.Construction.Intake.DeliveryLinks.sLink_of_port zm
    (gate_lu_neighbor root bay) lab hr
      (by simpa only [show zm.opposite=zp from by decide] using hg)

/-- Requested PUBLIC CONSUMER on the complete original
    SELECT continuation + dispatch trunk, and complete armMoves. -/
theorem delivery_arm_seam
    {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1}
    {G : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
    {alpha : (code.system hcode).State}
    {cert : LineageCertificate code hcode hseed G alpha}
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3) (fork : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hex : Nonempty (OutExit
      (sel.root.bayWord bay fork) sel.root.side (!sel.root.fanParity))) :
    Seam (delivery sel bay)
      (Tile.Construction.Arm.Passes.armMoves sel.root bay fork) := by
  intro a b ha hb
  rw [delivery_last_gate sel bay] at ha
  rw [armMoves_head sel.root bay fork hex] at hb
  cases ha
  cases hb
  exact native_gate_to_outLU sel.root bay

/-- The productive OUT exit follows from the original requested positive
    target bond, via checked outExit_of_bond: no separate future gate or
    history occurrence is supplied. -/
theorem delivery_arm_seam_of_bond
    {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1}
    {G : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
    {alpha : (code.system hcode).State}
    {cert : LineageCertificate code hcode hseed G alpha}
    (y : Position 2) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
      (Position.translate e.step y) u)
    (bay : Fin 3)
    (hface : Tile.Construction.Model.ServiceInstallLayout.destination
      (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) = y)
    (fork : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (t : TileType 2 (GluePort code.Label))
    (ht : t ∈ (code.system hcode).tileSet)
    (hbond : 0 < bondStrength
      (code.system hcode).glue.interactionLaw t u e) :
    Seam (delivery sel bay)
      (Tile.Construction.Arm.Passes.armMoves sel.root bay fork) := by
  exact delivery_arm_seam sel bay fork
    (Tile.Construction.Intake.ProductiveOut.outExit_of_bond y e sel bay hface fork t ht hbond)

#check @delivery_arm_seam_of_bond
#print axioms delivery_arm_seam
#print axioms delivery_arm_seam_of_bond

end
end Tile.Construction.Passes.Fan.TrunkArmSeam
