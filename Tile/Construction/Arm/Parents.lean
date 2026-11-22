/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.DeliveryPrefixParents
import Tile.Construction.Arm.Passes
import Tile.Construction.Passes.Lift.PaintLiftPass
import Tile.Construction.Passes.Lift.PaintLiftCopy
import Tile.Construction.Travel.J
import Tile.Construction.Passes.Delay.StationParents
import Tile.Construction.Passes.Delay.DepositRepairContacts
import Tile.Construction.Passes.Tdm.TdnParents
import Tile.Construction.Passes.Tdm.StationParents
import Tile.Construction.Arm.Geometry
import Tile.Construction.Passes.Delay.ReturnParents

/-!
# Physical parent links of the original delivery arm

The native whole-pass bond chains are transported through the exact installed
outer tile renderer and native frame. The added next-pass stand-in in a G10
certificate is removed before exposing the emitted source list.
-/
set_option autoImplicit false
namespace Tile.Construction.Arm.Parents
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove SourcePiece WordVersion
    Engine bitRun plainTile)
open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial Linked)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit)
open Tile.Construction.Select.PrefixEffect (OutputPath)
open Tile.Construction.Select.Tail
open Tile.Construction.Intake.DeliveryMoves (placed)
open Tile.Construction.Intake.DeliveryPrefixParents (cbpWord_serial)
noncomputable section

/-- A positive native bond keeps its complete tiles under the installed
outer renderer and the native frame. -/
theorem native_bond_link (f : NativeFrame) {a b : Tile.Construction.Passes.Lift.PaintChain.SMove}
    (h : Tile.Construction.Passes.Lift.PaintChain.Bonds a b) :
    SLink (f.place a.1,plainTile f.turn a.2) (f.place b.1,plainTile f.turn b.2) := by
  obtain ⟨e,hpos,hbond⟩ := h
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (a.2 e) (b.2 e.opposite) at hbond
  obtain ⟨l,ha,hb,-⟩ := (GluePhysics.bond_pos_iff _ _ _).mp hbond
  rw [Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq,
      Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
  refine Tile.Construction.Intake.DeliveryLinks.frame_sLink f a.1 b.1 a.2 b.2 e.opposite ?_ l hb ?_
  · rw [←hpos]
    exact nbr_nbr_opposite _ _
  · rw [Direction.opposite_opposite]
    exact ha

/-- An original whole-pass native chain becomes a serial list of the exact
placed, fully rendered source moves. -/
theorem native_chain_serial (f : NativeFrame) (l :
    List Tile.Construction.Passes.Lift.PaintChain.SMove)
    (h : Tile.Construction.Passes.Lift.PaintChain.BondChain l) :
    Serial (placed f (l.map fun m => (m.1,plainTile f.turn m.2))) := by
  intro i hi
  simp only [placed,List.length_map] at hi
  simp only [placed,List.getElem_map]
  exact native_bond_link f (Tile.Construction.Passes.Lift.PaintChain.bondChain_index l h i hi)

/-- The LIFT source control and the installed literal bit iteration retain
the same final state; positions and parity do not change the control fold. -/
theorem lift_stationRun_state (p : Tile.Construction.Passes.Delay.Control.Parity)
    (bits : List Bool) :
    ∀ (s : Tile.Construction.Passes.Lift.Lft1Control.State) (i : Nat),
      (Tile.Construction.Passes.Lift.Lft1Shear.stationRun p s i bits).2=(bitRun
          (Engine.delta .lift1) s bits).2 := by
  induction bits with
  | nil => intro s i;rfl
  | cons b bs ih =>
    intro s i
    exact ih (Tile.Construction.Passes.Lift.Lft1Control.step s b) (i+1)

/-- Every actual LIFT1 source piece is serial, with its original productive
key and retained word. Its certificate's next-pass stand-in is not emitted. -/
theorem lift1_serial (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 w.bits)=some key)
    (f : NativeFrame) (hw : w.bits ≠ []) :
    Serial (placed f ((SourcePiece.lift1 w p key live).moves f.turn)) := by
  have hk : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Lift.Lft1Shear.stationRun p
          Tile.Construction.Passes.Lift.Lft1Control.initial 0 w.bits).2=some key := by
    rw [lift_stationRun_state]
    exact live
  have hc := Tile.Construction.Passes.Lift.PaintLiftPass.lift1_pass_chain p key w.bits hw hk
  have hraw := Tile.Construction.Passes.Lift.PaintChain.BondChain.of_append_left _ _ hc
  exact native_chain_serial f _ hraw

/-- Every actual COPY source piece is serial on its exact retained word,
including its own final launch; the next-pass stand-in is removed. -/
theorem copy_serial (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (pass : Fin 2) (mode : Bool) (f : NativeFrame) (hw : w.bits ≠ []) :
    Serial (placed f ((SourcePiece.copy w p pass mode).moves f.turn)) := by
  have hc := Tile.Construction.Passes.Lift.PaintLiftCopy.copy_pass_chain p pass mode w.bits hw
  have hraw := Tile.Construction.Passes.Lift.PaintChain.BondChain.of_append_left _ _ hc
  exact native_chain_serial f _ hraw

/-- Every scheduled source word has the protocol's positive word length. -/
theorem at_bits_nonempty {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx : Tile.Construction.Passes.Out.OutgoingSource.RunContext} {frame : NativeFrame}
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ctx frame) :
        ctx.word.bits ≠ [] := by
  intro hz
  have hlen := hA.2.2.1
  have hpos := Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n
  rw [hz] at hlen
  simp only [List.length_nil] at hlen
  omega

/-- The original schedule supplies the nonempty retained COPY word. -/
theorem copy_at_serial {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity) (pass : Fin 2)
        (mode : Bool)
    (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i
        (SourcePiece.copy w p pass mode).context f) :
    Serial (placed f ((SourcePiece.copy w p pass mode).moves f.turn)) :=
  copy_serial w p pass mode f (at_bits_nonempty hA)

/-- Elbowing changes the shapes, while the installed machine's options remain
functional in their written bit. No geometry checker for elbowed data is needed. -/
theorem cbp_optsFun (side : Fin 4) (odd : Bool) :
    (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).OptsFun := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpData
  cases odd with
  | false => exact (Tile.Construction.Passes.Cbp.StationLinks.even_wf side).optsFun_prop
  | true => exact (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).optsFun_prop

/-- Source path uniqueness uses only the unchanged option table. -/
private theorem outputPath_unique_opts {D : Tile.Construction.Select.Select.Data}
    (hfun : D.OptsFun) :
    ∀ {s : Nat} {input out : List Bool} {t : Nat}, OutputPath D s input out t →
      ∀ {out' : List Bool} {t' : Nat}, OutputPath D s input out' t' → out=out' → t=t' := by
  intro s input out t h
  induction h with
  | nil s => intro out' t' h' _;cases h';rfl
  | cons s b bs out t r hr hs hb hk h ih =>
    intro out' t' h' hout
    cases h' with
    | cons _ _ _ out₂ _ r' hr' hs' hb' hk' h₂ =>
      have hbp : r'.bp=r.bp := ((List.cons.inj hout).1).symm
      have heq := Tile.Construction.Select.Select.Data.row_eq_of_opts _ hfun r r' hr hr'
        (hs'.trans hs.symm) (hb'.trans hb.symm) hbp
      subst heq
      exact ih h₂ (List.cons.inj hout).2

/-- Consecutive reconstructed OUT columns agree on the next source state,
using only the installed machine's functional options. -/
theorem outTrace_next {w : WordVersion} {side : Fin 4} {odd : Bool}
    (ex : Tile.Construction.Passes.Out.OutgoingSource.OutExit w side odd) (c : Nat)
        (hc : c+1 < w.bits.length) :
    (colTrace (Tile.Construction.Arm.Passes.toCbp ex) (c+1) hc).state=
      (colTrace (Tile.Construction.Arm.Passes.toCbp ex) c (by omega)).row.t := by
  let exit := Tile.Construction.Arm.Passes.toCbp ex
  let tr := colTrace exit c (by omega)
  have hP : OutputPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd) 1
      (w.bits.take c++[w.bits[c]'(by omega)]) (tr.writtenPrefix++[tr.row.bp]) tr.row.t :=
    tr.path.append (.cons tr.state _ [] [] tr.row.t tr.row tr.row_mem tr.source_eq tr.read_eq
      (colTrace_keyed exit c hc) (.nil _))
  rw [←List.take_succ_eq_append_getElem (by omega)] at hP
  have hpre : (colTrace exit (c+1) hc).writtenPrefix=tr.writtenPrefix++[tr.row.bp] := by
    simp only [tr,colTrace_prefix,colTrace_bp]
    rw [←List.take_succ_eq_append_getElem]
  exact (outputPath_unique_opts (cbp_optsFun side odd) hP
    (colTrace exit (c+1) hc).path hpre.symm).symm

private theorem append_get {α : Type} (l : List α) (a : α) (i : Nat) (hi : i=l.length) :
    (l++[a])[i]'(by rw [hi,List.length_append,List.length_singleton];omega)=a := by
  subst i
  induction l with
  | nil => rfl
  | cons b l ih => simpa only [List.length_cons,List.cons_append,List.getElem_cons_succ] using ih

/-- The reconstructed final OUT row is its actual retained exit row. -/
theorem outTrace_last {w : WordVersion} {side : Fin 4} {odd : Bool}
    (ex : Tile.Construction.Passes.Out.OutgoingSource.OutExit w side odd) :
    (Tile.Construction.Arm.Passes.outTrace ex ex.column).row=ex.trace.row := by
  let exit := Tile.Construction.Arm.Passes.toCbp ex
  let tr := Tile.Construction.Arm.Passes.outTrace ex ex.column
  have hlen : ex.trace.writtenPrefix.length=ex.column.val := by
    rw [ex.trace.path.length,List.length_take,Nat.min_eq_left (Nat.le_of_lt ex.column.isLt)]
  have hwp : ex.trace.writtenPrefix=exit.output.take ex.column.val := by
    change ex.trace.writtenPrefix=(ex.trace.writtenPrefix++[ex.trace.row.bp]).take ex.column.val
    rw [List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
  have hst : tr.state=ex.trace.state :=
    outputPath_unique_opts (cbp_optsFun side odd) tr.path ex.trace.path
      ((colTrace_prefix exit ex.column.val ex.column.isLt).trans hwp.symm)
  have hb : ex.trace.row.bp=exit.output[ex.column.val]'(by rw [output_length];exact
                                                              ex.column.isLt) := by
    change ex.trace.row.bp=(ex.trace.writtenPrefix++[ex.trace.row.bp])[ex.column.val]'_
    exact (append_get ex.trace.writtenPrefix ex.trace.row.bp ex.column.val hlen.symm).symm
  apply Tile.Construction.Select.Select.Data.row_eq_of_opts _ (cbp_optsFun side odd) ex.trace.row
      tr.row
    ex.trace.row_mem tr.row_mem
  · rw [tr.source_eq,ex.trace.source_eq,hst]
  · rw [tr.read_eq,ex.trace.read_eq]
  · exact (colTrace_bp exit ex.column.val ex.column.isLt).trans hb.symm

/-- An OUT station's installed source spelling is the same exact station
shape used by the positive column-link producer. -/
theorem outStation_placed (w : WordVersion) (side : Fin 4) (odd : Bool)
    (c : Fin w.bits.length) (trace : Tile.Construction.Passes.Out.OutgoingSource.OutColumn side odd
        w.bits c)
    (f : NativeFrame) :
    placed f ((SourcePiece.outStation w side odd c trace).moves f.turn)=
      Tile.Construction.Passes.Cbp.StationLinks.stationMoves side odd f w.bits.length c.val
          trace.row := by
  simp only [SourcePiece.moves,placed,Tile.Construction.Passes.Cbp.StationLinks.stationMoves,
      List.map_map]
  rfl

/-- OUT's terminal extra uses precisely the retained exit column. -/
theorem outExtra_source (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : Tile.Construction.Passes.Out.OutgoingSource.OutExit w side odd) (turn : Fin 4) :
    (SourcePiece.outExtra w side odd ex).moves turn=(Tile.Construction.Arm.Passes.toCbp
        ex).extraMoves := by
  have hc : ex.column.val=w.bits.length-1 := by have := ex.final;omega
  simp only [SourcePiece.moves,Tile.Construction.Arm.Passes.toCbp,CbpExit.extraMoves,
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq,hc]

/-- The OUT BTERM list is exactly its retained exit's keyed return. -/
theorem bterm_source (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : Tile.Construction.Passes.Out.OutgoingSource.OutExit w side odd) (turn : Fin 4) :
    (SourcePiece.bterm w side odd ex).moves turn=(Tile.Construction.Arm.Passes.toCbp
        ex).returnMoves := rfl

/-- The exact OUT pass list has every consecutive positive parent bond.
Its productive branch uses the very exit chosen by the installed list. -/
theorem outPieces_serial (w : WordVersion) (side : Fin 4) (odd : Bool)
    (f : NativeFrame) (hf : f.turn=Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) :
    Serial ((Tile.Construction.Arm.Passes.outPieces w side odd).flatMap fun p =>
        placed f (p.moves f.turn)) := by
  classical
  unfold Tile.Construction.Arm.Passes.outPieces
  split_ifs with h
  · let ex := Classical.choice h
    have hrows : ∀ c d : Fin w.bits.length,d.val=c.val+1 →
        (Tile.Construction.Arm.Passes.outTrace ex d).row.s=(Tile.Construction.Arm.Passes.outTrace ex
            c).row.t := by
      intro c d hcd
      rw [(Tile.Construction.Arm.Passes.outTrace ex d).source_eq]
      have hbound : c.val+1 < w.bits.length := by have := d.isLt;omega
      have he : d=⟨c.val+1,hbound⟩ := Fin.ext hcd
      have hh := congrArg (fun k : Fin w.bits.length => (Tile.Construction.Arm.Passes.outTrace ex
                                                          k).state) he
      exact hh.trans (outTrace_next ex c.val hbound)
    have hs := cbpWord_serial (Tile.Construction.Arm.Passes.toCbp ex) f hf
      (fun c => (Tile.Construction.Arm.Passes.outTrace ex c).row) hrows (outTrace_last ex)
    simp only [List.flatMap_append,List.flatMap_map,Function.comp_def,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,outStation_placed,outExtra_source,bterm_source]
    simpa only [List.append_assoc] using hs
  · exact Tile.Construction.Intake.DeliveryLinks.serial_nil

namespace Travel
open Tile.Construction.Passes.Lift.PaintChain
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)
open Tile.Construction.Family.SelectKeyedRoute (Port tailStep)
open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove relabel_relabel)

/-- The checked global TRAVEL station route spells to the original station,
with its additional exit witness kept explicit. -/
theorem routeG_source (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State)
    (b final : Bool) :
    (Tile.Construction.Travel.J.routeG p s b final).map
        (relabelMove Tile.Construction.Travel.J.spellG)=
      Tile.Construction.Travel.TrvStation.stationPiece p s b ++
      [(Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Lift.Lift1J.exitCell
          final),
        relabel Tile.Construction.Travel.J.spellG (Tile.Construction.Travel.J.exitTile p s b
            final))] := by
  rw [Tile.Construction.Travel.J.routeG]
  simp only [List.map_append,List.map_map,List.map_singleton]
  congr 1
  rw [Tile.Construction.Travel.J.stationPiece_eqT,←Tile.Construction.Travel.J.entsT_map]
  simp only [List.map_map]
  apply List.map_congr_left
  intro en hen
  simp only [relabelMove,relabel_relabel,Tile.Construction.Travel.J.spellG_comp_tag,
      Function.comp_apply]

/-- The original source station has all of its internal positive bonds.
The checked route's next-LU witness is removed before emission. -/
theorem station_chain (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (b : Bool) :
    BondChain (Tile.Construction.Travel.TrvStation.stationPiece p s b) := by
  have hg := goodRoute_bondChain Tile.Construction.Travel.J.globSys
      (MoveMap.relabel Tile.Construction.Travel.J.spellG)
    (Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC)
        (Tile.Construction.Travel.J.routeG p s b false)
    (Tile.Construction.Travel.J.good_glob Tile.Construction.Travel.J.allShapesT p s b false
        (fun h => by cases h))
  have hm : (Tile.Construction.Travel.J.routeG p s b false).map
      (MoveMap.relabel (G := Tile.Construction.Travel.J.globSys.glue)
          Tile.Construction.Travel.J.spellG).apply=
      (Tile.Construction.Travel.J.routeG p s b false).map
          (relabelMove Tile.Construction.Travel.J.spellG) := rfl
  rw [hm,routeG_source] at hg
  exact BondChain.of_append_left _ _ hg

/-- The actual reset-tail head bonds to the first emitted return-body cell. -/
theorem tail0_bonds (p : Tile.Construction.Travel.J.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) (m : Nat) :
    Bonds
        (Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Out.BtermLiftJ.headCell
        m),
        relabel (Tile.Construction.Travel.J.spellRL p k) Tile.Construction.Travel.J.tail0RL)
      (Tile.Construction.Passes.Out.BtermLiftJ.P ((0,2,1)+Tile.Construction.Passes.Out.BtermLiftJ.sh
          (m+1)),
        relabel (Tile.Construction.Travel.J.portSpell p k)
            (Tile.Construction.Passes.Out.BtermLiftJ.tileOf (.role (.tailRest 0)))) := by
  have hdir : Tile.Construction.Family.SelectKeyedRoute.zp.opposite=zm := by decide
  have hdirT : zp.opposite=zm := by decide
  have hrecv : (Tile.Construction.Passes.Out.BtermLiftJ.tileOf (.role (.tailRest 0))) zm=some
      (Port.tailEdge 0) := by
    simpa [Tile.Construction.Passes.Out.BtermLiftJ.recvR,
        Tile.Construction.Passes.Out.BtermLiftJ.inDir,
        Tile.Construction.Passes.Out.BtermLiftJ.tileOf,tailStep,hdir] using
      (Tile.Construction.Passes.Out.BtermLiftJ.recv_face (Port.tailEdge 0))
  have hp : nbr (Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Out.BtermLiftJ.headCell m)) zp=
      Tile.Construction.Passes.Out.BtermLiftJ.P ((0,2,1)+Tile.Construction.Passes.Out.BtermLiftJ.sh
          (m+1)) := by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.nbr_P]
    simp [Tile.Construction.Passes.Out.BtermLiftJ.mv,Tile.Construction.Passes.Out.BtermLiftJ.dv,
        Tile.Construction.Passes.Out.BtermLiftJ.headCell,Tile.Construction.Passes.Out.BtermLiftJ.sh,
        zp]
  refine ⟨zp,hp,?_⟩
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond
    ((relabel (Tile.Construction.Travel.J.spellRL p k) Tile.Construction.Travel.J.tail0RL) zp)
    ((relabel (Tile.Construction.Travel.J.portSpell p k)
        (Tile.Construction.Passes.Out.BtermLiftJ.tileOf (.role (.tailRest 0)))) zp.opposite)
  apply (GluePhysics.bond_pos_iff Tile.Construction.Platform.TileNumbering.glue _ _).mpr
  refine ⟨Tile.Construction.Travel.J.spellRL p k (.tailE 0),?_,?_,?_⟩
  · have hraw : Tile.Construction.Travel.J.tail0RL zp=some (.tailE 0) := by decide
    simp only [relabel,hraw,Option.map_some]
  · simp [relabel,Tile.Construction.Travel.J.portSpell,Tile.Construction.Travel.J.portRL,hrecv,
      hdirT]
  · exact Tile.Construction.Platform.Platform.glue_positive _

/-- The actual TRAVEL route starts at its real reset-tail head and omits the
reference route's trailing next-pass LU. All original body moves are retained. -/
theorem route_chain (p : Tile.Construction.Travel.J.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) (m : Nat) :
    BondChain (Tile.Construction.Travel.J.trvRoute p k m) := by
  let g : Port → String := Tile.Construction.Travel.J.portSpell p k
  have href := goodRoute_bondChain Tile.Construction.Passes.Out.BtermLiftJ.refSys
      (MoveMap.relabel g)
    (Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Out.BtermLiftJ.headCell m))
        (Tile.Construction.Passes.Out.BtermLiftJ.routeM m)
    (Tile.Construction.Passes.Out.BtermLiftJ.good_route m)
  have hm : (Tile.Construction.Passes.Out.BtermLiftJ.routeM m).map
      (MoveMap.relabel (G := Tile.Construction.Passes.Out.BtermLiftJ.refSys.glue) g).apply=
      (Tile.Construction.Passes.Out.BtermLiftJ.routeM m).map (fun mv => (mv.1,relabel g mv.2)) :=
          rfl
  rw [hm,Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq,List.map_append] at href
  have hbody := BondChain.of_append_left _ _ href
  obtain ⟨suffix,hcons⟩ := Tile.Construction.Return.KeyedReturnLinks.bodyM_cons m
  have hbodyCons : BondChain
      ((Tile.Construction.Passes.Out.BtermLiftJ.P ((0,2,
          1)+Tile.Construction.Passes.Out.BtermLiftJ.sh (m+1)),
          relabel g (Tile.Construction.Passes.Out.BtermLiftJ.tileOf (.role (.tailRest 0))))::
        suffix.map (fun mv => (mv.1,relabel g mv.2))) := by
    simpa only [hcons,List.map_cons,Tile.Construction.Passes.Out.BtermLiftJ.toMove] using hbody
  have hjoined : BondChain
      ((Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Out.BtermLiftJ.headCell
          m),relabel (Tile.Construction.Travel.J.spellRL p k) Tile.Construction.Travel.J.tail0RL)::
        (Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).map
            (fun mv => (mv.1,relabel g mv.2))) := by
    rw [hcons,List.map_cons]
    exact ⟨tail0_bonds p k m,hbodyCons⟩
  have hsource : (Tile.Construction.Travel.J.outRouteRL m).map
      (relabelMove (Tile.Construction.Travel.J.spellRL p k))=
      (Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Out.BtermLiftJ.headCell
          m),relabel (Tile.Construction.Travel.J.spellRL p k) Tile.Construction.Travel.J.tail0RL)::
      (Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).map
          (fun mv => (mv.1,relabel (Tile.Construction.Travel.J.portSpell p k) mv.2)) := by
    clear hjoined hbodyCons hcons suffix hbody href hm g
    simp only [Tile.Construction.Travel.J.outRouteRL,List.map_cons,List.map_map,relabelMove,
        relabel_relabel,
      Tile.Construction.Travel.J.portSpell,Function.comp_def]
  change BondChain ((Tile.Construction.Travel.J.outRouteRL m).map
      (relabelMove (Tile.Construction.Travel.J.spellRL p k)))
  rw [hsource]
  exact hjoined
/-- The original station begins with its literal reader LU. -/
theorem station_head (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (b : Bool) :
    (Tile.Construction.Travel.TrvStation.stationPiece p s b).head?=
      some (pos (-1) 1 1,Tile.Construction.Travel.TrvReader.readerTile p s b .lu) := by
  simp only [Tile.Construction.Travel.TrvStation.stationPiece,
      Tile.Construction.Travel.TrvStation.nativeStationPiece,
    Tile.Construction.Travel.TrvReader.readerPiece, List.map_cons, List.cons_append,
        List.head?_cons,
    Tile.Construction.Travel.TrvReader.readerPos]

/-- The original station ends at its full fork tile. -/
theorem station_last (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (b : Bool) :
    (Tile.Construction.Travel.TrvStation.stationPiece p s b).getLast?=
      some (pos 31 1 0,Tile.Construction.Travel.TrvStation.forkTile p s b) := by
  simp only [Tile.Construction.Travel.TrvStation.stationPiece,List.getLast?_append,
      List.getLast?_singleton,
    Option.some_or]

/-- The retained control after concatenation is the suffix run from the
retained prefix control, for the original bit-level source recursion. -/
theorem bitRun_state_append {State : Type} (delta : State → Bool → Bool × State)
    (s : State) (xs ys : List Bool) :
    (bitRun delta s (xs ++ ys)).2 = (bitRun delta (bitRun delta s xs).2 ys).2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons b xs ih => exact ih (delta s b).2

/-- The actual engine prefix fold advances by its actual next input bit. -/
theorem stateAt_next (mode : Tile.Construction.Travel.TrvKey.Mode) (bits : List Bool) (c : Nat)
    (hc : c < bits.length) :
    Engine.stateAt (.travel mode) bits (c+1)=
      Tile.Construction.Travel.TrvControl.step (Engine.stateAt (.travel mode) bits c)
          (bits[c]'hc) := by
  simp only [Engine.stateAt,Tile.Construction.Passes.Out.OutgoingSource.controlAt]
  rw [List.take_succ_eq_append_getElem hc,bitRun_state_append]
  rfl

/-- The final prefix of the installed engine is its retained final state. -/
theorem stateAt_length (mode : Tile.Construction.Travel.TrvKey.Mode) (bits : List Bool) :
    Engine.stateAt (.travel mode) bits bits.length=Engine.finalState (.travel mode) bits := by
  simp only [Engine.stateAt,Tile.Construction.Passes.Out.OutgoingSource.controlAt,List.take_length]
  rfl

/-- The last actual column supplies the exact final control used by its route key. -/
theorem finalState_last (mode : Tile.Construction.Travel.TrvKey.Mode) (bits : List Bool) (c : Nat)
    (hc : c < bits.length) (hlast : c+1=bits.length) :
    Engine.finalState (.travel mode) bits=
      Tile.Construction.Travel.TrvControl.step (Engine.stateAt (.travel mode) bits c)
          (bits[c]'hc) := by
  have he := congrArg (fun k => Engine.stateAt (.travel mode) bits k) hlast
  exact (he.trans (stateAt_length mode bits)).symm.trans (stateAt_next mode bits c hc)

/-- Consecutive TRAVEL stations meet at the fork and the next reader LU.
The next read bit does not alter that LU's incoming face. -/
theorem station_next_bonds (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State)
    (b b' : Bool) {L c : Nat} (hc : c+1 < L) :
    Bonds (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin L c)
        (pos 31 1 0),
        Tile.Construction.Travel.TrvStation.forkTile p s b)
      (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin L (c+1))
          (pos (-1) 1 1),
        Tile.Construction.Travel.TrvReader.readerTile p (Tile.Construction.Travel.TrvControl.step s
            b) b' .lu) := by
  have hp : nbr (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin L c)
      (pos 31 1 0)) zp=
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin L (c+1))
          (pos (-1) 1 1) := by
    rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega),
        Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc]
    funext a
    fin_cases a <;> simp [nbr,Position.translate_apply,pos,zp,Direction.step,
      AxisSign.coefficient,Pi.single_apply] <;> omega
  have hdir : zp.opposite=zm := by decide
  refine ⟨zp,hp,?_⟩
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond
      (Tile.Construction.Travel.TrvStation.forkTile p s b zp)
    (Tile.Construction.Travel.TrvReader.readerTile p (Tile.Construction.Travel.TrvControl.step s b)
        b' .lu zp.opposite)
  apply (GluePhysics.bond_pos_iff Tile.Construction.Platform.TileNumbering.glue _ _).mpr
  refine ⟨Tile.Construction.Travel.TrvSpelling.northPortSpell
      (.lo p (Tile.Construction.Travel.TrvControl.step s b) 3),?_,?_,
    Tile.Construction.Platform.Platform.glue_positive _⟩
  · rw [Tile.Construction.Travel.TrvStation.fork_next_launch]
    rfl
  · rw [hdir]
    rfl

/-- The last fork meets the genuine reset-tail head of its retained live
route key, including both complete source tiles. -/
theorem station_route_bonds (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State)
    (b : Bool) (k : Tile.Construction.Travel.TrvKey.Key) (m : Nat)
    (hk : Tile.Construction.Travel.J.liveKey (Tile.Construction.Travel.TrvControl.step s b)=some
        k) :
    Bonds (Position.translate (pos (32*(m:ℤ)) 0 0) (pos 31 1 0),
        Tile.Construction.Travel.TrvStation.forkTile p s b)
      (Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Out.BtermLiftJ.headCell
          m),
        relabel (Tile.Construction.Travel.J.spellRL p k) Tile.Construction.Travel.J.tail0RL) := by
  have hp : nbr (Position.translate (pos (32*(m:ℤ)) 0 0) (pos 31 1 0)) yp=
      Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Out.BtermLiftJ.headCell
          m) := by
    funext a
    fin_cases a <;> simp [nbr,Position.translate_apply,pos,yp,
        Tile.Construction.Passes.Out.BtermLiftJ.P,
      Tile.Construction.Passes.Out.BtermLiftJ.headCell,Tile.Construction.Passes.Out.BtermLiftJ.sh,
          Direction.step,
      AxisSign.coefficient,Pi.single_apply] <;> omega
  have hdir : yp.opposite=ym := by decide
  have hraw : Tile.Construction.Travel.J.tail0RL ym=some .rst := by decide
  refine ⟨yp,hp,?_⟩
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond
      (Tile.Construction.Travel.TrvStation.forkTile p s b yp)
    ((relabel (Tile.Construction.Travel.J.spellRL p k) Tile.Construction.Travel.J.tail0RL)
        yp.opposite)
  apply (GluePhysics.bond_pos_iff Tile.Construction.Platform.TileNumbering.glue _ _).mpr
  refine ⟨Tile.Construction.Travel.J.spellRL p k .rst,?_,?_,
      Tile.Construction.Platform.Platform.glue_positive _⟩
  · rw [Tile.Construction.Travel.J.fork_reset_eq_route_in p s b k hk]
    simp only [relabel,hraw,Option.map_some]
  · simp only [hdir,relabel,hraw,Option.map_some]

end Travel

/-- The exact TRAVEL station source moves retain positive internal parent
bonds under their original column origin and native frame. -/
theorem travelStation_serial (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (c : Fin w.bits.length) (f : NativeFrame) :
    Serial (placed f ((SourcePiece.travelStation w p mode c).moves f.turn)) := by
  have hc := Tile.Construction.Passes.Lift.PaintChain.BondChain.map
    (Tile.Construction.Passes.Lift.PaintChain.MoveMap.translate
        (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin w.bits.length c.val))
    _ (Travel.station_chain p (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val]'c.isLt))
  exact native_chain_serial f _ hc

/-- The exact emitted TRAVEL route is serial on its genuine head-plus-body
list, without an added future LU or a joint-system receiver law. -/
theorem travelRoute_serial (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (k : Tile.Construction.Travel.TrvKey.Key)
    (hk : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) w.bits)=some (.live k))
    (f : NativeFrame) :
    Serial (placed f ((SourcePiece.travelRoute w p mode k hk).moves f.turn)) := by
  exact native_chain_serial f _ (Travel.route_chain p k (w.bits.length-1))

/-- The exact first full tile of a placed source station. -/
theorem travelStation_head (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (c : Fin w.bits.length) (f : NativeFrame) :
    (placed f ((SourcePiece.travelStation w p mode c).moves f.turn)).head?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          w.bits.length c.val)
          (Tile.Checker.TreeStock.pos (-1) 1 1)),
        plainTile f.turn (Tile.Construction.Travel.TrvReader.readerTile p
          (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val]'c.isLt) .lu)) := by
  simp only [SourcePiece.moves,Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,placed,
      List.head?_map]
  rw [Travel.station_head p (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val]'c.isLt)]
  rfl

/-- The exact final full tile of a placed source station. -/
theorem travelStation_last (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (c : Fin w.bits.length) (f : NativeFrame) :
    (placed f ((SourcePiece.travelStation w p mode c).moves f.turn)).getLast?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          w.bits.length c.val)
          (Tile.Checker.TreeStock.pos 31 1 0)),
        plainTile f.turn (Tile.Construction.Travel.TrvStation.forkTile p
          (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val]'c.isLt))) := by
  simp only [SourcePiece.moves,Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,placed,
      List.getLast?_map]
  rw [Travel.station_last p (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val]'c.isLt)]
  rfl

/-- The installed engine's retained prefix control supplies each concrete
column seam; no future registration is required. -/
theorem travelStation_seam (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (i j : Fin w.bits.length) (hij : i.val+1=j.val)
    (f : NativeFrame) :
    Tile.Construction.Passes.Fup.Links.Seam (placed f ((SourcePiece.travelStation w p mode i).moves
        f.turn))
      (placed f ((SourcePiece.travelStation w p mode j).moves f.turn)) := by
  intro a b ha hb
  rw [travelStation_last] at ha
  rw [travelStation_head] at hb
  cases ha
  cases hb
  have hstate : Engine.stateAt (.travel mode) w.bits j.val=
      Tile.Construction.Travel.TrvControl.step (Engine.stateAt (.travel mode) w.bits i.val)
          (w.bits[i.val]'i.isLt) := by
    rw [←hij]
    exact Travel.stateAt_next mode w.bits i.val i.isLt
  have hpos := congrArg (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin w.bits.length) hij
  rw [hstate,←hpos]
  exact native_bond_link f (Travel.station_next_bonds p
    (Engine.stateAt (.travel mode) w.bits i.val) (w.bits[i.val]'i.isLt)
    (w.bits[j.val]'j.isLt) (by omega))

/-- A nonempty finite list of serial blocks with consecutive seams retains
the exact last block's endpoint. -/
theorem serial_blocks {L : Nat} (hL : 0 < L) (g : Fin L → List Move)
    (hs : ∀ c, Serial (g c)) (hne : ∀ c, g c ≠ [])
    (hseam : ∀ i j : Fin L, i.val+1=j.val → Tile.Construction.Passes.Fup.Links.Seam (g i) (g j)) :
    Serial ((List.finRange L).flatMap g) ∧
      ∀ c : Fin L, c.val+1=L → ((List.finRange L).flatMap g).getLast?=(g c).getLast? := by
  cases L with
  | zero => omega
  | succ n =>
    have h := Tile.Construction.Passes.Fup.Links.serial_flatMap_succ n g hs hne
      (fun c => hseam c.castSucc c.succ rfl)
    refine ⟨h.1,?_⟩
    intro c hc
    have he : c=Fin.last n := Fin.ext (by simp only [Fin.val_last];omega)
    rw [he]
    exact h.2

/-- All original word-indexed TRAVEL stations form a serial list, retaining
the endpoint of its actual last column. -/
theorem travelStations_serial (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (f : NativeFrame) (hL : 0 < w.bits.length) :
    Serial ((List.finRange w.bits.length).flatMap fun c =>
        placed f ((SourcePiece.travelStation w p mode c).moves f.turn)) ∧
      ∀ c : Fin w.bits.length, c.val+1=w.bits.length →
        ((List.finRange w.bits.length).flatMap fun j =>
          placed f ((SourcePiece.travelStation w p mode j).moves f.turn)).getLast?=
        (placed f ((SourcePiece.travelStation w p mode c).moves f.turn)).getLast? := by
  refine serial_blocks hL _ (fun c => travelStation_serial w p mode c f) ?_
    (fun i j hij => travelStation_seam w p mode i j hij f)
  intro c
  exact Tile.Construction.Passes.Fup.Links.ne_nil_of_head? (travelStation_head w p mode c f)

/-- The emitted reset route begins with its genuine full head tile. -/
theorem travelRoute_head (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (k : Tile.Construction.Travel.TrvKey.Key)
    (hk : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) w.bits)=some (.live k))
    (f : NativeFrame) :
    (placed f ((SourcePiece.travelRoute w p mode k hk).moves f.turn)).head?=
      some (f.place (Tile.Construction.Passes.Out.BtermLiftJ.P
          (Tile.Construction.Passes.Out.BtermLiftJ.headCell (w.bits.length-1))),
        plainTile f.turn (Tile.Construction.Passes.Lift.Lift1J.relabel
            (Tile.Construction.Travel.J.spellRL p k) Tile.Construction.Travel.J.tail0RL)) := by
  simp only [Tile.Construction.Intake.DeliveryMoves.placed, SourcePiece.moves,
      Tile.Construction.Travel.J.trvRoute,
    Tile.Construction.Travel.J.outRouteRL, List.map_cons, List.head?_cons,
        Tile.Construction.Passes.Lift.Lift1J.relabelMove]

/-- The exact last column's outgoing fork bonds to the exact selected
live route of the same retained word. -/
theorem travelStations_route_seam (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (k : Tile.Construction.Travel.TrvKey.Key)
    (hk : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) w.bits)=some (.live k))
    (f : NativeFrame) (hL : 0 < w.bits.length) :
    Tile.Construction.Passes.Fup.Links.Seam ((List.finRange w.bits.length).flatMap fun c =>
        placed f ((SourcePiece.travelStation w p mode c).moves f.turn))
      (placed f ((SourcePiece.travelRoute w p mode k hk).moves f.turn)) := by
  let c : Fin w.bits.length := ⟨w.bits.length-1,by omega⟩
  have hc : c.val+1=w.bits.length := by dsimp [c];omega
  intro a b ha hb
  rw [(travelStations_serial w p mode f hL).2 c hc,travelStation_last] at ha
  rw [travelRoute_head] at hb
  cases ha
  cases hb
  have hk' : Tile.Construction.Travel.J.liveKey (Tile.Construction.Travel.TrvControl.step
      (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val]'c.isLt))=some k := by
    unfold Tile.Construction.Travel.J.liveKey
    rw [←Travel.finalState_last mode w.bits c.val c.isLt hc,hk]
  have hcv : c.val=w.bits.length-1 := rfl
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq c.isLt,←hcv]
  exact native_bond_link f (Travel.station_route_bonds p
    (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val]'c.isLt) k c.val hk')

/-- The full TRAVEL pass uses all actual word columns and the installed
chosen live route, with every emitted move linked to its predecessor. -/
theorem travelPieces_serial (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (f : NativeFrame) (hL : 0 < w.bits.length)
    (hlive : ∃ k, Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) w.bits)=
      some (.live k)) :
    Serial ((Tile.Construction.Arm.Passes.travelPieces w p mode).flatMap fun P =>
        placed f (P.moves f.turn)) := by
  simp only [Tile.Construction.Arm.Passes.travelPieces,dif_pos hlive,List.flatMap_append,
      List.flatMap_map,
    List.flatMap_singleton]
  exact Tile.Construction.Passes.Fup.Links.serial_append_of_seam
      (travelStations_serial w p mode f hL).1
    (travelRoute_serial w p mode hlive.choose hlive.choose_spec f)
    (travelStations_route_seam w p mode hlive.choose hlive.choose_spec f hL)

/-- The original outgoing schedule supplies the live TRAVEL route key;
there is no additional route-liveness premise on the scheduled consumer. -/
theorem travel_at_live {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {f : NativeFrame} (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.travel p mode⟩
        f) :
    ∃ k, Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState (.travel mode) w.bits)=some
        (.live k) := by
  have hcl := hA.2.2.2.2
  cases hseg : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx with
  | out =>
    rw [hseg] at hcl
    cases hcl.2.2.1
  | lift =>
    rw [hseg] at hcl
    rcases hcl.2 with ⟨-,⟨p',hp⟩,-⟩ | ⟨-,⟨p',hp⟩,-⟩ | ⟨-,⟨p',hp⟩,-⟩ <;> cases hp
  | trv j =>
    rw [hseg] at hcl
    obtain ⟨-,hiV,⟨p',hkind⟩,hbits⟩ := hcl
    simp only [Tile.Construction.Passes.Out.OutgoingSource.RunKind.travel.injEq] at hkind
    obtain ⟨rfl,rfl⟩ := hkind
    rw [hbits]
    exact Tile.Construction.Arm.Passes.trv_live hcb hA.1 hseg hiV
  | dly j =>
    rw [hseg] at hcl
    obtain ⟨run,hctx,-⟩ := hcl
    cases congrArg Tile.Construction.Passes.Out.OutgoingSource.RunContext.kind hctx
  | tdm j =>
    rw [hseg] at hcl
    obtain ⟨-,h3,p',hp,-⟩ := hcl
    cases hp
  | tdn =>
    rw [hseg] at hcl
    obtain ⟨-,h3,p',hp,-⟩ := hcl
    cases hp

/-- The complete pass's positive parent chain for an actual scheduled
TRAVEL context, retaining the installed root and original word. -/
theorem travel_at_serial {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
        (mode : Tile.Construction.Travel.TrvKey.Mode)
    (f : NativeFrame) (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.travel p mode⟩
        f) :
    Serial ((Tile.Construction.Arm.Passes.travelPieces w p mode).flatMap fun P =>
        placed f (P.moves f.turn)) := by
  apply travelPieces_serial w p mode f
  · have hlen := hA.2.2.1
    have hp := Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n
    change w.bits.length=_ at hlen
    omega
  · exact travel_at_live w p mode hcb hA

/-- Every original engine advances its retained prefix control by its
literal next transition. -/
theorem engine_stateAt_next (m : Engine) (bits : List Bool) (c : Nat) (hc : c < bits.length) :
    Engine.stateAt m bits (c+1)=(m.delta (Engine.stateAt m bits c) (bits[c]'hc)).2 := by
  simp only [Engine.stateAt,Tile.Construction.Passes.Out.OutgoingSource.controlAt]
  rw [List.take_succ_eq_append_getElem hc,Travel.bitRun_state_append]
  rfl

/-- The exact DELAY station begins with its reader LU. -/
theorem delay_station_head (mode : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (s : Tile.Construction.Passes.Delay.Control.DState) (b : Bool) :
    (Tile.Construction.Passes.Delay.Station.stationPiece mode p s b).head?=
      some (Tile.Checker.TreeStock.pos (-1) 1 1,Tile.Construction.Passes.Delay.Reader.readerTile
          mode p s b .lu) := rfl

/-- The exact DELAY station ends at its full fork tile. -/
theorem delay_station_last (mode : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (s : Tile.Construction.Passes.Delay.Control.DState) (b : Bool) :
    (Tile.Construction.Passes.Delay.Station.stationPiece mode p s b).getLast?=
      some (Tile.Checker.TreeStock.pos 31 1 0,Tile.Construction.Passes.Delay.Station.forkTile mode p
          s b) := by
  simp only [Tile.Construction.Passes.Delay.Station.stationPiece,List.getLast?_append,
      List.getLast?_singleton,
    Option.some_or]

/-- The actual first full rendered tile of a placed DELAY source station. -/
theorem delayStation_head (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (c : Fin run.word.bits.length) (f : NativeFrame) :
    (placed f ((SourcePiece.delayStation run c).moves f.turn)).head?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          run.word.bits.length c.val)
          (Tile.Checker.TreeStock.pos (-1) 1 1)),
        Tile.Construction.Passes.Out.OutgoingSource.delayTile f.turn
            (Tile.Construction.Passes.Delay.Reader.readerTile run.mode run.parity
          (Engine.stateAt (.delay run.initial) run.word.bits c.val)
              (run.word.bits[c.val]'c.isLt) .lu)) := by
  simp only [SourcePiece.moves,placed,List.head?_map]
  rw [delay_station_head run.mode run.parity
    (Engine.stateAt (.delay run.initial) run.word.bits c.val) (run.word.bits[c.val]'c.isLt)]
  rfl

/-- The actual final full rendered tile of a placed DELAY source station. -/
theorem delayStation_last (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (c : Fin run.word.bits.length) (f : NativeFrame) :
    (placed f ((SourcePiece.delayStation run c).moves f.turn)).getLast?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          run.word.bits.length c.val)
          (Tile.Checker.TreeStock.pos 31 1 0)),
        Tile.Construction.Passes.Out.OutgoingSource.delayTile f.turn
            (Tile.Construction.Passes.Delay.Station.forkTile run.mode run.parity
          (Engine.stateAt (.delay run.initial) run.word.bits c.val)
              (run.word.bits[c.val]'c.isLt))) := by
  simp only [SourcePiece.moves,placed,List.getLast?_map]
  rw [delay_station_last run.mode run.parity
    (Engine.stateAt (.delay run.initial) run.word.bits c.val) (run.word.bits[c.val]'c.isLt)]
  rfl

/-- Actual DELAY prefix controls and complete rendered fork/LU tiles
supply every consecutive column seam. -/
theorem delayStation_seam (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (i j : Fin run.word.bits.length) (hij : i.val+1=j.val) (f : NativeFrame) :
    Tile.Construction.Passes.Fup.Links.Seam (placed f ((SourcePiece.delayStation run i).moves
        f.turn))
      (placed f ((SourcePiece.delayStation run j).moves f.turn)) := by
  intro a b ha hb
  rw [delayStation_last] at ha
  rw [delayStation_head] at hb
  cases ha
  cases hb
  have hstate : Engine.stateAt (.delay run.initial) run.word.bits j.val=
      (Tile.Construction.Passes.Delay.Control.delta (Engine.stateAt (.delay run.initial)
          run.word.bits i.val)
        (run.word.bits[i.val]'i.isLt)).2 := by
    rw [←hij]
    exact engine_stateAt_next (.delay run.initial) run.word.bits i.val i.isLt
  rw [hstate]
  have hp : nbr (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
      run.word.bits.length i.val)
      (Tile.Checker.TreeStock.pos 31 1 0)) Tile.Checker.TreeStock.zp=
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          run.word.bits.length j.val)
        (Tile.Checker.TreeStock.pos (-1) 1 1) := by
    rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq i.isLt,
        Tile.Construction.Passes.Fup.Links.columnOrigin_eq j.isLt]
    funext a
    fin_cases a <;> simp [nbr,Position.translate_apply,Tile.Checker.TreeStock.pos,
      Tile.Checker.TreeStock.zp,Direction.step,AxisSign.coefficient,Pi.single_apply] <;> omega
  have hd : Tile.Checker.TreeStock.zp.opposite=Tile.Checker.TreeStock.zm := by decide
  refine Tile.Construction.Passes.Delay.StationParents.delay_frame_sLink f _ _ _ _
      Tile.Checker.TreeStock.zp hp
    (.north run.mode (.lo run.parity
      (Tile.Construction.Passes.Delay.Control.delta (Engine.stateAt (.delay run.initial)
          run.word.bits i.val)
        (run.word.bits[i.val]'i.isLt)).2 3)) ?_ ?_
  · rw [Tile.Construction.Passes.Delay.Station.fork_next_launch run.mode run.parity
      (Engine.stateAt (.delay run.initial) run.word.bits i.val) (run.word.bits[i.val]'i.isLt)]
    rfl
  · rw [hd]
    rfl

/-- All columns of the original DELAY word form one serial list, retaining
the actual last-column endpoint. -/
theorem delayStations_serial (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (f : NativeFrame)
    (hL : 0 < run.word.bits.length) :
    Serial ((List.finRange run.word.bits.length).flatMap fun c =>
        placed f ((SourcePiece.delayStation run c).moves f.turn)) ∧
      ∀ c : Fin run.word.bits.length, c.val+1=run.word.bits.length →
        ((List.finRange run.word.bits.length).flatMap fun j =>
          placed f ((SourcePiece.delayStation run j).moves f.turn)).getLast?=
        (placed f ((SourcePiece.delayStation run c).moves f.turn)).getLast? := by
  refine serial_blocks hL _
      (fun c => Tile.Construction.Passes.Delay.StationParents.delayStation_serial run c f) ?_
    (fun i j hij => delayStation_seam run i j hij f)
  intro c
  exact Tile.Construction.Passes.Fup.Links.ne_nil_of_head? (delayStation_head run c f)

/-- A positive bond of the installed physical platform has the parent-link
orientation used by the delivery lists. -/
theorem physical_bond_sLink (a b : Move) (e : Direction 3)
    (hp : nbr a.1 e=b.1)
    (hb : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw a.2 b.2 e) :
        SLink a b := by
  exact Tile.Construction.Passes.Delay.StationParents.bondChain_serial [a,b] ⟨⟨e,hp,hb⟩,trivial⟩ 0
      (by simp)

/-- Original native placement preserves a neighbour edge after a source
offset, in exactly the source frame's rotated direction. -/
theorem placed_neighbor (f : NativeFrame) (v p q : Position 3) (e : Direction 3)
    (hp : nbr p e=q) :
    nbr (f.place (Position.translate v p)) ((Tile.Construction.Family.FrameAction.standard
        String).rotDir f.turn e)=
      f.place (Position.translate v q) := by
  change Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step
    (f.place (Position.translate v p))=f.place (Position.translate v q)
  rw [←Tile.Construction.Intake.DeliveryLinks.place_step]
  apply congrArg f.place
  change e.step+(v+p)=v+q
  change e.step+p=q at hp
  rw [←hp]
  abel

/-- The repaired deposit's original fresh-site sequence is a positive
serial list, with its actual full installed tiles and source-column offset. -/
theorem delayNew_serial (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (h : ∃ ph bit first final, run.key=Tile.Construction.Passes.Delay.Control.DKey.deposit ph bit
        first final)
    (f : NativeFrame) :
    Serial (placed f ((SourcePiece.delayNew run h).moves f.turn)) := by
  let a := Tile.Construction.Passes.Out.OutgoingSource.depositParams run h
  simp only [placed,SourcePiece.moves,List.map_map]
  intro i hi
  simp only [List.length_map,List.length_finRange] at hi
  change i+1 < (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length at hi
  have hi0 : i < (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length := by omega
  simp only [List.getElem_map,List.getElem_finRange]
  change SLink
    (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
        run.word.bits.length
      (run.word.bits.length-1)) (Tile.Construction.Passes.Delay.StageGeometry.pointPosition
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a) ⟨i,hi0⟩))),
      Tile.Construction.Passes.Delay.DepositRepairStock.newTile a f.turn ⟨i,hi0⟩)
    (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
        run.word.bits.length
      (run.word.bits.length-1)) (Tile.Construction.Passes.Delay.StageGeometry.pointPosition
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a) ⟨i+1,hi⟩))),
      Tile.Construction.Passes.Delay.DepositRepairStock.newTile a f.turn ⟨i+1,hi⟩)
  apply physical_bond_sLink _ _ ((Tile.Construction.Family.FrameAction.standard String).rotDir
      f.turn
    (Tile.Construction.Passes.Delay.DepositRepairInternal.internalOut a ⟨i,hi0⟩ hi))
  · exact placed_neighbor f _ _ _ _
      (Tile.Construction.Passes.Delay.DepositRepairInternal.internal_neighbor a ⟨i,hi0⟩ hi)
  · rw [(Tile.Construction.Passes.Delay.DepositRepairContacts.internal_contact a f.turn ⟨i,hi0⟩
      hi).2.2]
    exact Nat.zero_lt_one

/-- The actual retained final state is the transition at the actual last
column, for any original engine. -/
theorem engine_finalState_last (m : Engine) (bits : List Bool) (c : Nat)
    (hc : c < bits.length) (hlast : c+1=bits.length) :
    Engine.finalState m bits=(m.delta (Engine.stateAt m bits c) (bits[c]'hc)).2 := by
  have he := congrArg (fun k => Engine.stateAt m bits k) hlast
  have hf : Engine.stateAt m bits bits.length=Engine.finalState m bits := by
    simp only [Engine.stateAt,Tile.Construction.Passes.Out.OutgoingSource.controlAt,
        List.take_length]
    rfl
  exact (he.trans hf).symm.trans (engine_stateAt_next m bits c hc)

/-- The first actual finite-range index, without unfolding its payload. -/
theorem finRange_head {n : Nat} (hn : 0 < n) :
    (List.finRange n).head?=some (⟨0,hn⟩ : Fin n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.finRange_succ]
    simp only [List.head?_cons,Option.some.injEq]
    exact Fin.ext (by simp)

/-- The last actual finite-range index, without unfolding its payload. -/
theorem finRange_last {n : Nat} (hn : 0 < n) :
    (List.finRange n).getLast?=some (⟨n-1,by omega⟩ : Fin n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.finRange_succ_last]
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.some.injEq]
    exact Fin.ext (by simp)

/-- The actual deposit source starts at its original first fresh tile. -/
theorem delayNew_head (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (h : ∃ ph bit first final, run.key=Tile.Construction.Passes.Delay.Control.DKey.deposit ph bit
        first final)
    (f : NativeFrame) :
    let a := Tile.Construction.Passes.Out.OutgoingSource.depositParams run h
    (placed f ((SourcePiece.delayNew run h).moves f.turn)).head?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          run.word.bits.length
        (run.word.bits.length-1)) (Tile.Construction.Passes.Delay.StageGeometry.pointPosition
          (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
              (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a)
            (Tile.Construction.Passes.Delay.DepositRepairInternal.firstIndex a)))),
        Tile.Construction.Passes.Delay.DepositRepairStock.newTile a f.turn
            (Tile.Construction.Passes.Delay.DepositRepairInternal.firstIndex a)) := by
  dsimp only
  have hn : 0 < (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
      (Tile.Construction.Passes.Out.OutgoingSource.depositParams run h)).length := by
    obtain ⟨rest,hr⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.newPoints_start
        (Tile.Construction.Passes.Out.OutgoingSource.depositParams run h)
    simp only [hr,List.length_cons]
    omega
  simp only [placed,SourcePiece.moves,List.head?_map]
  rw [finRange_head hn]
  rfl

/-- The original repaired deposit source ends at its actual final fresh tile. -/
theorem delayNew_last (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (h : ∃ ph bit first final, run.key=Tile.Construction.Passes.Delay.Control.DKey.deposit ph bit
        first final)
    (f : NativeFrame) :
    let a := Tile.Construction.Passes.Out.OutgoingSource.depositParams run h
    (placed f ((SourcePiece.delayNew run h).moves f.turn)).getLast?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          run.word.bits.length
        (run.word.bits.length-1)) (Tile.Construction.Passes.Delay.StageGeometry.pointPosition
          (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
              (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a)
            (Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex a)))),
        Tile.Construction.Passes.Delay.DepositRepairStock.newTile a f.turn
            (Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex a)) := by
  dsimp only
  have hn : 0 < (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
      (Tile.Construction.Passes.Out.OutgoingSource.depositParams run h)).length := by
    obtain ⟨rest,hr⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.newPoints_start
        (Tile.Construction.Passes.Out.OutgoingSource.depositParams run h)
    simp only [hr,List.length_cons]
    omega
  simp only [placed,SourcePiece.moves,List.getLast?_map]
  rw [finRange_last hn]
  rfl

/-- The actual last DELAY station's complete rendered fork bonds to the
actual repaired deposit's first tile, with their common retained state. -/
theorem delayStations_new_seam (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (h : ∃ ph bit first final, run.key=Tile.Construction.Passes.Delay.Control.DKey.deposit ph bit
        first final)
    (f : NativeFrame) (hL : 0 < run.word.bits.length) :
    Tile.Construction.Passes.Fup.Links.Seam ((List.finRange run.word.bits.length).flatMap fun c =>
        placed f ((SourcePiece.delayStation run c).moves f.turn))
      (placed f ((SourcePiece.delayNew run h).moves f.turn)) := by
  let c : Fin run.word.bits.length := ⟨run.word.bits.length-1,by omega⟩
  let a := Tile.Construction.Passes.Out.OutgoingSource.depositParams run h
  let s := Engine.stateAt (.delay run.initial) run.word.bits c.val
  let b := run.word.bits[c.val]'c.isLt
  have hc : c.val+1=run.word.bits.length := by dsimp [c];omega
  have hstate : run.finalState=(Tile.Construction.Passes.Delay.Control.delta s b).2 :=
    engine_finalState_last (.delay run.initial) run.word.bits c.val c.isLt hc
  obtain ⟨ph,bit,first,final,hkey⟩ := h
  have hk : Tile.Construction.Passes.Delay.Control.keyOf
      (Tile.Construction.Passes.Delay.Control.delta s b).2=
      .deposit ph bit first final := by
    rw [←hstate]
    exact hkey
  have hparams : a=Tile.Construction.Passes.Delay.DepositRepairContacts.nextParams run.mode run.parity s b ph bit first final hk := by
    apply congrArg (fun q : Tile.Construction.Passes.Delay.DepositRepairGeometry.DepositState =>
        (run.mode,run.parity,q))
    exact Subtype.ext hstate
  have hfirst : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
      (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a)
      (Tile.Construction.Passes.Delay.DepositRepairInternal.firstIndex a)=(31,2,0) := by
    obtain ⟨rest,hr⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.newPoints_start a
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,
        Tile.Construction.Passes.Delay.DepositRepairInternal.firstIndex,hr,
      List.getElem_cons_zero]
  intro x y hx hy
  rw [(delayStations_serial run f hL).2 c hc,delayStation_last] at hx
  rw [delayNew_head] at hy
  cases hx
  cases hy
  change SLink
    (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
        run.word.bits.length c.val)
      (Tile.Checker.TreeStock.pos 31 1 0)),Tile.Construction.Passes.Out.OutgoingSource.delayTile
          f.turn
        (Tile.Construction.Passes.Delay.Station.forkTile run.mode run.parity s b))
    (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
        run.word.bits.length c.val)
      (Tile.Construction.Passes.Delay.StageGeometry.pointPosition
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a)
          (Tile.Construction.Passes.Delay.DepositRepairInternal.firstIndex a)))),
      Tile.Construction.Passes.Delay.DepositRepairStock.newTile a f.turn
          (Tile.Construction.Passes.Delay.DepositRepairInternal.firstIndex a))
  apply physical_bond_sLink _ _ ((Tile.Construction.Family.FrameAction.standard String).rotDir
      f.turn Tile.Checker.TreeStock.yp)
  · rw [hfirst]
    exact placed_neighbor f _ _ _ _ (by decide)
  · change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile f.turn
          (Tile.Construction.Passes.Delay.Station.forkTile run.mode run.parity s b))
      (Tile.Construction.Passes.Delay.DepositRepairStock.newTile a f.turn
          (Tile.Construction.Passes.Delay.DepositRepairInternal.firstIndex a)) _
    rw [hparams,(Tile.Construction.Passes.Delay.DepositRepairContacts.reset_contact run.mode
        run.parity s b ph bit first final hk f.turn).2.2]
    exact Nat.zero_lt_one

/-- The actual DELAY word stations and repaired deposit form one serial
prefix of the original generation, before any retained old tail. -/
theorem delayNew_prefix_serial (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (h : ∃ ph bit first final, run.key=Tile.Construction.Passes.Delay.Control.DKey.deposit ph bit
        first final)
    (f : NativeFrame) (hL : 0 < run.word.bits.length) :
    Serial (((List.finRange run.word.bits.length).flatMap fun c =>
        placed f ((SourcePiece.delayStation run c).moves f.turn)) ++
      placed f ((SourcePiece.delayNew run h).moves f.turn)) :=
  Tile.Construction.Passes.Fup.Links.serial_append_of_seam (delayStations_serial run f hL).1
    (delayNew_serial run h f) (delayStations_new_seam run h f hL)

/-- A final deposit emits no old continuing tail: its full generation is
exactly the original station-plus-repaired-deposit prefix. -/
theorem delayFinalPieces_serial (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (ph : Nat) (bit first : Bool) (hk : run.key=.deposit ph bit first true)
    (f : NativeFrame) (hL : 0 < run.word.bits.length) :
    Serial ((Tile.Construction.Arm.Passes.delayPieces run).flatMap fun P =>
        placed f (P.moves f.turn)) := by
  have he : Tile.Construction.Arm.Passes.delayEnd run=
      [SourcePiece.delayNew run ⟨ph,bit,first,true,hk⟩] := by
    unfold Tile.Construction.Arm.Passes.delayEnd
    split <;> simp_all [Tile.Construction.Passes.Delay.West.continuing]
    rename_i ph' hcase
    have hbad := hk.symm.trans hcase
    cases hbad
  simp only [Tile.Construction.Arm.Passes.delayPieces,he,List.flatMap_append,List.flatMap_map,
    List.flatMap_singleton]
  exact delayNew_prefix_serial run ⟨ph,bit,first,true,hk⟩ f hL

/-- The complete original TDM station keeps both bridge chains, guide
and fork under its actual source-column translation and full renderer. -/
theorem tdmStation_serial (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool)
    (c : Fin w.bits.length) (f : NativeFrame) :
    Serial (placed f ((SourcePiece.tdmStation w j mode p c).moves f.turn)) := by
  have hc := Tile.Construction.Passes.Lift.PaintChain.BondChain.map
    (Tile.Construction.Passes.Lift.PaintChain.MoveMap.translate
        (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin w.bits.length c.val))
    _ (Tile.Construction.Passes.Tdm.StationParents.tdm_station_chain j mode p
        (w.bits[c.val]'c.isLt))
  exact native_chain_serial f _ hc

/-- The original TDN source station, with both shear bridges, retains
all positive internal links under its actual column and native frame. -/
theorem tdnStation_serial (w : WordVersion) (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (c : Fin w.bits.length) (f : NativeFrame) :
    Serial (placed f ((SourcePiece.tdnStation w j p c).moves f.turn)) := by
  have hc := Tile.Construction.Passes.Lift.PaintChain.BondChain.map
    (Tile.Construction.Passes.Lift.PaintChain.MoveMap.translate
        (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin w.bits.length c.val))
    _ (Tile.Construction.Passes.Tdm.TdnParents.tdn_station_chain j p (w.bits[c.val]'c.isLt))
  exact native_chain_serial f _ hc

/-- The complete emitted TDN route body remains serial, including its
final gate; the reference next-pass LU is not emitted. -/
theorem tdnRoute_serial (w : WordVersion) (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (f : NativeFrame) (hL : 1 ≤ w.bits.length) :
    Serial (placed f ((SourcePiece.tdnRoute w j p).moves f.turn)) := by
  exact native_chain_serial f _ (Tile.Construction.Passes.Tdm.TdnParents.tdn_route_chain j p
      w.bits.length hL)

/-- The original TDM return body uses its complete mode-specific spelling. -/
theorem tdmRoute_serial (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool)
    (f : NativeFrame) (hL : 1 ≤ w.bits.length) :
    Serial (placed f ((SourcePiece.tdmRoute w j mode p).moves f.turn)) := by
  exact native_chain_serial f _ (Tile.Construction.Passes.Tdm.TdnParents.tdm_route_chain j mode p
      w.bits.length hL)

namespace NegativeShear
open Tile.Checker.TreeStock (pos yp ym zp zm)

/-- Adjacent source columns meet at the fork's vertical launch and the
next complete reader LU. -/
theorem column_next {L : Nat} (i j : Fin L) (hij : i.val+1=j.val) :
    nbr (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin L i.val)
        (pos 31 1 0)) zp=
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin L j.val)
          (pos (-1) 1 1) := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq i.isLt,
      Tile.Construction.Passes.Fup.Links.columnOrigin_eq j.isLt]
  funext a
  fin_cases a <;> simp [nbr,Position.translate_apply,pos,zp,
    Direction.step,AxisSign.coefficient,Pi.single_apply] <;> omega

/-- The last fork meets the genuine reset-tail entry in the same word's
emitted return body. -/
theorem column_route {L : Nat} (c : Fin L) (hc : c.val+1=L) :
    nbr (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin L c.val)
        (pos 31 1 0)) yp=
      Tile.Construction.Passes.Out.BtermLiftJ.P ((31,2,0)+Tile.Construction.Passes.Tdn.RouteJ.sh32
          ((L:ℤ)-1)) := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq c.isLt]
  have he : (L:ℤ)-1=(c.val:ℤ) := by omega
  rw [he]
  funext a
  fin_cases a <;> simp [nbr,Position.translate_apply,pos,yp,
    Direction.step,AxisSign.coefficient,Pi.single_apply,Tile.Construction.Passes.Out.BtermLiftJ.P,
        Tile.Construction.Passes.Tdn.RouteJ.sh32] <;> omega

/-- A native positive face match transports both complete tiles. -/
theorem face_link (f : NativeFrame) (pa pb : Position 3)
    (ta tb : PhysicalTile 3 String) (e : Direction 3)
    (hp : nbr pa e=pb) (l : String) (ha : ta e=some l) (hb : tb e.opposite=some l) :
    SLink (f.place pa,plainTile f.turn ta) (f.place pb,plainTile f.turn tb) := by
  refine native_bond_link f (a := (pa,ta)) (b := (pb,tb)) ?_
  refine ⟨e,hp,?_⟩
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (ta e) (tb e.opposite)
  rw [ha,hb,GluePhysics.bond_same]
  exact Tile.Construction.Platform.Platform.glue_positive l
end NegativeShear

/-- The exact first full tile of the placed TDN station. -/
theorem tdnStation_head (w : WordVersion) (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (c : Fin w.bits.length) (f : NativeFrame) :
    (placed f ((SourcePiece.tdnStation w j p c).moves f.turn)).head?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          w.bits.length c.val)
        (Tile.Checker.TreeStock.pos (-1) 1 1)),plainTile f.turn
          (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Tdn.StructJ.spellN
              j p (w.bits[c.val]'c.isLt))
            (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))) := by
  simp only [SourcePiece.moves,Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,placed,
      List.head?_map]
  rw [Tile.Construction.Passes.Tdm.TdnParents.tdn_station_head j p (w.bits[c.val]'c.isLt)]
  rfl

/-- The original TDN station ends at its actual complete fork. -/
theorem tdnStation_last (w : WordVersion) (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (c : Fin w.bits.length) (f : NativeFrame) :
    (placed f ((SourcePiece.tdnStation w j p c).moves f.turn)).getLast?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          w.bits.length c.val)
        (Tile.Checker.TreeStock.pos 31 1 0)),plainTile f.turn
            (Tile.Construction.Passes.Tdn.GuideFork.forkTile j p)) := by
  simp only [SourcePiece.moves,Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,placed,
      List.getLast?_map]
  rw [Tile.Construction.Passes.Tdm.TdnParents.tdn_station_last j p (w.bits[c.val]'c.isLt)]
  rfl

/-- Consecutive TDN source stations use their original LO launch label. -/
theorem tdnStation_seam (w : WordVersion) (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (a b : Fin w.bits.length) (hab : a.val+1=b.val) (f : NativeFrame) :
    Tile.Construction.Passes.Fup.Links.Seam (placed f ((SourcePiece.tdnStation w j p a).moves
        f.turn))
      (placed f ((SourcePiece.tdnStation w j p b).moves f.turn)) := by
  intro x y hx hy
  rw [tdnStation_last] at hx
  rw [tdnStation_head] at hy
  cases hx
  cases hy
  refine NegativeShear.face_link f _ _ _ _ Tile.Checker.TreeStock.zp
    (NegativeShear.column_next a b hab) (Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (Tile.Construction.Passes.Tdn.GuideFork.forkTile_launch j p) ?_
  have hd : Tile.Checker.TreeStock.zp.opposite=Tile.Checker.TreeStock.zm := by decide
  rw [hd]
  exact Tile.Construction.Passes.Tdm.TdnParents.tdn_station_head_input j p (w.bits[b.val]'b.isLt)

/-- Every column of the original retained TDN word forms one serial list. -/
theorem tdnStations_serial (w : WordVersion) (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (f : NativeFrame) (hL : 0 < w.bits.length) :
    Serial ((List.finRange w.bits.length).flatMap fun c =>
      placed f ((SourcePiece.tdnStation w j p c).moves f.turn)) ∧
      ∀ c : Fin w.bits.length, c.val+1=w.bits.length →
        ((List.finRange w.bits.length).flatMap fun d =>
          placed f ((SourcePiece.tdnStation w j p d).moves f.turn)).getLast?=
        (placed f ((SourcePiece.tdnStation w j p c).moves f.turn)).getLast? := by
  refine serial_blocks hL _ (fun c => tdnStation_serial w j p c f) ?_
    (fun a b hab => tdnStation_seam w j p a b hab f)
  intro c
  exact Tile.Construction.Passes.Fup.Links.ne_nil_of_head? (tdnStation_head w j p c f)

/-- The complete TDN return starts with its actual reset-tail entry. -/
theorem tdnRoute_head (w : WordVersion) (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (f : NativeFrame) :
    (placed f ((SourcePiece.tdnRoute w j p).moves f.turn)).head?=
      some (f.place (Tile.Construction.Passes.Out.BtermLiftJ.P
          ((31,2,0)+Tile.Construction.Passes.Tdn.RouteJ.sh32 ((w.bits.length:ℤ)-1))),
        plainTile f.turn (GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT j p)
          (Tile.Construction.Passes.Tdn.RouteJ.headE
              Tile.Construction.Passes.Tdn.RouteJ.eT).t)) := by
  simp only [SourcePiece.moves,placed,List.head?_map]
  rw [Tile.Construction.Passes.Tdm.TdnParents.routeBody_head
      (Tile.Construction.Passes.Tdn.RouteJ.spellT j p) w.bits.length]
  rfl

/-- The original last TDN fork bonds to its own complete return body. -/
theorem tdnStations_route_seam (w : WordVersion) (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (f : NativeFrame) (hL : 0 < w.bits.length) :
    Tile.Construction.Passes.Fup.Links.Seam ((List.finRange w.bits.length).flatMap fun c =>
      placed f ((SourcePiece.tdnStation w j p c).moves f.turn))
      (placed f ((SourcePiece.tdnRoute w j p).moves f.turn)) := by
  let c : Fin w.bits.length := ⟨w.bits.length-1,by omega⟩
  have hc : c.val+1=w.bits.length := by dsimp [c];omega
  intro a b ha hb
  rw [(tdnStations_serial w j p f hL).2 c hc,tdnStation_last] at ha
  rw [tdnRoute_head] at hb
  cases ha
  cases hb
  refine NegativeShear.face_link f _ _ _ _ Tile.Checker.TreeStock.yp
    (NegativeShear.column_route c hc) (Tile.Construction.Passes.Tdn.Core.resetStart j p)
    (Tile.Construction.Passes.Tdn.GuideFork.forkTile_reset j p) ?_
  have hd : Tile.Checker.TreeStock.yp.opposite=Tile.Checker.TreeStock.ym := by decide
  rw [hd,Tile.Construction.Passes.Tdm.TdnParents.routeBody_head_input]
  rfl

/-- The complete original TDN pass includes all columns and its entire
emitted return body, including the final gate on pass eleven. -/
theorem tdnPieces_serial (w : WordVersion) (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (f : NativeFrame) (hL : 0 < w.bits.length) :
    Serial ((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdn j p⟩).flatMap fun P =>
      placed f (P.moves f.turn)) := by
  simp only [Tile.Construction.Arm.Passes.passPieces,List.flatMap_append,List.flatMap_map,
      List.flatMap_singleton]
  exact Tile.Construction.Passes.Fup.Links.serial_append_of_seam (tdnStations_serial w j p f hL).1
    (tdnRoute_serial w j p f (by omega)) (tdnStations_route_seam w j p f hL)

/-- The original scheduled context supplies the positive TDN word length. -/
theorem tdn_at_serial {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.tdn j p⟩ f) :
    Serial ((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdn j p⟩).flatMap fun P =>
      placed f (P.moves f.turn)) := by
  apply tdnPieces_serial w j p f
  have hlen := hA.2.2.1
  have hp := Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n
  change w.bits.length=_ at hlen
  omega

/-- The actual TDM reader keeps its full original six-face tile. -/
theorem tdm_station_head (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool) :
    (Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mode p b).head?=
      some (Tile.Checker.TreeStock.pos (-1) 1 1,
        Tile.Construction.Passes.Lift.Lift1J.relabel
            (Tile.Construction.Passes.Tdm.StationParents.tdmSpell j mode p b)
          (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu)) := by
  obtain ⟨en,hh,hp,ht⟩ := (Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).head
  rw [Tile.Construction.Passes.Tdm.StationParents.actual_tdmStation_eq j mode p b,
      ←Tile.Construction.Passes.Tdn.StructJ.entsN_map]
  simp only [List.map_map,List.head?_map]
  rw [hh]
  simp only [Option.map_some,Function.comp_apply,Tile.Construction.Passes.Lift.Lift1J.relabelMove,
      hp,ht]
  rfl

/-- The final TDM tile is its actual mode-specific fork. -/
theorem tdm_station_last (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool) :
    (Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mode p b).getLast?=
      some (Tile.Checker.TreeStock.pos 31 1 0,Tile.Construction.Passes.Tdm.ForkFamily.forkTile j
          mode p) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.tdmStation,List.getLast?_append,
      List.getLast?_singleton,
    Option.some_or]

/-- Both next read bits retain the same original TDM LO input. -/
theorem tdm_station_head_input (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool) :
    (Tile.Construction.Passes.Lift.Lift1J.relabel
        (Tile.Construction.Passes.Tdm.StationParents.tdmSpell j mode p b)
      (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu)) Tile.Checker.TreeStock.zm=
        some (Tile.Construction.Passes.Tdm.North.lo j mode p 3) := rfl

/-- The exact first full tile of the placed TDM station. -/
theorem tdmStation_head (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool)
    (c : Fin w.bits.length) (f : NativeFrame) :
    (placed f ((SourcePiece.tdmStation w j mode p c).moves f.turn)).head?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          w.bits.length c.val)
        (Tile.Checker.TreeStock.pos (-1) 1 1)),plainTile f.turn
          (Tile.Construction.Passes.Lift.Lift1J.relabel
              (Tile.Construction.Passes.Tdm.StationParents.tdmSpell j mode p (w.bits[c.val]'c.isLt))
            (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))) := by
  simp only [SourcePiece.moves,Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,placed,
      List.head?_map]
  rw [tdm_station_head j mode p (w.bits[c.val]'c.isLt)]
  rfl

/-- The original TDM station ends at its actual complete fork. -/
theorem tdmStation_last (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool)
    (c : Fin w.bits.length) (f : NativeFrame) :
    (placed f ((SourcePiece.tdmStation w j mode p c).moves f.turn)).getLast?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          w.bits.length c.val)
        (Tile.Checker.TreeStock.pos 31 1 0)),plainTile f.turn
            (Tile.Construction.Passes.Tdm.ForkFamily.forkTile j mode p)) := by
  simp only [SourcePiece.moves,Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,placed,
      List.getLast?_map]
  rw [tdm_station_last j mode p (w.bits[c.val]'c.isLt)]
  rfl

/-- Consecutive TDM source stations use their original LO launch label. -/
theorem tdmStation_seam (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool)
    (a b : Fin w.bits.length) (hab : a.val+1=b.val) (f : NativeFrame) :
    Tile.Construction.Passes.Fup.Links.Seam (placed f ((SourcePiece.tdmStation w j mode p a).moves
        f.turn))
      (placed f ((SourcePiece.tdmStation w j mode p b).moves f.turn)) := by
  intro x y hx hy
  rw [tdmStation_last] at hx
  rw [tdmStation_head] at hy
  cases hx
  cases hy
  refine NegativeShear.face_link f _ _ _ _ Tile.Checker.TreeStock.zp
    (NegativeShear.column_next a b hab) (Tile.Construction.Passes.Tdm.North.lo j mode p 3)
    (Tile.Construction.Passes.Tdm.ForkFamily.forkTile_launch j mode p) ?_
  have hd : Tile.Checker.TreeStock.zp.opposite=Tile.Checker.TreeStock.zm := by decide
  rw [hd]
  exact tdm_station_head_input j mode p (w.bits[b.val]'b.isLt)

/-- Every column of the original retained TDM word forms one serial list. -/
theorem tdmStations_serial (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool)
    (f : NativeFrame) (hL : 0 < w.bits.length) :
    Serial ((List.finRange w.bits.length).flatMap fun c =>
      placed f ((SourcePiece.tdmStation w j mode p c).moves f.turn)) ∧
      ∀ c : Fin w.bits.length, c.val+1=w.bits.length →
        ((List.finRange w.bits.length).flatMap fun d =>
          placed f ((SourcePiece.tdmStation w j mode p d).moves f.turn)).getLast?=
        (placed f ((SourcePiece.tdmStation w j mode p c).moves f.turn)).getLast? := by
  refine serial_blocks hL _ (fun c => tdmStation_serial w j mode p c f) ?_
    (fun a b hab => tdmStation_seam w j mode p a b hab f)
  intro c
  exact Tile.Construction.Passes.Fup.Links.ne_nil_of_head? (tdmStation_head w j mode p c f)

/-- The complete TDM return starts with its actual reset-tail entry. -/
theorem tdmRoute_head (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p : Bool)
    (f : NativeFrame) :
    (placed f ((SourcePiece.tdmRoute w j mode p).moves f.turn)).head?=
      some (f.place (Tile.Construction.Passes.Out.BtermLiftJ.P
          ((31,2,0)+Tile.Construction.Passes.Tdn.RouteJ.sh32 ((w.bits.length:ℤ)-1))),
        plainTile f.turn
            (GlueLift.liftTile (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mode p)
          (Tile.Construction.Passes.Tdn.RouteJ.headE
              Tile.Construction.Passes.Tdn.RouteJ.eT).t)) := by
  simp only [SourcePiece.moves,placed,List.head?_map]
  rw [Tile.Construction.Passes.Tdm.TdnParents.routeBody_head
      (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mode p) w.bits.length]
  rfl

/-- The original last TDM fork bonds to its own complete return body. -/
theorem tdmStations_route_seam (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool)
    (f : NativeFrame) (hL : 0 < w.bits.length) :
    Tile.Construction.Passes.Fup.Links.Seam ((List.finRange w.bits.length).flatMap fun c =>
      placed f ((SourcePiece.tdmStation w j mode p c).moves f.turn))
      (placed f ((SourcePiece.tdmRoute w j mode p).moves f.turn)) := by
  let c : Fin w.bits.length := ⟨w.bits.length-1,by omega⟩
  have hc : c.val+1=w.bits.length := by dsimp [c];omega
  intro a b ha hb
  rw [(tdmStations_serial w j mode p f hL).2 c hc,tdmStation_last] at ha
  rw [tdmRoute_head] at hb
  cases ha
  cases hb
  refine NegativeShear.face_link f _ _ _ _ Tile.Checker.TreeStock.yp
    (NegativeShear.column_route c hc)
        (Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling j mode p)
    (Tile.Construction.Passes.Tdm.ForkFamily.forkTile_reset j mode p) ?_
  have hd : Tile.Checker.TreeStock.yp.opposite=Tile.Checker.TreeStock.ym := by decide
  rw [hd,Tile.Construction.Passes.Tdm.TdnParents.routeBody_head_input]
  simp only [Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell,
      Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
    Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
        Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling]
  rw [show (",TDM" : String)=","++"TDM" from rfl]
  simp only [String.append_assoc]

/-- The complete original TDM pass includes all columns and its entire
emitted return body, with its original mode-specific labels. -/
theorem tdmPieces_serial (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool)
    (f : NativeFrame) (hL : 0 < w.bits.length) :
    Serial ((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdm j mode p⟩).flatMap fun P =>
      placed f (P.moves f.turn)) := by
  simp only [Tile.Construction.Arm.Passes.passPieces,List.flatMap_append,List.flatMap_map,
      List.flatMap_singleton]
  exact Tile.Construction.Passes.Fup.Links.serial_append_of_seam
      (tdmStations_serial w j mode p f hL).1
    (tdmRoute_serial w j mode p f (by omega)) (tdmStations_route_seam w j mode p f hL)

/-- The original scheduled context supplies the positive TDM word length. -/
theorem tdm_at_serial {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p : Bool) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.tdm j mode p⟩ f) :
    Serial ((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdm j mode p⟩).flatMap fun P =>
      placed f (P.moves f.turn)) := by
  apply tdmPieces_serial w j mode p f
  have hlen := hA.2.2.1
  have hp := Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n
  change w.bits.length=_ at hlen
  omega

/-- The repaired continuing deposit meets the original retained tail fork,
with its actual last-column placement and complete installed tile types. -/
theorem delayNew_tail_seam (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (h : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (hc : Tile.Construction.Passes.Delay.West.continuing run.key=true) (f : NativeFrame)
    (hL : 0 < run.word.bits.length) :
    Tile.Construction.Passes.Fup.Links.Seam (placed f ((SourcePiece.delayNew run h).moves f.turn))
      (placed f ((SourcePiece.delayTail run h hc).moves f.turn)) := by
  let a := Tile.Construction.Passes.Out.OutgoingSource.depositParams run h
  obtain ⟨ph,bit,first,final,hkey⟩ := h
  have hfin : final=false := by
    cases final <;> simp_all [Tile.Construction.Passes.Delay.West.continuing]
  subst final
  have hk : Tile.Construction.Passes.Delay.DepositRepairStock.key a=.deposit ph bit first
      false := hkey
  have htail : Tile.Checker.TreeStock.pos (-1+32*(run.word.bits.length:ℤ)) 8 5=
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          run.word.bits.length
        (run.word.bits.length-1)) (Tile.Checker.TreeStock.pos 31 8 5) := by
    rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega)]
    funext e
    fin_cases e <;> simp [Position.translate_apply,Tile.Checker.TreeStock.pos] <;> omega
  intro x y hx hy
  rw [delayNew_last] at hx
  rw [Tile.Construction.Passes.Delay.ReturnParents.delayTail_head] at hy
  cases hx
  cases hy
  apply physical_bond_sLink _ _
    ((Tile.Construction.Family.FrameAction.standard String).rotDir f.turn Tile.Checker.TreeStock.xm)
  · change nbr (f.place (Position.translate _
      (Tile.Construction.Passes.Delay.StageGeometry.pointPosition
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a)
          (Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex a))))) _= _
    rw [(Tile.Construction.Passes.Delay.DepositRepairContacts.continuing_last_geometry a ph bit
        first hk).1,htail]
    exact placed_neighbor f _ _ _ _ (by decide)
  · change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Passes.Delay.DepositRepairStock.newTile a f.turn
          (Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex a))
      (Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile f.turn
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile a.1 a.2.1
            (Tile.Construction.Passes.Delay.DepositRepairStock.key a))) _
    rw [(Tile.Construction.Passes.Delay.DepositRepairContacts.continuing_contact a f.turn ph bit
        first hk).2.2]
    exact Nat.zero_lt_one

/-- Every emitted move of a continuing deposit generation is linked,
including the real deletion of the old prefix before its retained tail. -/
theorem delayContinuingPieces_serial (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (ph : Nat) (bit first : Bool) (hk : run.key=.deposit ph bit first false)
    (f : NativeFrame) (hL : 0 < run.word.bits.length) :
    Serial ((Tile.Construction.Arm.Passes.delayPieces run).flatMap fun P =>
        placed f (P.moves f.turn)) := by
  let h : ∃ ph bit first final, run.key=.deposit ph bit first final := ⟨ph,bit,first,false,hk⟩
  have hc : Tile.Construction.Passes.Delay.West.continuing run.key=true := by rw [hk];rfl
  have he : Tile.Construction.Arm.Passes.delayEnd run=
      [SourcePiece.delayNew run h,SourcePiece.delayTail run h hc] := by
    unfold Tile.Construction.Arm.Passes.delayEnd
    split <;> simp_all [Tile.Construction.Passes.Delay.West.continuing]
    rename_i ph' hcase
    have hbad := hk.symm.trans hcase
    cases hbad
  simp only [Tile.Construction.Arm.Passes.delayPieces,he,List.flatMap_append,List.flatMap_map,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]
  refine Tile.Construction.Passes.Fup.Links.serial_append_of_seam (delayStations_serial run f hL).1
    (Tile.Construction.Passes.Fup.Links.serial_append_of_seam (delayNew_serial run h f)
      (Tile.Construction.Passes.Delay.ReturnParents.delayTail_serial run h hc f)
      (delayNew_tail_seam run h hc f hL)) ?_
  intro a b ha hb
  rw [List.head?_append,delayNew_head] at hb
  simp only [Option.some_or] at hb
  apply delayStations_new_seam run h f hL a b ha
  rw [delayNew_head]
  exact hb

/-- A live source return begins with its exact first complete prefix tile. -/
theorem delay_prefix_head (mode : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (k : Tile.Construction.Passes.Delay.Control.DKey)
    (hlive : k.live=true) (x y : ℤ) :
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece mode p k x y).head?=
      some (Tile.Checker.TreeStock.pos x (y+2) 0,
        Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile mode p k x y
          (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex x y k hlive)) := by
  have hp := Tile.Construction.Passes.Delay.StructuralRouteEntry.prefixPoints_pos x y k hlive
  have hpoint : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints x y k)
      (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex x y k hlive)=(x,y+2,0) :=
    Tile.Construction.Passes.Delay.StructuralRouteEntry.getElem_zero_of_head _ _
      (Tile.Construction.Passes.Delay.StructuralRouteEntry.prefixPoints_head x y k hlive) hp
  simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece,List.head?_map]
  rw [finRange_head hp]
  change some (Tile.Checker.TreeStock.pos
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point _
        (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex x y k hlive)).1
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point _
        (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex x y k hlive)).2.1
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point _
        (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex x y k hlive)).2.2,
    Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile mode p k x y
      (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex x y k hlive))=_
  rw [hpoint]

/-- The idle return starts at its actual complete reset-prefix tile. -/
theorem delayIdle_head (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun) (phase : Nat)
    (hk : run.key=.idle phase) (f : NativeFrame) :
    let x : ℤ := -1+32*(run.word.bits.length:ℤ)
    (placed f ((SourcePiece.delayIdle run phase hk).moves f.turn)).head?=
      some
          (f.place (Tile.Checker.TreeStock.pos x 2 0),
          Tile.Construction.Passes.Out.OutgoingSource.delayTile f.turn
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile run.mode run.parity
            (.idle phase) x 0
          (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex x 0 (.idle phase)
              rfl))) := by
  dsimp only
  have hr := delay_prefix_head run.mode run.parity (.idle phase) rfl
    (-1+32*(run.word.bits.length:ℤ)) 0
  simp only [SourcePiece.moves,placed,List.head?_map,
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece,List.head?_append,
        zero_sub,zero_add,
    hr,Option.some_or,Option.map_some]

/-- The actual last station hands its own final idle key to the original
return's first tile. -/
theorem delayStations_idle_seam (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (phase : Nat) (hk : run.key=.idle phase) (f : NativeFrame)
    (hL : 0 < run.word.bits.length) :
    Tile.Construction.Passes.Fup.Links.Seam ((List.finRange run.word.bits.length).flatMap fun c =>
      placed f ((SourcePiece.delayStation run c).moves f.turn))
      (placed f ((SourcePiece.delayIdle run phase hk).moves f.turn)) := by
  let c : Fin run.word.bits.length := ⟨run.word.bits.length-1,by omega⟩
  have hc : c.val+1=run.word.bits.length := by dsimp [c];omega
  let s := Engine.stateAt (.delay run.initial) run.word.bits c.val
  let b := run.word.bits[c.val]'c.isLt
  have hstate : run.finalState=(Tile.Construction.Passes.Delay.Control.delta s b).2 :=
    engine_finalState_last (.delay run.initial) run.word.bits c.val c.isLt hc
  have hkey : Tile.Construction.Passes.Delay.Control.keyOf
      (Tile.Construction.Passes.Delay.Control.delta s b).2=.idle phase := by
    rw [←hstate]
    exact hk
  have hlive : (Tile.Construction.Passes.Delay.Control.keyOf
      (Tile.Construction.Passes.Delay.Control.delta s b).2).live=true := by
    rw [hkey]
    rfl
  have hface := Tile.Construction.Passes.Delay.StructuralRouteEntry.station_fork_to_prefix run.mode
      run.parity s b hlive
  rw [Tile.Construction.Passes.Delay.StructuralRouteEntry.first_prefix_receives,hkey] at hface
  intro a d ha hd
  rw [(delayStations_serial run f hL).2 c hc,delayStation_last] at ha
  rw [delayIdle_head] at hd
  cases ha
  cases hd
  refine Tile.Construction.Passes.Delay.StationParents.delay_frame_sLink f _ _ _ _
      Tile.Checker.TreeStock.yp ?_
    (.resetStart run.mode run.parity (.live (.idle phase))) hface ?_
  · rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq c.isLt]
    funext e
    fin_cases e <;> simp [nbr,Position.translate_apply,Tile.Checker.TreeStock.pos,
      Tile.Checker.TreeStock.yp,Direction.step,AxisSign.coefficient,Pi.single_apply] <;> omega
  · have he : Tile.Checker.TreeStock.yp.opposite=Tile.Checker.TreeStock.ym := by decide
    rw [he]
    exact Tile.Construction.Passes.Delay.StructuralRouteEntry.first_prefix_receives run.mode
        run.parity (.idle phase)
      rfl (-1+32*(run.word.bits.length:ℤ)) 0

/-- All original idle-generation moves, including its full return, form
one serial list with no additional route or registration assumption. -/
theorem delayIdlePieces_serial (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (phase : Nat)
    (hk : run.key=.idle phase) (f : NativeFrame) (hL : 0 < run.word.bits.length) :
    Serial ((Tile.Construction.Arm.Passes.delayPieces run).flatMap fun P =>
        placed f (P.moves f.turn)) := by
  have he : Tile.Construction.Arm.Passes.delayEnd run=[SourcePiece.delayIdle run phase hk] := by
    unfold Tile.Construction.Arm.Passes.delayEnd
    split
    · rename_i ph hcase
      have hphase : ph=phase := Tile.Construction.Passes.Delay.Control.DKey.idle.inj
          (hcase.symm.trans hk)
      subst ph
      rfl
    · rename_i ph bit first final hcase
      cases hcase.symm.trans hk
    · rename_i hcase
      cases hcase.symm.trans hk
  simp only [Tile.Construction.Arm.Passes.delayPieces,he,List.flatMap_append,List.flatMap_map,
    List.flatMap_singleton]
  exact Tile.Construction.Passes.Fup.Links.serial_append_of_seam (delayStations_serial run f hL).1
    (Tile.Construction.Passes.Delay.ReturnParents.delayIdle_serial run phase hk f)
    (delayStations_idle_seam run phase hk f hL)

/-- Every complete DELAY generation retains the original emitted list,
including dormant station-only, idle, continuing, and final branches. -/
theorem delayPieces_serial (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (f : NativeFrame)
    (hL : 0 < run.word.bits.length) :
    Serial ((Tile.Construction.Arm.Passes.delayPieces run).flatMap fun P =>
        placed f (P.moves f.turn)) := by
  cases hk : run.key with
  | idle ph => exact delayIdlePieces_serial run ph hk f hL
  | deposit ph bit first final =>
    cases final with
    | false => exact delayContinuingPieces_serial run ph bit first hk f hL
    | true => exact delayFinalPieces_serial run ph bit first hk f hL
  | dormant =>
    have he : Tile.Construction.Arm.Passes.delayEnd run=[] := by
      unfold Tile.Construction.Arm.Passes.delayEnd
      split <;> simp_all
    simpa only [Tile.Construction.Arm.Passes.delayPieces,he,List.flatMap_append,List.flatMap_map,
      List.flatMap_nil,List.append_nil] using (delayStations_serial run f hL).1

/-- The original scheduled DELAY context supplies every complete
generation's positive word length; no branch premise remains. -/
theorem delay_at_serial {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨run.word,.delay run⟩
        f) :
    Serial ((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap fun P =>
      placed f (P.moves f.turn)) := by
  apply delayPieces_serial run f
  have hlen := hA.2.2.1
  have hp := Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n
  change run.word.bits.length=_ at hlen
  omega

/-- LIFT emits its one complete native pass when its installed final key
exists, and no move otherwise. No additional physical seam is introduced. -/
theorem liftPieces_serial (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (f : NativeFrame) (hw : w.bits ≠ []) :
    Serial ((Tile.Construction.Arm.Passes.liftPieces w p).flatMap fun P =>
        placed f (P.moves f.turn)) := by
  classical
  unfold Tile.Construction.Arm.Passes.liftPieces
  split_ifs with h
  · simp only [List.flatMap_singleton]
    exact lift1_serial w p h.choose h.choose_spec f hw
  · exact Tile.Construction.Intake.DeliveryLinks.serial_nil

/-- The scheduled OUT word keeps its exact CBP frame. The turn equation
is the datum carried by O_at and arm_at, rather than a consequence of At alone. -/
theorem out_at_serial {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hs : root.frame.turn.val=s%4)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.out side odd⟩ f) :
    Serial ((Tile.Construction.Arm.Passes.passPieces ⟨w,.out side odd⟩).flatMap fun P =>
      placed f (P.moves f.turn)) := by
  classical
  by_cases he : Nonempty (Tile.Construction.Passes.Out.OutgoingSource.OutExit w side odd)
  · have hf := Tile.Construction.Arm.Geometry.at_frameCompatible
      (P := SourcePiece.outExtra w side odd (Classical.choice he)) hs hA
    exact outPieces_serial w side odd f hf
  · simpa only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.outPieces,
      dif_neg he,
      List.flatMap_nil] using Tile.Construction.Intake.DeliveryLinks.serial_nil

/-- Every complete scheduled source pass is serial. Both additional data
already belong to the actual arm contract: canonical seed counters and
O_at's root-turn equation. No ambient or future registration is required. -/
theorem pass_at_serial {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (ctx : Tile.Construction.Passes.Out.OutgoingSource.RunContext) (f : NativeFrame)
    (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hs : root.frame.turn.val=s%4)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ctx f) :
    Serial ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap fun P =>
        placed f (P.moves f.turn)) := by
  obtain ⟨w,k⟩ := ctx
  cases k with
  | out side odd => exact out_at_serial w side odd f hs hA
  | lift1 p => exact liftPieces_serial w p f (at_bits_nonempty hA)
  | copy p pass mode =>
    simpa only [Tile.Construction.Arm.Passes.passPieces,List.flatMap_singleton] using
      copy_at_serial w p pass mode f hA
  | travel p mode => exact travel_at_serial w p mode f hcb hA
  | delay run =>
    have he := Tile.Construction.Arm.Passes.at_delay hA run rfl
    have hw : w=run.word := congrArg Tile.Construction.Passes.Out.OutgoingSource.RunContext.word he
    subst w
    exact delay_at_serial run f hA
  | tdm j mode p => exact tdm_at_serial w j mode p f hA
  | tdn j p => exact tdn_at_serial w j p f hA

#check @pass_at_serial
#print axioms pass_at_serial

#print axioms delay_at_serial
#print axioms delayIdle_head
#print axioms delayStations_idle_seam

#print axioms delayNew_tail_seam
#print axioms delayContinuingPieces_serial

#print axioms tdm_at_serial
#print axioms tdn_at_serial

#print axioms tdmStation_serial
#print axioms tdnStation_serial
#print axioms delayStations_new_seam
#print axioms delayNew_serial
#print axioms delayStations_serial
#print axioms Travel.finalState_last
#print axioms Travel.station_next_bonds
#print axioms Travel.station_route_bonds
#print axioms travelStation_seam
#check @travelPieces_serial
#print axioms travelPieces_serial
#check @travel_at_serial
#print axioms travel_at_serial
#print axioms travelStation_serial
#print axioms travelRoute_serial
#check @outPieces_serial
#print axioms outPieces_serial
#print axioms native_bond_link
#print axioms copy_at_serial
#print axioms outTrace_next
#print axioms outTrace_last
#print axioms lift1_serial
#print axioms copy_serial
end
end Tile.Construction.Arm.Parents
