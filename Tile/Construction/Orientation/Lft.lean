/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.Cone
import Tile.Construction.Orientation.ResidueGate
import Tile.Construction.Passes.Lift.LftCopyReceiver
import Tile.Construction.Passes.Lift.LftCopyRegistration
import Tile.Construction.Travel.TrvStationRegistration
import Tile.Construction.Passes.Tdn.RouteReceiving
import Tile.Construction.Family.FirstLNReceiver
import Tile.Construction.Family.FSideLft
import Tile.Construction.Travel.CopyTravelSeam

/-!
Row 22 cone block: the whole LIFT1/COPY family in every star frame.
Source pin: b9ee7e6bb1e2ff7643827f4322d5941d0f6856c1.
Row 22: the complete original LIFT1/COPY family in every frozen frame.
-/

set_option autoImplicit false

namespace Tile.Construction.Orientation.Lft

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)
open Tile.Construction.Family.FOrientCore (OrientedBy)
open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity
abbrev rot := Tile.Construction.Travel.TrvStationOrient.rot

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- All original LIFT1/COPY tiles in every outer frame. -/
abbrev Src := Fin 4 × {t : PhysicalTile 3 String // t ∈
                        Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock}

noncomputable def input0 (s : Src) : Direction 3 :=
  Classical.choose (Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented s.2.val
      s.2.property)

theorem input_spec (s : Src) :
    OrientedBy RecvLft s.2.val (input0 s) ∧ (s.2.val (input0 s)).isSome = true :=
  Classical.choose_spec (Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented s.2.val
      s.2.property)

def tileRaw (s : Src) : PhysicalTile 3 String := Tile.Construction.Frames.Frozen.tile s.1 s.2.val

noncomputable def input (s : Src) : Direction 3 := rot s.1 (input0 s)

theorem input0_eq_of_oriented (s : Src) (i : Direction 3)
    (h : OrientedBy RecvLft s.2.val i) : input0 s = i := by
  classical
  by_contra different
  obtain ⟨L,hL⟩ := Option.isSome_iff_exists.mp (input_spec s).2
  have h1 := (input_spec s).1.1 L hL
  have h2 := h.2 (input0 s) L hL different
  have impossible := Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_functional _ _ _ h1 h2
  exact Direction.opposite_ne_self (input0 s) impossible.symm

theorem input_eq_of_oriented (s : Src) (i : Direction 3)
    (h : OrientedBy RecvLft s.2.val i) : input s = rot s.1 i := by
  unfold input
  rw [input0_eq_of_oriented s i h]

theorem hin (s : Src) : (tileRaw s (input s)).isSome = true := by
  simp only [tileRaw,input,Tile.Construction.Frames.Frozen.tile_apply,rot,
      Tile.Construction.Travel.TrvStationOrient.rot,
    Equiv.symm_apply_apply,Option.isSome_map]
  exact (input_spec s).2

/-- The port label carries none of the paint triggers. -/
private theorem port_clean_L : 'L' ∉ Tile.Construction.Labels.DRPString.portLabel.toList := by
  unfold Tile.Construction.Labels.DRPString.portLabel
  decide
private theorem port_clean_T : 'T' ∉ Tile.Construction.Labels.DRPString.portLabel.toList := by
  unfold Tile.Construction.Labels.DRPString.portLabel
  decide
private theorem port_clean_tilde : '~' ∉ Tile.Construction.Labels.DRPString.portLabel.toList := by
  unfold Tile.Construction.Labels.DRPString.portLabel
  decide

private theorem clean_of {s : String} (h1 : 'L' ∉ s.toList) (h2 : 'T' ∉ s.toList)
    (h3 : '~' ∉ s.toList) : ∀ c ∈ s.toList, c ≠ 'L' ∧ c ≠ 'T' ∧ c ≠ '~' := by
  intro c hc
  exact ⟨fun h => h1 (h ▸ hc), fun h => h2 (h ▸ hc), fun h => h3 (h ▸ hc)⟩

/-- The port label is a clean literal: unpainting changes nothing. -/
private theorem unpaint_portLabel :
    Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint
        Tile.Construction.Labels.DRPString.portLabel =
        Tile.Construction.Labels.DRPString.portLabel := by
  have hclean := clean_of port_clean_L port_clean_T port_clean_tilde
  change String.ofList (Tile.Construction.Passes.Lift.LftCopyGrammar.unpaintChars
      Tile.Construction.Labels.DRPString.portLabel.toList) =
    Tile.Construction.Labels.DRPString.portLabel
  rw [← List.append_nil (Tile.Construction.Labels.DRPString.portLabel.toList),
    Tile.Construction.Passes.Lift.LftCopyGrammar.unpaintChars_clean_append _ [] hclean]
  have hnil : Tile.Construction.Passes.Lift.LftCopyGrammar.unpaintChars ([] : List Char) = [] := by
    simp only [Tile.Construction.Passes.Lift.LftCopyGrammar.unpaintChars]
  rw [hnil, List.append_nil, String.ofList_toList]

private theorem port_not_recvLft : ¬ RecvLft Tile.Construction.Labels.DRPString.portLabel zp := by
  intro h
  have hu : Tile.Construction.Passes.Lift.Lft1LabelDir.RecvL
      (Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint
          Tile.Construction.Labels.DRPString.portLabel) zp :=
    h.elim Tile.Construction.Passes.Lift.LftCopyGrammar.recvLift_unpaint
        Tile.Construction.Passes.Lift.LftCopyGrammar.recvCopy_unpaint
  have fixed : Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint
      Tile.Construction.Labels.DRPString.portLabel =
      Tile.Construction.Labels.DRPString.portLabel := unpaint_portLabel
  rw [fixed] at hu
  rcases hu with ⟨g,hg,hs,hd⟩ | ⟨p,k,l,hl,hs,_⟩
  · rcases Tile.Construction.Family.FReceivingCompat.lft_station_marker g hg with hL | ⟨hm,_,_,_⟩
    · rw [hs] at hL
      exact (by decide : 'L' ∉ Tile.Construction.Labels.DRPString.portLabel.toList) hL
    · exact (by decide : (zp : Direction 3) ≠ ym) (hd.symm.trans hm)
  · have hL := Tile.Construction.Family.FReceivingCompat.lft_route_hasL p k l hl
    rw [hs] at hL
    exact (by decide : 'L' ∉ Tile.Construction.Labels.DRPString.portLabel.toList) hL

private theorem framed_input_not_port {t : PhysicalTile 3 String} {i : Direction 3}
    (hT : OrientedBy RecvLft t i) (f : Fin 4) :
    ¬ Tile.Construction.Orientation.Cone.PortFace (Tile.Construction.Frames.Frozen.tile f t)
        (rot f i) := by
  rintro ⟨hz,L,hL,⟨k,hk⟩⟩
  have hi : i = zp := by
    have h := congrArg (Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow f.val)).symm hz
    simpa only [rot,Tile.Construction.Travel.TrvStationOrient.rot,Equiv.symm_apply_apply,
      Tile.Construction.Orientation.ResidueGate.symm_zp] using h
  rw [← hz,Tile.Construction.Frames.Frozen.tile_apply] at hL
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp hL
  have haf : t i = some a := by
    simpa only [rot,Tile.Construction.Travel.TrvStationOrient.rot,Equiv.symm_apply_apply] using ha
  have hr := hT.1 a haf
  rw [hk,Tile.Construction.Orientation.ResidueGate.port_eq] at he
  have portSafe : Tile.Construction.Travel.TrvComponentOrient.FrameSafe
      Tile.Construction.Labels.DRPString.portLabel := by
    left
    have htail : Tile.Construction.Travel.TrvStationOrient.EndsBr "HEAD,3]]]" := by
      unfold Tile.Construction.Travel.TrvStationOrient.EndsBr
      decide
    have hbr : Tile.Construction.Travel.TrvStationOrient.EndsBr
        (Tile.Construction.Family.ProbeTailOwnForeign.loQ6 ++ "HEAD,3]]]") :=
      Tile.Construction.Travel.TrvStationOrient.endsBr_append _ _ htail
    rwa [Tile.Construction.Family.ProbeTailOwnForeign.portLabel_split]
  have same := (Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_safe _ _ hr) portSafe he).2
  apply port_not_recvLft
  simpa only [same,hi] using hr

theorem hinOK (s : Src) : ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s) :=
  framed_input_not_port (input_spec s).1 s.1

theorem star_mem (s : Src) : tileRaw s ∈ starInventory.stock := by
  change Tile.Construction.Frames.Frozen.tile s.1 s.2.val ∈ starInventory.stock
  rw [← Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
  exact Tile.Construction.Intake.DeliveryPrefixStock.lft_mem_star s.1 s.2.val s.2.property

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨L,hL⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [Tile.Construction.Orientation.Projection.mem_nonblankStock_iff]
  exact ⟨star_mem s,Tile.Construction.Orientation.Projection.nonblank_of_face _ _ _ hL⟩

noncomputable def tile (s : Src) : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile :=
  ⟨tileRaw s,tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

def SameBlock (u : PhysicalTile 3 String) : Prop :=
  ∃ (f : Fin 4) (t : PhysicalTile 3 String),
    t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock ∧
        Tile.Construction.Frames.Frozen.tile f t = u

/-- The actual full first TRAVEL station tile, with its receiving face. -/
def TRVChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (f : Fin 4) (p : Parity) (mu : Bool),
    Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvReader.readerTile p
      (Tile.Construction.Travel.TrvControl.initial (if mu then .T else .D)) false .lu) = u ∧
      e.opposite = zm

def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨ TRVChild u e

theorem sameBlock_neighbour (s : Src) (u : PhysicalTile 3 String) (e : Direction 3)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileRaw s) u e)
    (he : e ≠ input s) (hu : SameBlock u) :
    ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s' := by
  obtain ⟨f,t,ht,htile⟩ := hu
  let child : Src := ⟨f,⟨t,ht⟩⟩
  obtain ⟨L,h1,h2⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  have h2' : Tile.Construction.Frames.Frozen.tile f t e.opposite = some L := by
    rw [htile]
    exact h2
  have direction : e.opposite = input child :=
    (Tile.Construction.Family.FOrientCore.framed
        Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_functional
      Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_safe (input_spec s).1
          (input_spec child).1
      s.1 f e L h1 h2' he).2
  exact ⟨child,htile,direction⟩

theorem case_of_outputs (s : Src)
    (outputs : ∀ (u : PhysicalTile 3 String) (e : Direction 3),
      u ∈ starInventory.stock →
      0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u
          e →
      e ≠ input s → SameBlock u ∨ TRVChild u e) : Case s := by
  intro u e hu hpos
  by_cases he : e = input s
  · exact Or.inl he
  · rcases outputs u e hu hpos he with hs | hx
    · exact Or.inr (Or.inl (sameBlock_neighbour s u e hpos he hs))
    · exact Or.inr (Or.inr hx)

/-! ## Original source witnesses

The four local constructors below are the original private SourceInput
cases of Tile.Construction.Passes.Lift.LftCopyReceiver, retaining all their membership witnesses.
They are used only to dispatch the proof for the full-stock Src above.
-/

open Tile.Construction.Passes.Lift.Lift1J (Ent ents relabel inLab tag spellG spellG2)
open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState)
open Tile.Construction.Passes.Lift.LftCopyGrammar (copyStationTile copyRouteTile recvLft_functional)

private theorem allE_eq_actual :
    Tile.Construction.Passes.Lift.Lift1RouteJ.allE =
      Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE ++
          [Tile.Construction.Passes.Lift.Lift1RouteJ.luE] := by
  simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.allE,
    Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE,List.append_assoc]

private theorem actual_sub_all (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE) :
    en ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.allE := by
  rw [allE_eq_actual]
  exact List.mem_append_left _ hen

private theorem copy_station_input (p : Parity) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b b) : en.t en.ind = some (inLab en) :=
  Tile.Construction.Passes.Lift.Lift1J.inFace_some ((Tile.Construction.Passes.Lift.Lift1J.allShapes
      p b b).ent en hen).1

private theorem copy_station_input_face (p : Parity) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b b) :
    Tile.Construction.Passes.Lift.LftCopyGrammar.StationFace p b
        (tag p identityState b (inLab en)) :=
  ⟨en,hen,en.ind,by simp only [relabel,copy_station_input p b en hen,Option.map_some]⟩

private theorem copy_station_input_recv (p : Parity) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b b) :
    Tile.Construction.Passes.Lift.Lift1J.recvTile (tag p identityState b (inLab en)) =
      some (relabel (tag p identityState b) en.t) ∧
      Tile.Construction.Passes.Lift.Lift1J.dirG (tag p identityState b (inLab en)) = en.ind := by
  apply Tile.Construction.Passes.Lift.Lift1J.recv_in p identityState b
      (Tile.Construction.Passes.Lift.Lift1J.allShapes p b _)
  simpa only [Tile.Construction.Passes.Lift.CopyFamily.identity_written] using hen

private theorem route_input_face (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.allE) :
    Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace
        (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) :=
  ⟨en,hen,en.ind,Tile.Construction.Passes.Lift.Lift1RouteJ.inFaceR en
      (Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all en hen).1⟩

private inductive Native where
  | liftStation (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State) (b : Bool)
      (en : Ent) (hen : en ∈ ents p b (Tile.Construction.Passes.Lift.Lft1Control.written s b))
  | liftRoute (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
      (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
          (hen : en ∈ Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE)
  | copyStation (p : Parity) (j : Pass) (mu : Mode) (b : Bool)
      (en : Ent) (hen : en ∈ ents p b b)
  | copyRoute (p : Parity) (j : Pass) (mu : Mode)
      (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
          (hen : en ∈ Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE)

private def Native.tile : Native → PhysicalTile 3 String
  | .liftStation p s b en _ => Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s b en
  | .liftRoute p k en _ => Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p k en
  | .copyStation p j mu b en _ => copyStationTile p j mu b en
  | .copyRoute p j mu en _ => copyRouteTile p j mu en
private def Native.label : Native → String
  | .liftStation p s b en _ => spellG (tag p s b (inLab en))
  | .liftRoute p k en _ => Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k
                              (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)
  | .copyStation p j mu b en _ => spellG2 j mu (tag p identityState b (inLab en))
  | .copyRoute p j mu en _ => Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
                                  (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu)
      (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)
private def Native.dir : Native → Direction 3
  | .liftStation _ _ _ en _ => en.ind
  | .liftRoute _ _ en _ => en.ind
  | .copyStation _ _ _ _ en _ => en.ind
  | .copyRoute _ _ _ en _ => en.ind

private theorem Native.input (a : Native) : a.tile a.dir = some a.label := by
  cases a with
  | liftStation p s b en hen =>
    have hin := Tile.Construction.Passes.Lift.Lift1J.inFace_some
        ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b _).ent en hen).1
    simp only
        [Native.tile,Native.dir,Native.label,
        Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_eq,relabel,hin,
      Option.map_some]
  | liftRoute p k en hen =>
    have hin := Tile.Construction.Passes.Lift.Lift1RouteJ.inFaceR en
      (Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all en (actual_sub_all en hen)).1
    simp only
        [Native.tile,Native.dir,Native.label,Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile,
        relabel,hin,
      Option.map_some]
  | copyStation p j mu b en hen =>
    simp only [Native.tile,Native.dir,Native.label,copyStationTile,relabel,
      copy_station_input p b en hen,Option.map_some]
  | copyRoute p j mu en hen =>
    have hin := Tile.Construction.Passes.Lift.Lift1RouteJ.inFaceR en
      (Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all en (actual_sub_all en hen)).1
    simp only [Native.tile,Native.dir,Native.label,copyRouteTile,relabel,hin,Option.map_some]

private theorem Native.receiving (a : Native) : RecvLft a.label a.dir := by
  cases a with
  | liftStation p s b en hen =>
    have hin := Tile.Construction.Passes.Lift.Lift1J.inFace_some
        ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b _).ent en hen).1
    refine Or.inl (Or.inl ⟨_,⟨p,s,b,en,hen,en.ind,?_⟩,rfl,?_⟩)
    · simp only [relabel,hin,Option.map_some]
    · exact (Tile.Construction.Passes.Lift.Lift1J.recv_in p s b
        (Tile.Construction.Passes.Lift.Lift1J.allShapes p b _) en hen).2
  | liftRoute p k en hen =>
    have all := actual_sub_all en hen
    exact Or.inl (Or.inr ⟨p,k,_,route_input_face en all,rfl,
      (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p k en all).2⟩)
  | copyStation p j mu b en hen =>
    exact Or.inr (Or.inl ⟨p,j,mu,b,_,copy_station_input_face p b en hen,rfl,
      (copy_station_input_recv p b en hen).2⟩)
  | copyRoute p j mu en hen =>
    have all := actual_sub_all en hen
    exact Or.inr (Or.inr ⟨p,j,mu,_,route_input_face en all,rfl,
      (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p .D en all).2⟩)

private theorem Native.member (a : Native) :
    a.tile ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock := by
  cases a with
  | liftStation p s b en hen =>
    rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_left
    rw [Tile.Construction.Passes.Lift.Lft1Shear.lift1Family,
        Tile.Construction.Family.Family.stock_union]
    exact Finset.mem_union_left _
        (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_mem_station p s b en hen)
  | liftRoute p k en hen =>
    rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_left
    rw [Tile.Construction.Passes.Lift.Lft1Shear.lift1Family,
        Tile.Construction.Family.Family.stock_union]
    exact Finset.mem_union_right _
      (Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.lift_route_mem p k en hen)
  | copyStation p j mu b en hen =>
    exact Tile.Construction.Passes.Lift.LftCopyGrammar.copy_mem_lft _
      (Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.station_mem p j mu b en hen)
  | copyRoute p j mu en hen =>
    exact Tile.Construction.Passes.Lift.LftCopyGrammar.copy_mem_lft _
      (Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.route_mem p j mu en hen)

private theorem Native.of_member (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) : ∃ a : Native, t =
        a.tile := by
  rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.stock_union,Finset.mem_union] at ht
  rcases ht with hl | hc
  · rw [Tile.Construction.Passes.Lift.Lft1Shear.lift1Family,
      Tile.Construction.Family.Family.stock_union,Finset.mem_union] at hl
    rcases hl with hs | hr
    · obtain ⟨p,s,b,en,hen,he⟩ := Tile.Construction.Passes.Lift.Lft1StationOrient.mem_station_cases
        t hs
      exact ⟨.liftStation p s b en hen,he⟩
    · obtain ⟨p,k,en,hen,he⟩ :=
        Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.lift_route_cases t hr
      exact ⟨.liftRoute p k en hen,he⟩
  · rcases Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.copy_cases t hc with
      ⟨p,j,mu,b,en,hen,he⟩ | ⟨p,j,mu,en,hen,he⟩
    · exact ⟨.copyStation p j mu b en hen,he⟩
    · exact ⟨.copyRoute p j mu en hen,he⟩

private theorem Native.oriented (a : Native) :
    OrientedBy RecvLft a.tile a.dir := by
  obtain ⟨i,oriented,_⟩ := Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented a.tile
      a.member
  by_cases same : a.dir = i
  · simpa only [same] using oriented
  · have outgoing := oriented.2 a.dir a.label a.input same
    have absurd := recvLft_functional a.label a.dir a.dir.opposite a.receiving outgoing
    exact (Direction.opposite_ne_self a.dir absurd.symm).elim

/-! ## The actual COPY3-to-TRAVEL handoff -/

namespace Boundary

def travelFirst (p : Parity) (mu : Bool) : PhysicalTile 3 String :=
  Tile.Construction.Travel.TrvReader.readerTile p.flip
    (Tile.Construction.Travel.TrvControl.initial (if mu then .T else .D)) false .lu

theorem trv_lu_receiver_framed
    (p : Parity) (s : Tile.Construction.Travel.TrvControl.State)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock) (f g : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile g u zm =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvReader.readerTile p s
          false .lu) zm) :
    Tile.Construction.Frames.Frozen.tile g u =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvReader.readerTile p s
          false .lu) := by
  obtain ⟨en,hhead,_,htile⟩ :=
    (Tile.Construction.Travel.J.allShapesT p false (Tile.Construction.Travel.TrvControl.written s
        false)).head
  have hen : en ∈ Tile.Construction.Travel.J.entsT p false
      (Tile.Construction.Travel.TrvControl.written s false) :=
    List.mem_of_mem_head? hhead
  have hind : en.ind = zm := by
    by_contra hne
    have hface : Tile.Construction.Passes.Lift.Lift1J.relabel
        (Tile.Construction.Travel.J.tag p s false) en.t zm =
        some (Tile.Construction.Travel.J.GLab.rdr p s (.lo false 3)) := by
      rw [htile]
      rfl
    have hout := Tile.Construction.Travel.TrvStationOrient.face_out p s false en hen zm
      (Tile.Construction.Travel.J.GLab.rdr p s (.lo false 3)) hface (Ne.symm hne)
    have impossible : zm = zp := hout
    exact (by decide : zm ≠ zp) impossible
  have hsame : Tile.Construction.Travel.TrvStationOrient.strTile p s false en =
      Tile.Construction.Travel.TrvReader.readerTile p s false .lu := by
    simpa only [Tile.Construction.Travel.TrvStationOrient.strTile,htile,
        Tile.Construction.Travel.J.roleL] using
      (Tile.Construction.Travel.J.readerTile_eqT p s false .lu).symm
  have hrot : Tile.Construction.Travel.TrvStationOrient.rot f en.ind = zm := by
    rw [hind]
    fin_cases f <;> rfl
  have h := Tile.Construction.Travel.TrvStationRegistration.star_station_framed
    p s false en hen u hu f g (by simpa only [hrot,hsame] using face)
  simpa only [hsame] using h

theorem copy1_trv_receiver (p : Parity) (mu : Bool) (f : Fin 4)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 1 mu))) :
    u = Tile.Construction.Frames.Frozen.tile f (travelFirst p mu) := by
  have hbase : travelFirst p mu zm = some (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 1
      mu) :=
    Tile.Construction.Travel.CopyTravelSeam.copy1_launch p mu false
  have hrot : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow f.val)).symm zm = zm := by
    fin_cases f <;> rfl
  have htarget : Tile.Construction.Frames.Frozen.tile f (travelFirst p mu) zm =
      some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 1 mu)) := by
    rw [Tile.Construction.Frames.Frozen.tile_apply,hrot,hbase]
    rfl
  have h := trv_lu_receiver_framed p.flip
    (Tile.Construction.Travel.TrvControl.initial (if mu then .T else .D)) u hu f 0
    (by simpa only [Tile.Construction.Frames.Frozen.tile_zero,travelFirst] using face.trans
            htarget.symm)
  simpa only [Tile.Construction.Frames.Frozen.tile_zero,travelFirst] using h

end Boundary

/-! ## The original route outputs and the two internal launch seams -/

private theorem rot_opp (f : Fin 4) (d : Direction 3) :
    rot f d.opposite = (rot f d).opposite :=
  Tile.Construction.Family.OwnedFrame.turnJ_opp f d

private theorem rot_zm (f : Fin 4) : rot f zm = zm := by
  fin_cases f <;> rfl

private theorem rot_zp (f : Fin 4) : rot f zp = zp := by
  fin_cases f <;> rfl

private theorem lift_route_mem (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE) :
    Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p k en ∈
        Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock := by
  rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.stock_union]
  apply Finset.mem_union_left
  rw [Tile.Construction.Passes.Lift.Lft1Shear.lift1Family,
      Tile.Construction.Family.Family.stock_union]
  exact Finset.mem_union_right _
    (Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.lift_route_mem p k en hen)

private theorem copy_route_mem (p : Parity) (j : Pass) (mu : Mode)
    (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE) :
    copyRouteTile p j mu en ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock :=
  Tile.Construction.Passes.Lift.LftCopyGrammar.copy_mem_lft _
    (Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.route_mem p j mu en hen)

private theorem fibre_block (f : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock)
    (d : Direction 3) (L : String) (u : PhysicalTile 3 String)
    (hu : u ∈ starInventory.stock)
    (hf : starInventory.fibre (rot f d) (some (Tile.Construction.Frames.Frozen.label f L)) =
      {Tile.Construction.Frames.Frozen.tile f t})
    (hface : u (rot f d) = some (Tile.Construction.Frames.Frozen.label f L)) : SameBlock u := by
  have member : u ∈ starInventory.fibre (rot f d)
      (some (Tile.Construction.Frames.Frozen.label f L)) := by
    rw [Tile.Construction.Family.Inventory.mem_fibre]
    exact ⟨hu,hface⟩
  rw [hf,Finset.mem_singleton] at member
  exact ⟨f,t,ht,member.symm⟩

private theorem annotated_head (pred : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (moves : List Tile.Construction.Passes.Lift.Lift1J.MoveL) (en : Ent)
    (head : (Tile.Construction.Passes.Lift.Lift1J.annotate pred moves).head? = some en) :
    en.ind = Tile.Construction.Passes.Lift.Lift1J.dirTo en.c pred := by
  cases moves with
  | nil => cases head
  | cons m rest =>
    simp only [Tile.Construction.Passes.Lift.Lift1J.annotate,List.head?_cons,Option.some.injEq]
        at head
    subst en
    rfl

private theorem station_head_input (p : Parity) (b w : Bool) (en : Ent)
    (head : (ents p b w).head? = some en) (cell : en.c = (-1, 1, 1)) :
    en.ind = zm := by
  have h := annotated_head Tile.Construction.Passes.Lift.Lift1J.parentC
      (Tile.Construction.Passes.Lift.Lift1J.stationL p b w) en head
  rw [cell] at h
  exact h.trans (by decide)

private theorem copy_lu_mem (p : Parity) (pass : Pass) (mu : Mode) :
    Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p pass mu ∈
        Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock := by
  obtain ⟨en,head,_,tile⟩ := (Tile.Construction.Passes.Lift.Lift1J.allShapes p false false).head
  have full : copyStationTile p pass mu false en =
      Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p pass mu := by
    rw [copyStationTile,tile]
    rfl
  rw [← full]
  exact Tile.Construction.Passes.Lift.LftCopyGrammar.copy_mem_lft _
    (Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.station_mem p pass mu false en
      (List.mem_of_mem_head? head))

private theorem copy_lu_fibre (f : Fin 4) (p : Parity) (pass : Pass) (mu : Mode) :
    starInventory.fibre (rot f zm)
      (some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.CopyFamily.copySpell pass mu
        (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell (.lo p identityState 3))))) =
      {Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p
          pass mu)} := by
  obtain ⟨en,head,cell,tile⟩ := (Tile.Construction.Passes.Lift.Lift1J.allShapes p false false).head
  have direction := station_head_input p false false en head cell
  have label : spellG2 pass mu (tag p identityState false (inLab en)) =
      Tile.Construction.Passes.Lift.CopyFamily.copySpell pass mu
        (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell (.lo p identityState 3)) := by
    rw [inLab,tile,direction]
    rfl
  have full : copyStationTile p pass mu false en =
      Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p pass mu := by
    rw [copyStationTile,tile]
    rfl
  have h := Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_station p pass mu
      false en
    (List.mem_of_mem_head? head) f
  rw [direction,label,full] at h
  exact h

private theorem lift_launch_fibre (f : Fin 4) (p : Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    starInventory.fibre (rot f zm)
      (some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p key))) =
      {Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU
          p.flip 0 (decide (key = .T)))} := by
  have same := Option.some.inj (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU_zm p key)
  change Tile.Construction.Passes.Lift.CopyFamily.copySpell 0 _
    (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell (.lo p.flip identityState 3)) =
      Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p key at same
  rw [← same]
  exact copy_lu_fibre f p.flip 0 _

private theorem copy0_launch_fibre (f : Fin 4) (p : Parity) (mu : Mode) :
    starInventory.fibre (rot f zm)
      (some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 0 mu))) =
      {Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU
          p.flip 1 mu)} := by
  have same := Option.some.inj (Tile.Construction.Passes.Lift.PaintLiftCopy.copyLU_zm_lift3 p mu)
  change Tile.Construction.Passes.Lift.CopyFamily.copySpell 1 mu
    (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell (.lo p.flip identityState 3)) =
      Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 0 mu at same
  have h := copy_lu_fibre f p.flip 1 mu
  rw [same] at h
  exact h

private theorem route_output (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE)
    (d : Direction 3) (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (hl : en.t d = some l) (he : d ≠ en.ind) :
    (∃ n ∈ Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE,
      d = n.ind.opposite ∧ l = Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR n) ∨
      (d = zp ∧ l = .launch) := by
  rcases (Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all en (actual_sub_all en hen)).2 d with
    hb | hi | ⟨n,hn,hd,hface⟩
  · rw [hl] at hb
    cases hb
  · exact (he hi).elim
  · have hs : l = Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR n :=
      Option.some.inj (hl.symm.trans hface)
    rw [allE_eq_actual] at hn
    rcases List.mem_append.mp hn with hn | hn
    · exact Or.inl ⟨n,hn,hd,hs⟩
    · have hn : n = Tile.Construction.Passes.Lift.Lift1RouteJ.luE := List.mem_singleton.mp hn
      subst n
      exact Or.inr ⟨hd,hs⟩

private theorem lift_route_output (p : Parity) (key :
    Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE)
    (f : Fin 4) (d : Direction 3) (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (hl : en.t d = some l) (he : d ≠ en.ind)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (face : u (rot f d).opposite =
      some
          (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR
          p key l))) :
    SameBlock u ∨ TRVChild u (rot f d) := by
  rcases route_output en hen d l hl he with ⟨n,hn,hd,hlabel⟩ | ⟨rfl,rfl⟩
  · left
    have direction : (rot f d).opposite = rot f n.ind := by
      rw [hd,rot_opp,Direction.opposite_opposite]
    exact fibre_block f _ (lift_route_mem p key n hn) _ _ u hu
      (Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_lift_route p key n hn f)
      (by simpa only [direction,hlabel] using face)
  · left
    have hface : u (rot f zm) =
        some
            (Tile.Construction.Frames.Frozen.label f
            (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p key)) := by
      have hdir : (rot f zp).opposite = rot f zm := by rw [rot_zp, rot_zm]; rfl
      have hlab : Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p key
          Tile.Construction.Passes.Lift.Lift1RouteJ.LR.launch =
          Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p key := rfl
      rw [← hdir, ← hlab]
      exact face
    exact fibre_block f _ (copy_lu_mem p.flip 0 (decide (key = .T))) zm
      (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p key) u hu (lift_launch_fibre f p key)
          hface

private theorem copy_route_output (p : Parity) (pass : Pass) (mu : Mode)
    (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE)
    (f : Fin 4) (d : Direction 3) (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (hl : en.t d = some l) (he : d ≠ en.ind)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (face : u (rot f d).opposite = some (Tile.Construction.Frames.Frozen.label f
      (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mu) l))) :
    SameBlock u ∨ TRVChild u (rot f d) := by
  rcases route_output en hen d l hl he with ⟨n,hn,hd,hlabel⟩ | ⟨rfl,rfl⟩
  · left
    have direction : (rot f d).opposite = rot f n.ind := by
      rw [hd,rot_opp,Direction.opposite_opposite]
    exact fibre_block f _ (copy_route_mem p pass mu n hn) _ _ u hu
      (Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_route p pass mu n hn f)
      (by simpa only [direction,hlabel] using face)
  · by_cases zero : pass.val = 0
    · have hpass : pass = 0 := Fin.ext zero
      subst pass
      left
      have hface : u (rot f zm) =
          some
              (Tile.Construction.Frames.Frozen.label f
              (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 0 mu)) := by
        have hdir : (rot f zp).opposite = rot f zm := by rw [rot_zp, rot_zm]; rfl
        have hlab : Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
            (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p 0 mu)
            Tile.Construction.Passes.Lift.Lift1RouteJ.LR.launch =
                Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 0 mu := rfl
        rw [← hdir, ← hlab]
        exact face
      exact fibre_block f _ (copy_lu_mem p.flip 1 mu) zm
        (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 0 mu) u hu
            (copy0_launch_fibre f p mu) hface
    · have hpass : pass = 1 := Fin.ext (by omega)
      subst pass
      right
      refine ⟨f,p.flip,mu,?_,?_⟩
      · exact (Boundary.copy1_trv_receiver p mu f u hu
          (by have hdir : (rot f zp).opposite = zm := by rw [rot_zp]; rfl
              have hlab : Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
                  (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p 1 mu)
                  Tile.Construction.Passes.Lift.Lift1RouteJ.LR.launch =
                      Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 1 mu := rfl
              rw [← hdir, ← hlab]
              exact face)).symm
      · rw [rot_zp]
        rfl

/-! ## Dormant station reset: the other original F components -/

/-- The literal pieces of the LIFT reset spellings carry neither `V` nor `~`, and neither
character is a digit. -/
private theorem reset_literals (c : Char) (hc : c = 'V' ∨ c = '~') :
    c ∉ ("LFT1D" : String).toList ∧ c ∉ ("LFT1T" : String).toList ∧
      c ∉ ("dormant-bad" : String).toList ∧ c ∉ ("LFT1.q" : String).toList ∧
      c ∉ ("LFT1.H" : String).toList ∧ c ∉ ("LFT1.END." : String).toList ∧
      c ∉ ("dormant-" : String).toList ∧ c ∉ ("c43-r1-reset-start[" : String).toList ∧
      c ∉ ("e" : String).toList ∧ c ∉ ("o" : String).toList ∧ c ∉ ("," : String).toList ∧
      c ∉ ("]" : String).toList ∧ c.isDigit = false := by
  rcases hc with rfl | rfl <;> decide

private theorem reset_avoids (c : Char) (hc : c = 'V' ∨ c = '~')
    (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    c ∉ (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p s).toList := by
  obtain ⟨lD, lT, lBad, lq, lH, lEnd, lDormant, lStart, lE, lO, lComma, lClose, lDigit⟩ :=
    reset_literals c hc
  have app {a b : String} (ha : c ∉ a.toList) (hb : c ∉ b.toList) :
      c ∉ (a ++ b).toList := by
    simpa only [String.toList_append,List.mem_append,not_or] using And.intro ha hb
  have key (k : Tile.Construction.Passes.Lift.Lft1Control.FinalKey) :
      c ∉ (Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k).toList := by
    cases k
    · exact lD
    · exact lT
    · exact lBad
  have name : c ∉ (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s).toList := by
    change c ∉ (Tile.Construction.Passes.Lift.Lft1Control.renderStateName
      (Tile.Construction.Passes.Lift.Lft1Control.stateName s)).toList
    generalize Tile.Construction.Passes.Lift.Lft1Control.stateName s = n
    cases n with
    | q n =>
      apply app lq
      intro member
      have digit := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n c
          (by simpa using member)
      rw [lDigit] at digit
      exact Bool.false_ne_true digit
    | header => exact lH
    | final k => exact app lEnd (key k)
  have token : c ∉ (Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell s).toList := by
    unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell
    split
    · exact lD
    · exact lT
    · exact lBad
    · exact app lDormant name
  have parity : c ∉ (Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell p).toList := by
    cases p <;> first | exact lE | exact lO
  change c ∉ ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell p ++
      "," ++
    Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell s ++ "]").toList
  exact app (app (app (app lStart parity) lComma) token) lClose

private theorem reset_recv (p : Parity) (q : Tile.Construction.Passes.Lift.Lft1Control.State) :
    Tile.Construction.Passes.Lift.Lft1LabelDir.RecvL
        (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q) ym :=
  Or.inl ⟨Tile.Construction.Passes.Lift.Lift1J.GLab.rdr p q .reset,rfl,rfl,rfl⟩

private theorem reset_safe (p : Parity) (q : Tile.Construction.Passes.Lift.Lft1Control.State) :
    Tile.Construction.Travel.TrvComponentOrient.FrameSafe
        (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q) :=
  Or.inl (Tile.Construction.Passes.Lift.Lft1StationOrient.reset_endsBr p q)

private theorem trv_reset_ne (p : Parity) (q : Tile.Construction.Passes.Lift.Lft1Control.State)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock)
    (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (rot f ym) ≠
      some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q)) := by
  intro face
  obtain ⟨i,oriented,marker⟩ := Tile.Construction.Passes.Tdn.RouteReceiving.trv_input_hasV t ht
  obtain ⟨_,_,actual⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    Tile.Construction.Family.FReceivingCompat.functional
        Tile.Construction.Family.FReceivingCompat.safe
    (Tile.Construction.Family.FReceivingCompat.trv_mono oriented)
    _ ym (Or.inr (Or.inl (reset_recv p q))) f j face
  exact reset_avoids 'V' (Or.inl rfl) p q (marker _ actual)

private theorem tdm_reset_ne (p : Parity) (q : Tile.Construction.Passes.Lift.Lft1Control.State)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (rot f ym) ≠
      some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q)) := by
  intro face
  obtain ⟨i,oriented,_⟩ := Tile.Construction.Passes.Tdm.ComponentOrient.tdm_oriented t ht
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a,ha,labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨_,same⟩ := Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Family.FOrientCore.oriented_fs
        Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_safe
      oriented _ a ha) (reset_safe p q) labels
  rw [same] at ha
  set e : Direction 3 :=
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        (rot f ym) with he
  rcases Classical.em (e = i) with hi | hi
  · subst hi
    exact reset_avoids '~' (Or.inr rfl) p q
      (Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde (oriented.1 _ ha))
  · exact reset_avoids '~' (Or.inr rfl) p q
      (Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde (oriented.2 _ _ ha hi))


/-! ## TDN: no LIFT reset label is received by the TDN component -/

/-- The literal pieces of the LIFT reset tokens that carry `L`. -/
private theorem reset_literals_L :
    'L' ∈ ("LFT1D" : String).toList ∧ 'L' ∈ ("LFT1T" : String).toList ∧
      'L' ∈ ("LFT1." : String).toList := by
  decide

/-- Every LIFT reset label except the `dormant-bad` token carries `L`. -/
private theorem lft_reset_hasL (p : Parity) (q : Tile.Construction.Passes.Lift.Lft1Control.State)
    (h : Tile.Construction.Passes.Lift.Lft1Control.finalKey q ≠ some .dormantBad) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q).toList := by
  obtain ⟨hD, hT, hL⟩ := reset_literals_L
  have token : 'L' ∈ (Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell q).toList := by
    unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell
    split
    · exact hD
    · exact hT
    · rename_i hk
      exact (h hk).elim
    · obtain ⟨r, hr⟩ := Tile.Construction.Family.FSideLft.lft_stateName_head q
      rw [hr, String.toList_append, String.toList_append]
      exact List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inl hL)))
  unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell
  simp only [String.toList_append, List.mem_append]
  tauto

/-- A TDN label with the reset head is a TDN reset spelling. -/
private theorem tdn_reset_form {L : String} {d : Direction 3}
    (h : Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn L d)
    (hhead : ∃ rest, L.toList = "c43-r1-reset-start[".toList ++ rest) :
    ∃ (a : Tile.Construction.Passes.Tdn.Core.Pass) (b : Tile.Construction.Passes.Tdn.Core.Parity),
      L = Tile.Construction.Passes.Tdn.Core.resetStart a b := by
  rcases h with ⟨g, hg, rfl, rfl⟩ | ⟨j, p, en, hen, rfl, rfl⟩
  · obtain ⟨rest, hr⟩ := hhead
    have hc : Tile.Construction.Probe.SpellFaithful3.codeG g = 18 :=
      Tile.Construction.Passes.Tdn.ComponentOrient.code_of_head (k := 18) (by decide) hr
    have hs : Tile.Construction.Probe.SpellFaithful3.NSN g = true :=
      Tile.Construction.Passes.Tdn.ComponentOrient.nsn_of_code hg (by omega)
    have hsh : Tile.Construction.Probe.SpellFaithful3.Shp 18 g := hc ▸
        Tile.Construction.Probe.SpellFaithful3.shp_of_code g hg hs
    obtain ⟨a, b, rfl⟩ := hsh
    exact ⟨a, b, rfl⟩
  · obtain ⟨rest, hr⟩ := hhead
    have hs := Tile.Construction.Passes.Tdn.RouteOrient.inLab_shallow en hen
    obtain ⟨r, hr0⟩ :=
      Tile.Construction.Passes.Delay.SpellFaithful2.spellT_tag j p
          (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) hs
    have hc : Tile.Construction.Passes.Delay.SpellFaithful2.codeT
        (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) = 0 :=
      Tile.Construction.Passes.Delay.SpellFaithful2.sep_of_pairwise
          Tile.Construction.Passes.Delay.SpellFaithful2.tagsT_pairwise
        (Tile.Construction.Passes.Delay.SpellFaithful2.codeT_lt hs) (j := 0) (by decide)
        (hr0.symm.trans hr)
    have hl : Tile.Construction.Passes.Tdn.RouteJ.inLabR en = .resetStart := by
      cases hli : Tile.Construction.Passes.Tdn.RouteJ.inLabR en <;>
        simp only [hli,Tile.Construction.Passes.Delay.SpellFaithful2.codeT] at hc <;>
        first | rfl | omega
    rw [hl]
    exact ⟨j, p, rfl⟩

/-- TDN reset spellings are never the even LIFT `dormant-bad` reset label. -/
private theorem resetStart_ne_dormantE (a : Tile.Construction.Passes.Tdn.Core.Pass)
    (b : Tile.Construction.Passes.Tdn.Core.Parity) :
    Tile.Construction.Passes.Tdn.Core.resetStart a b ≠ "c43-r1-reset-start[e,dormant-bad]" := by
  cases b <;> fin_cases a <;> decide

/-- TDN reset spellings are never the odd LIFT `dormant-bad` reset label. -/
private theorem resetStart_ne_dormantO (a : Tile.Construction.Passes.Tdn.Core.Pass)
    (b : Tile.Construction.Passes.Tdn.Core.Parity) :
    Tile.Construction.Passes.Tdn.Core.resetStart a b ≠ "c43-r1-reset-start[o,dormant-bad]" := by
  cases b <;> fin_cases a <;> decide

private theorem no_tdn_lft_reset
    (p : Parity) (q : Tile.Construction.Passes.Lift.Lft1Control.State) (d : Direction 3) :
    ¬ Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn
      (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q) d := by
  intro h
  have hhead : ∃ rest,
      (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q).toList =
        "c43-r1-reset-start[".toList ++ rest := by
    refine ⟨(Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell p).toList ++ ",".toList ++
      (Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell q).toList ++ "]".toList, ?_⟩
    dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell]
    simp only [String.toList_append, List.append_assoc]
  by_cases hbad : Tile.Construction.Passes.Lift.Lft1Control.finalKey q = some .dormantBad
  · obtain ⟨a, b, hL⟩ := tdn_reset_form h hhead
    have htok : Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell q = "dormant-bad" := by
      unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell
      rw [hbad]
    cases p
    · have hlit : Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell .even q =
          "c43-r1-reset-start[e,dormant-bad]" := by
        unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell
        rw [htok]
        decide
      exact resetStart_ne_dormantE a b (hL.symm.trans hlit)
    · have hlit : Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell .odd q =
          "c43-r1-reset-start[o,dormant-bad]" := by
        unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell
        rw [htok]
        decide
      exact resetStart_ne_dormantO a b (hL.symm.trans hlit)
  · exact (Tile.Construction.Family.FReceivingCompat.recvTdn_avoids h).1 (lft_reset_hasL p q hbad)

private theorem tdn_reset_ne
    (p : Parity) (q : Tile.Construction.Passes.Lift.Lft1Control.State)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock)
    (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (rot f ym) ≠
      some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q)) := by
  intro face
  obtain ⟨i,hor,_⟩ := Tile.Construction.Passes.Tdn.ComponentOrient.tdn_oriented t ht
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨L,hL,he⟩ := Option.map_eq_some_iff.mp face
  let d0 : Direction 3 :=
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        (rot f ym)
  have hnat : t d0 = some L := hL
  have hs := Tile.Construction.Family.FOrientCore.oriented_fs
    Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe hor d0 L hnat
  have hq : Tile.Construction.Travel.TrvComponentOrient.FrameSafe
      (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q) :=
    Or.inl (Tile.Construction.Passes.Lift.Lft1StationOrient.reset_endsBr p q)
  have same := (Tile.Construction.Travel.TrvComponentOrient.frame_eq hs hq he).2
  rw [same] at hnat
  rcases Classical.em (d0 = i) with hd | hd
  · subst hd
    exact no_tdn_lft_reset p q d0 (hor.1 _ hnat)
  · exact no_tdn_lft_reset p q d0.opposite (hor.2 d0 _ hnat hd)

namespace Dead

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB
open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp
open Tile.Construction.Family.ProbeTailOwnForeign (drp_grammar q6d_grammar)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity
abbrev State := Tile.Construction.Passes.Lift.Lft1Control.State

def heads : List String :=
  ["c43-r1-reset-start[e,dormant-bad]",
   "c43-r1-reset-start[o,dormant-bad]",
   "c43-r1-reset-start[e,dormant-LFT1.",
   "c43-r1-reset-start[o,dormant-LFT1."]

def query (f : Fin 4) (p : Parity) (q : State) : String :=
  Tile.Construction.Frames.Frozen.label f
      (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q)

theorem head (p : Parity) (q : State)
    (hdead : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey q = none) (f : Fin 4) :
    HeadIn heads (query f p q) := by
  have hcases : Tile.Construction.Passes.Lift.Lft1Control.finalKey q = none ∨
      Tile.Construction.Passes.Lift.Lft1Control.finalKey q = some .dormantBad := by
    cases h : Tile.Construction.Passes.Lift.Lft1Control.finalKey q with
    | none => exact Or.inl rfl
    | some k =>
      cases k with
      | D => simp [Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey, h] at hdead
      | T => simp [Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey, h] at hdead
      | dormantBad => exact Or.inr rfl
  rcases hcases with hk | hk
  · obtain ⟨r, hr⟩ := Tile.Construction.Family.FSideLft.lft_stateName_head q
    have htok : Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell q = "dormant-" ++
        ("LFT1." ++ r) := by
      unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell
      rw [hk, hr]
    cases p
    · refine ⟨"c43-r1-reset-start[e,dormant-LFT1.", by decide, ?_⟩
      have hlit : Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell .even q =
          "c43-r1-reset-start[e,dormant-LFT1." ++ (r ++ "]") := by
        unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell
            Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell
        rw [htok]
        rw [show ((("c43-r1-reset-start[" ++ "e") ++ ",") ++
              ("dormant-" ++ ("LFT1." ++ r))) =
            "c43-r1-reset-start[e,dormant-LFT1." ++ r from by
          rw [← String.append_assoc, ← String.append_assoc]
          rw [show ((("c43-r1-reset-start[" ++ "e") ++ ",") ++ "dormant-") ++ "LFT1." =
              "c43-r1-reset-start[e,dormant-LFT1." from by decide]]
        rw [String.append_assoc]
      have hq : (query f .even q).toList =
          "c43-r1-reset-start[e,dormant-LFT1.".toList ++
            (r.toList ++ ("]".toList ++ (Tile.Construction.Frames.Frozen.suffix f).toList)) := by
        unfold query Tile.Construction.Frames.Frozen.label
        rw [hlit, String.toList_append, String.toList_append, String.toList_append]
        simp only [List.append_assoc]
      rw [hq]
      exact List.prefix_append _ _
    · refine ⟨"c43-r1-reset-start[o,dormant-LFT1.", by decide, ?_⟩
      have hlit : Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell .odd q =
          "c43-r1-reset-start[o,dormant-LFT1." ++ (r ++ "]") := by
        unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell
            Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell
        rw [htok]
        rw [show ((("c43-r1-reset-start[" ++ "o") ++ ",") ++
              ("dormant-" ++ ("LFT1." ++ r))) =
            "c43-r1-reset-start[o,dormant-LFT1." ++ r from by
          rw [← String.append_assoc, ← String.append_assoc]
          rw [show ((("c43-r1-reset-start[" ++ "o") ++ ",") ++ "dormant-") ++ "LFT1." =
              "c43-r1-reset-start[o,dormant-LFT1." from by decide]]
        rw [String.append_assoc]
      have hq : (query f .odd q).toList =
          "c43-r1-reset-start[o,dormant-LFT1.".toList ++
            (r.toList ++ ("]".toList ++ (Tile.Construction.Frames.Frozen.suffix f).toList)) := by
        unfold query Tile.Construction.Frames.Frozen.label
        rw [hlit, String.toList_append, String.toList_append, String.toList_append]
        simp only [List.append_assoc]
      rw [hq]
      exact List.prefix_append _ _
  · have htok : Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell q = "dormant-bad" := by
      unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell
      rw [hk]
    cases p
    · refine ⟨"c43-r1-reset-start[e,dormant-bad]", by decide, ?_⟩
      have hlit : Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell .even q =
          "c43-r1-reset-start[e,dormant-bad]" := by
        unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell
            Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell
        rw [htok]
        decide
      have hq : (query f .even q).toList =
          "c43-r1-reset-start[e,dormant-bad]".toList ++
            (Tile.Construction.Frames.Frozen.suffix f).toList := by
        unfold query Tile.Construction.Frames.Frozen.label
        rw [hlit, String.toList_append]
      rw [hq]
      exact List.prefix_append _ _
    · refine ⟨"c43-r1-reset-start[o,dormant-bad]", by decide, ?_⟩
      have hlit : Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell .odd q =
          "c43-r1-reset-start[o,dormant-bad]" := by
        unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell
            Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell
        rw [htok]
        decide
      have hq : (query f .odd q).toList =
          "c43-r1-reset-start[o,dormant-bad]".toList ++
            (Tile.Construction.Frames.Frozen.suffix f).toList := by
        unfold query Tile.Construction.Frames.Frozen.label
        rw [hlit, String.toList_append]
      rw [hq]
      exact List.prefix_append _ _

private def Away (a : String) : Prop :=
  ∃ pre rest, Sep pre heads ∧ a = pre ++ rest

private theorem Away.literal {a : String} (h : Sep a heads) : Away a :=
  ⟨a, "", h, (String.append_empty).symm⟩

private theorem Away.append {a : String} (h : Away a) (x : String) :
    Away (a ++ x) := by
  obtain ⟨pre, rest, hp, rfl⟩ := h
  exact ⟨pre, rest ++ x, hp, String.append_assoc⟩

private theorem Away.outside {a : String} (h : Away a) :
    ¬ HeadIn heads a := by
  obtain ⟨pre, rest, hp, rfl⟩ := h
  exact not_headIn_of_sep hp

private theorem Away.of_head {H : List String} {a : String}
    (sep : ∀ h ∈ H, Sep h heads) (source : HeadIn H a) : Away a := by
  obtain ⟨pre, hp, tail, htail⟩ := source
  exact ⟨pre, String.ofList tail, sep pre hp,
    by apply String.toList_injective; simpa using htail.symm⟩

private theorem Away.of_stem {H : List String} {a : String}
    (sep : ∀ h ∈ H, Sep h heads) (source : StemIn H a) : Away a :=
  Away.of_head sep (HeadIn.of_stemIn source)

macro "lftcopy_dead_away" : tactic =>
  `(tactic| repeat (first
    | (closed_goal; exact Away.literal (by decide))
    | apply Away.append))

private theorem q6_label_away (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Away (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north g =>
    cases g <;>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.northPortSpell,
            Tile.Construction.Prefix.Spelling.northBase] <;>
      lftcopy_dead_away
  | guide p s port =>
    cases port <;>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.guidePortSpell] <;> lftcopy_dead_away
  | resetStart p key =>
    cases key with
    | complete =>
      cases p
      · have hlit : Tile.Construction.Prefix.Spelling.labelSpell
            (.resetStart false .complete) =
            "c43-r1-reset-start[e,Q6SER-complete]" := by
          dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
            Tile.Construction.Prefix.Spelling.resetKeySpell,
            Tile.Construction.Prefix.Spelling.paritySpell, Bool.false_eq_true, ↓reduceIte]
          decide
        rw [hlit]
        exact Away.literal (by decide)
      · have hlit : Tile.Construction.Prefix.Spelling.labelSpell
            (.resetStart true .complete) =
            "c43-r1-reset-start[o,Q6SER-complete]" := by
          dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
            Tile.Construction.Prefix.Spelling.resetKeySpell,
            Tile.Construction.Prefix.Spelling.paritySpell, Bool.false_eq_true, ↓reduceIte]
          decide
        rw [hlit]
        exact Away.literal (by decide)
    | dormant s =>
      obtain ⟨r, hr⟩ := Tile.Construction.Prefix.EvenSourceLabels.q6ser_name_stem s
      cases p
      · have hlit : Tile.Construction.Prefix.Spelling.labelSpell
            (.resetStart false (.dormant s)) =
            "c43-r1-reset-start[e,dormant-Q6SER." ++ (r ++ "]") := by
          dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
            Tile.Construction.Prefix.Spelling.resetKeySpell,
            Tile.Construction.Prefix.Spelling.paritySpell, Bool.false_eq_true, ↓reduceIte]
          rw [hr]
          rw [show ((("c43-r1-reset-start[" ++
                (if false = true then "o" else "e")) ++ ",") ++
                ("dormant-" ++ ("Q6SER." ++ r))) =
              "c43-r1-reset-start[e,dormant-Q6SER." ++ r from by
            rw [← String.append_assoc, ← String.append_assoc]
            rw [show ((("c43-r1-reset-start[" ++
                (if false = true then "o" else "e")) ++ ",") ++ "dormant-") ++ "Q6SER." =
                "c43-r1-reset-start[e,dormant-Q6SER." from by decide]]
          rw [String.append_assoc]
        rw [hlit]
        exact Away.append (Away.literal (by decide)) (r ++ "]")
      · have hlit : Tile.Construction.Prefix.Spelling.labelSpell
            (.resetStart true (.dormant s)) =
            "c43-r1-reset-start[o,dormant-Q6SER." ++ (r ++ "]") := by
          dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
            Tile.Construction.Prefix.Spelling.resetKeySpell,
            Tile.Construction.Prefix.Spelling.paritySpell, Bool.false_eq_true, ↓reduceIte]
          rw [hr]
          rw [show ((("c43-r1-reset-start[" ++
                (if true = true then "o" else "e")) ++ ",") ++
                ("dormant-" ++ ("Q6SER." ++ r))) =
              "c43-r1-reset-start[o,dormant-Q6SER." ++ r from by
            rw [← String.append_assoc, ← String.append_assoc]
            rw [show ((("c43-r1-reset-start[" ++
                (if true = true then "o" else "e")) ++ ",") ++ "dormant-") ++ "Q6SER." =
                "c43-r1-reset-start[o,dormant-Q6SER." from by decide]]
          rw [String.append_assoc]
        rw [hlit]
        exact Away.append (Away.literal (by decide)) (r ++ "]")
  | _ =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    lftcopy_dead_away

private theorem even_spell_away (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Away (Tile.Construction.Prefix.EvenStation.evenSpell l) := by
  cases l
  case backwriteIn =>
    show Away "c43-r1-Q6SER[backwrite,e,in]"
    lftcopy_dead_away
  case backwriteResume =>
    show Away "c43-r1-Q6SER[backwrite,e,resume]"
    lftcopy_dead_away
  all_goals exact q6_label_away _

private theorem backwrite_edge_away (i : Nat) :
    Away (Tile.Construction.Prefix.EvenStation.backwriteEdge i) := by
  show Away ("c43-r1-edge[Q6SER,backwrite,e," ++ toString i ++ "]")
  lftcopy_dead_away

private theorem spellTile_away (t : PhysicalTile 3
    Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (d : Direction 3) (l : String)
    (face : Tile.Construction.Prefix.EvenStation.spellTile t d = some l) : Away l := by
  obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
  exact even_spell_away port

private theorem stationPiece_away (s : Tile.Construction.Prefix.State.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String)
    (member : (q, t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b)
    (d : Direction 3) (l : String) (face : t d = some l) : Away l := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at member
  rcases member with (member | member) | member
  · obtain ⟨⟨q0, t0⟩, _, he⟩ := List.mem_map.mp member
    cases he
    exact spellTile_away _ d l face
  · obtain ⟨i, _, he⟩ :=
      List.mem_map.mp (Tile.Construction.Prefix.PrefixeTypedEven.mem_ite_nil member)
    cases he
    exact Tile.Construction.Prefix.PrefixeTypedEven.detour_cases Away
      (even_spell_away .backwriteIn) (even_spell_away .backwriteResume)
      backwrite_edge_away i d l face
  · obtain ⟨⟨q0, t0⟩, _, he⟩ := List.mem_map.mp member
    cases he
    exact spellTile_away _ d l face

private theorem station_away (t : PhysicalTile 3 String)
    (member : t ∈ Tile.Construction.Prefix.EvenStation.family.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Away l := by
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at member
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
    Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at member
  obtain ⟨i, rfl⟩ := member
  let cell := (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact stationPiece_away i.1.1 i.1.2 cell.1 cell.2 hm d l face

private theorem seal_port_away (port : Tile.Construction.Prefix.SealLN.Port) :
    Away (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell port) := by
  cases port with
  | edge ph i =>
    show Away ("c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
      Tile.Construction.Prefix.SealLN.phaseName ph ++ "," ++ toString i ++ "]]")
    lftcopy_dead_away
  | forkIn =>
    show Away "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[fork-in]]"
    lftcopy_dead_away
  | continuePort =>
    show Away "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[continue]]"
    lftcopy_dead_away
  | stopPort =>
    show Away "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[stop]]"
    lftcopy_dead_away
  | originalReset =>
    show Away "c43-r1-reset-start[e,Q6SER-complete]"
    lftcopy_dead_away
  | directReturn =>
    show Away "c43-r1-Q6SER-direct-return-even[to-q0]"
    lftcopy_dead_away
  | launch =>
    exact Away.of_head
      (by tdn_route_sep Tile.Construction.FrameZero.ProbeTailOwnClass.HP5 against heads)
      (Tile.Construction.FrameZero.ProbeTailOwnClass.probe_headIn (.north (.lo true .head 3)))

private theorem seal_away (t : PhysicalTile 3 String)
    (member : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Away l := by
  obtain ⟨role, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp member
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces role d).map
    Tile.Construction.Prefix.Lo3PrefixEven.sealSpell = some l at face
  obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
  exact seal_port_away port

private theorem q6_base_away (t : PhysicalTile 3 String)
    (member : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Away l := by
  rcases (Tile.Construction.Prefix.PrefixeTypedFamily.mem_base_stock t).mp member with
    station | hseal | probe | reset
  · exact station_away t station d l face
  · exact seal_away t hseal d l face
  · exact Away.of_head
      (by tdn_route_sep Tile.Construction.FrameZero.ProbeTailOwnClass.HP5 against heads)
      (Tile.Construction.FrameZero.ProbeTailOwnClass.station_headIn t probe d l face)
  · exact Away.of_head
      (by tdn_route_sep Tile.Construction.FrameZero.ProbeTailOwnClass.HP5 against heads)
      (Tile.Construction.FrameZero.ProbeTailOwnClass.reset_headIn t reset d l face)

private theorem q6_free (j : Fin 4) :
    Free (HeadIn heads) (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6e j)) := by
  intro t ht e a face incoming
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨baseTile, member, d, base, original, rfl⟩ :=
    Tile.Construction.Prefix.EvenSourceLabels.family_face j i e a face
  exact ((q6_base_away baseTile member d base original).append
    (Tile.Construction.Frames.Frozen.suffix j)).outside incoming

private theorem z10_core_away (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Core.coreFamily.stock)
    (e : Direction 3) (a : String) (face : t e = some a) : Away a := by
  rcases (Tile.Construction.FrameZero.Core.mem_core_stock t).mp ht with
    ht | ht | ht | ht | ht | ht
  · obtain ⟨s, b, q, source, hs, rfl⟩ :=
      (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff t).mp ht
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp face
    exact Away.of_head
      (by tdn_route_sep Tile.Construction.Family.OwnedFrameZero.oddHeads against heads)
      (Tile.Construction.Family.OwnedPresent.oddPresents s b q source hs e g hg)
  · obtain ⟨r, rfl, _⟩ :=
      (Tile.Construction.Prefix.WorkingReset.mem_fibre_iff e a t).mp
        (Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht, face⟩)
    rcases Tile.Construction.Prefix.PeriodicReturnContact.wr_label_cases r e a face with
      ⟨m, rfl⟩ | rfl | rfl
    · dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]; lftcopy_dead_away
    · dsimp only [Tile.Construction.Prefix.WorkingReset.resetEntry]; lftcopy_dead_away
    · dsimp only [Tile.Construction.Prefix.WorkingReset.returnEntry]; lftcopy_dead_away
  · change t ∈ Tile.Construction.Prefix.Return.recipe.family.stock at ht
    rw [Tile.Construction.Prefix.Index.Recipe.family_stock] at ht
    obtain ⟨r, rfl⟩ := (Tile.Construction.Prefix.Return.mem_stock_iff t).mp ht
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
      Tile.Construction.Prefix.Return.spell = some a at face
    obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
    cases port <;>
      dsimp only [Tile.Construction.Prefix.Return.spell, Tile.Construction.Prefix.Return.lab] <;>
      lftcopy_dead_away
  · obtain ⟨r, rfl⟩ := (Tile.Construction.Prefix.SealLN.mem_stock_iff t).mp ht
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
      Tile.Construction.Prefix.SealLN.spell = some a at face
    obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
    cases port with
    | launch =>
      exact Away.of_head
        (by tdn_route_sep Tile.Construction.FrameZero.ProbeTailOwnClass.HP5 against heads)
        (Tile.Construction.FrameZero.ProbeTailOwnClass.probe_headIn _)
    | _ =>
      dsimp only [Tile.Construction.Prefix.SealLN.spell,
          Tile.Construction.Prefix.SealLN.oddNamespace,
        Tile.Construction.Prefix.WorkingReset.resetEntry,
        Tile.Construction.Prefix.WorkingReset.returnExit]
      lftcopy_dead_away
  · exact Away.of_head
      (by tdn_route_sep Tile.Construction.FrameZero.ProbeTailOwnClass.HP5 against heads)
      (Tile.Construction.FrameZero.ProbeTailOwnClass.station_headIn t ht e a face)
  · exact Away.of_head
      (by tdn_route_sep Tile.Construction.FrameZero.ProbeTailOwnClass.HP5 against heads)
      (Tile.Construction.FrameZero.ProbeTailOwnClass.reset_headIn t ht e a face)

private theorem z10_free (jf : Fin 4) :
    Free (HeadIn heads) (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b jf)) := by
  intro t ht e a face incoming
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨base, source, render⟩ :=
    Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound jf i e a face
  have away : Away base := by
    rcases source with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Away.of_stem
        (by tdn_route_sep Tile.Construction.Prefix.EvenStationForeign.SDe against heads)
        (Tile.Construction.Prefix.EvenStationForeign.seed_stem _
          (Tile.Construction.Family.Family.gen_mem_stock _ i) _ base hi)
    · exact Away.of_stem
        (by tdn_route_sep Tile.Construction.Prefix.EvenStationForeign.SDe against heads)
        (Tile.Construction.Prefix.EvenStationForeign.drop_stem _
          (Tile.Construction.Family.Family.gen_mem_stock _ i) _ base hi)
    · exact z10_core_away _ (Tile.Construction.Family.Family.gen_mem_stock _ i) _ base hi
  have framed : HeadIn heads (Tile.Construction.Frames.Frozen.label jf base) := by
    rw [render]
    exact incoming
  exact (away.append (Tile.Construction.Frames.Frozen.suffix jf)).outside framed

private theorem regular_free (fam : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ k, fam ≠ .f k)
    (notEven : ∀ k, fam ≠ .q6e k)
    (notZ : ∀ k, fam ≠ .z10b k) :
    Free (HeadIn heads) (Tile.Construction.Labels.Inventory.r5Inventory.family fam) := by
  cases fam with
  | f j => exact (nonF j rfl).elim
  | q6e j => exact (notEven j rfl).elim
  | z10b j => exact (notZ j rfl).elim
  | bgate j => exact free_of_stemGrammar (bgate_grammar j) (by decide)
  | bgateSide side j =>
    exact free_of_stemGrammar (bgateSide_grammar side j) (by decide)
  | cbp side => exact free_of_stemGrammar (cbp_grammar side) (by decide)
  | cdprime j => exact free_of_stemGrammar (cdprime_grammar j) (by decide)
  | drp j => exact free_of_stemGrammar (drp_grammar j) (by decide)
  | fan side => exact free_of_stemGrammar (fan_grammar side) (by decide)
  | fup side => exact free_of_stemGrammar (fup_grammar side) (by decide)
  | leg j => exact free_of_stemGrammar (leg_grammar j) (by decide)
  | originGate j =>
    exact free_of_stemGrammar (originGate_grammar j) (by decide)
  | originProbeRace j =>
    exact free_of_stemGrammar (originProbeRace_grammar j) (by decide)
  | originRetCd j =>
    exact free_of_stemGrammar (originRetCd_grammar j) (by decide)
  | originSeal j =>
    exact free_of_stemGrammar (originSeal_grammar j) (by decide)
  | q6d j => exact free_of_stemGrammar (q6d_grammar j) (by decide)
  | q6eStitch j =>
    exact free_of_stemGrammar (q6eStitch_grammar j) (by decide)
  | race55 j => exact free_of_stemGrammar (race55_grammar j) (by decide)
  | ret j => exact free_of_stemGrammar (ret_grammar j) (by decide)
  | retSide side j =>
    exact free_of_stemGrammar (retSide_grammar side j) (by decide)
  | seed =>
    exact free_of_stemGrammar seed_grammar
      (by tdn_route_sep seedStems against heads)

theorem nonF_ne (fam : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ k, fam ≠ .f k)
    (u : PhysicalTile 3 String)
    (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family fam).stock)
    (e : Direction 3) (p : Parity) (q : State)
    (hdead : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey q = none) (f : Fin 4) :
    u e ≠ some (query f p q) := by
  intro face
  have incoming := head p q hdead f
  by_cases even : ∃ j, fam = .q6e j
  · obtain ⟨j, rfl⟩ := even
    exact q6_free j u hu e _ face incoming
  · by_cases z10 : ∃ j, fam = .z10b j
    · obtain ⟨j, rfl⟩ := z10
      exact z10_free j u hu e _ face incoming
    · exact regular_free fam nonF
        (fun j h => even ⟨j, h⟩) (fun j h => z10 ⟨j, h⟩)
        u hu e _ face incoming

private theorem reset_br (p : Parity) (q : State) :
    Tile.Construction.Travel.TrvStationOrient.EndsBr
      (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q) := by
  unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell
  apply Tile.Construction.Travel.TrvStationOrient.endsBr_append
  exact Tile.Construction.Travel.TrvStationOrient.endsBr_br

private theorem delay_base_ne (g : Tile.Construction.Passes.Delay.Core.Label)
    (p : Parity) (q : State) :
    (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 ≠
      Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q := by
  intro eqLabel
  rcases Tile.Construction.Family.FirstLnFOwner.delay_base_class g with
    ⟨_, notBr⟩ | ⟨mu, r, gate⟩
  · exact notBr (eqLabel.symm ▸ reset_br p q)
  · rw [gate] at eqLabel
    have hc :
        (Tile.Construction.Family.F0DelayTagged.gateBase mu r).toList[7]? = some 'n' := by
      cases mu <;> cases r <;> rfl
    rw [eqLabel] at hc
    have hr :
        (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q).toList[7]? = some 'r' := by
      obtain ⟨rest, hrest⟩ := Tile.Construction.Passes.Lift.Lft1LabelDir.reset_c7 p q
      rw [hrest]
      rfl
    exact (by decide : (some 'n' : Option Char) ≠ some 'r')
      (hc.symm.trans hr)

theorem boundary_ne_query
    (frame f : Fin 4) (g : Tile.Construction.Passes.Delay.Core.Label)
    (p : Parity) (q : State) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g frame ≠ query f p q := by
  intro equal
  change Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotLabel frame
        (Tile.Construction.Family.F0DelayTagged.taggedSpell g)) =
      Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q) at equal
  rw [Tile.Construction.Family.FirstLnFOwner.render_label] at equal
  have base :
      (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 =
        Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q :=
    (Tile.Construction.Travel.TrvComponentOrient.frame_eq
      (Tile.Construction.Family.FirstLnFOwner.delay_base_fs g) (Or.inl (reset_br p q))
      equal).2
  exact delay_base_ne g p q base

private theorem query_first (f : Fin 4) (p : Parity) (q : State) :
    (query f p q).toList[0]? = some 'c' := by
  change ((Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q) ++
    Tile.Construction.Frames.Frozen.suffix f).toList[0]? = some 'c'
  apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
  unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell
  repeat (first
    | (closed_goal; rfl)
    | apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append)

private theorem newTile_ne
    (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) (frame f : Fin 4)
    (p : Parity) (q : State)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length)
    (e : Direction 3) :
    Tile.Construction.Passes.Delay.DepositRepairStock.newTile a frame i e ≠ some (query f p q) := by
  intro face
  rcases Tile.Construction.Passes.Delay.DepositRepairInternal.newTile_boundary_or_fresh
      a frame i e (query f p q) face with
    ⟨_, _, boundary⟩ | ⟨n, fresh⟩ | ⟨d, l, sourceFinal, _, boundary⟩
  · exact boundary_ne_query frame f _ p q boundary.symm
  · have hc := query_first f p q
    rw [fresh, Tile.Construction.Passes.Delay.DepositRepairInternal.freshRendered_first] at hc
    exact (by decide : (some '!' : Option Char) ≠ some 'c') hc
  · exact boundary_ne_query frame f l p q boundary.symm

private theorem N_ne (f : Fin 4) (p : Parity) (q : State)
    (u : PhysicalTile 3 String) (member : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.N)
    (e : Direction 3) :
    u e ≠ some (query f p q) := by
  obtain ⟨a, frame, i, rfl⟩ :=
    (Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff u).mp member
  exact newTile_ne a frame f p q i e

private theorem seam_ne (frame f : Fin 4) (b : Bool)
    (p : Parity) (q : State)
    (hdead : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey q = none)
    (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork frame b e ≠ some (query f p q) := by
  intro face
  by_cases output : e = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir frame
  · subst e
    rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output] at face
    have eqLabel := Option.some.inj face
    have hs := seam_grammar (frame + 2) b
    rw [eqLabel] at hs
    exact (not_headIn_of_stemIn (H := heads) (P := seamStems)
      (by tdn_route_sep seamStems against heads) hs) (head p q hdead f)
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output frame b e output] at face
    have member :
        Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork frame b ∈
          (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b frame)).stock :=
      Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base frame b
    exact z10_free frame _ member e _ face (head p q hdead f)

theorem star_owner
    (p : Parity) (q : State)
    (hdead : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey q = none)
    (f : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (e : Direction 3) (face : u e = some (query f p q)) :
    ∃ j, u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.f j)).stock := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with
    ⟨old, _⟩ | fresh
  · rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff u).mp old with
      ⟨original, _⟩ | ⟨j, b, _, rfl⟩
    · obtain ⟨fam, member⟩ := Tile.Construction.Family.Inventory.mem_stock.mp original
      by_cases sourceF : ∃ j, fam = .f j
      · obtain ⟨j, rfl⟩ := sourceF
        exact ⟨j, member⟩
      · exact (nonF_ne fam (fun j h => sourceF ⟨j, h⟩)
          u member e p q hdead f face).elim
    · exact (seam_ne j f b p q hdead e face).elim
  · exact (N_ne f p q u fresh e face).elim

end Dead

private theorem dly_reset_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).stock)
    (p : Parity) (q : Tile.Construction.Passes.Lift.Lft1Control.State) (f : Fin 4) :
    t (rot f ym) ≠
      some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q)) := by
  intro face
  obtain ⟨v,hv,rfl⟩ := (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem j t).mp ht
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at face
  obtain ⟨g,_,labels⟩ := Option.map_eq_some_iff.mp face
  exact Dead.boundary_ne_query j f g p q labels


private theorem f_reset_block (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Family.F0.family j).stock)
    (p : Parity) (q : Tile.Construction.Passes.Lift.Lft1Control.State) (f : Fin 4)
    (face : t (rot f ym) =
      some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q))) :
    SameBlock t := by
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    exact (trv_reset_ne p q v hv f j face).elim
  · exact (dly_reset_ne j t ht p q f face).elim
  · change t ∈ (((Tile.Construction.Passes.Lift.CopyFamily.lftFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨j,v,hv,rfl⟩
  · change t ∈ (((Tile.Construction.Passes.Tdm.PassFamily.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    exact (tdm_reset_ne p q v hv f j face).elim
  · change t ∈ (((Tile.Construction.Family.F0Tdn.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    exact (tdn_reset_ne p q v hv f j face).elim

private theorem star_reset_block (p : Parity) (q : Tile.Construction.Passes.Lift.Lft1Control.State)
    (hdead : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey q = none)
    (f : Fin 4) (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (face : u (rot f ym) =
      some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q))) :
    SameBlock u := by
  obtain ⟨j,hj⟩ := Dead.star_owner p q hdead f u hu (rot f ym) face
  exact f_reset_block j u hj p q f face

/-! ## Station outputs, including the alternate read branch -/

private theorem source_guard_face
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (b w : Bool) :
    ∀ (d : Direction 3) (en : Tile.Construction.Passes.Lift.Lift1J.Ent), en ∈
        Tile.Construction.Passes.Lift.Lift1J.ents p b w →
      Tile.Construction.Passes.Out.BtermLiftJ.mv en.c d =
          Tile.Construction.Passes.Lift.Lift1J.readGuardC b →
      en.t d = none ∨ en.t d = some (.branch (!b)) := by
  cases p <;> cases b <;> cases w <;> decide +kernel

private theorem stationCk_output (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (b final : Bool) :
    ∀ (pred : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
        (L : List Tile.Construction.Passes.Lift.Lift1J.Ent),
      Tile.Construction.Passes.Lift.Lift1J.stationCk p b final pred L = true →
      ∀ en ∈ L, ∀ d : Direction 3, ∀ l : Tile.Construction.Passes.Lift.Lift1J.LL,
        en.t d = some l → d ≠ en.ind →
        (∃ n ∈ L, d = n.ind.opposite ∧ l = Tile.Construction.Passes.Lift.Lift1J.inLab n) ∨
        (d = Tile.Construction.Passes.Lift.Lift1J.exitDir final ∧ l =
            Tile.Construction.Passes.Lift.Lift1J.exitLab final) ∨
        Tile.Construction.Passes.Out.BtermLiftJ.mv en.c d =
            Tile.Construction.Passes.Lift.Lift1J.readGuardC b ∨
        Tile.Construction.Passes.Out.BtermLiftJ.mv en.c d =
            Tile.Construction.Passes.Lift.Lift1J.exitGuardC final
  | _, [], _, en, hen, _, _, _, _ => by simp at hen
  | pred, [a], hck, en, hen, d, l, hl, hne => by
      have hen : en = a := List.mem_singleton.mp hen
      subst en
      simp only [Tile.Construction.Passes.Lift.Lift1J.stationCk,
          Tile.Construction.Passes.Lift.Lift1J.stepOK, Bool.and_eq_true,
        beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true] at hck
      obtain ⟨⟨_, _⟩, ⟨⟨⟨_, hout⟩, _⟩, hall⟩⟩ := hck
      have hh := hall d (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs d)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne,
        ne_eq, Option.isNone_iff_eq_none, List.contains_cons, List.contains_nil,
        Bool.or_false] at hh
      rcases hh with (((he | ⟨he, _⟩) | ⟨_, hb⟩) | (hg | hg))
      · exact Or.inr (Or.inl ⟨he,
          Option.some.inj (hl.symm.trans (by simpa only [he] using hout))⟩)
      · exact (hne he).elim
      · rw [hl] at hb
        cases hb
      · exact Or.inr (Or.inr (Or.inl hg))
      · exact Or.inr (Or.inr (Or.inr hg))
  | pred, a :: a' :: rest, hck, en, hen, d, l, hl, hne => by
      simp only [Tile.Construction.Passes.Lift.Lift1J.stationCk,
          Tile.Construction.Passes.Lift.Lift1J.stepOK, Bool.and_eq_true,
        beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true] at hck
      obtain ⟨⟨⟨_, _⟩, ⟨⟨⟨_, hout⟩, _⟩, hall⟩⟩, hrest⟩ := hck
      rcases List.mem_cons.mp hen with rfl | hen
      · have hh := hall d (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs d)
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne,
          ne_eq, Option.isNone_iff_eq_none, List.contains_cons, List.contains_nil,
          Bool.or_false] at hh
        rcases hh with (((he | ⟨he, _⟩) | ⟨_, hb⟩) | (hg | hg))
        · exact Or.inl ⟨a', by simp, he,
            Option.some.inj (hl.symm.trans (by simpa only [he] using hout))⟩
        · exact (hne he).elim
        · rw [hl] at hb
          cases hb
        · exact Or.inr (Or.inr (Or.inl hg))
        · exact Or.inr (Or.inr (Or.inr hg))
      · rcases stationCk_output p b final a.c (a' :: rest) hrest en hen d l hl hne with
          ⟨n, hn, hd, hlabel⟩ | he | hg | hg
        · exact Or.inl ⟨n, List.mem_cons_of_mem _ hn, hd, hlabel⟩
        · exact Or.inr (Or.inl he)
        · exact Or.inr (Or.inr (Or.inl hg))
        · exact Or.inr (Or.inr (Or.inr hg))

private def branchEntry (b : Bool) : Tile.Construction.Passes.Lift.Lift1J.Ent :=
  ⟨(2, if b then 2 else 0, 0), Tile.Construction.Passes.Lift.Lift1J.readerTileL b .branch,
    if b then ym else yp⟩

private theorem branchEntry_lookup (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (b w : Bool) :
    (Tile.Construction.Passes.Lift.Lift1J.ents p b w)[5]? = some (branchEntry b) := by
  cases b <;> rfl

private theorem branchEntry_mem (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (b w : Bool) :
    branchEntry b ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b w := by
  have hlookup := branchEntry_lookup p b w
  have hi := (List.getElem?_eq_some_iff.mp hlookup).1
  have hvalue := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hlookup)
  rw [← hvalue]
  exact List.getElem_mem hi

private theorem branchEntry_inLab (b : Bool) :
    Tile.Construction.Passes.Lift.Lift1J.inLab (branchEntry b) = .branch b := by
  cases b <;> rfl

private theorem station_output
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (b w : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent) (hen : en ∈
        Tile.Construction.Passes.Lift.Lift1J.ents p b w)
    (d : Direction 3) (l : Tile.Construction.Passes.Lift.Lift1J.LL)
    (hl : en.t d = some l) (hne : d ≠ en.ind) :
    (∃ n ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b w,
      d = n.ind.opposite ∧ l = Tile.Construction.Passes.Lift.Lift1J.inLab n) ∨
    (d = zp ∧ l = .lo true 3) ∨
    (d = yp ∧ l = .reset) ∨ l = .branch (!b) := by
  have guard (hg : Tile.Construction.Passes.Out.BtermLiftJ.mv en.c d =
      Tile.Construction.Passes.Lift.Lift1J.readGuardC b) :
      l = .branch (!b) := by
    rcases source_guard_face p b w d en hen hg with hb | hb
    · rw [hl] at hb
      cases hb
    · exact Option.some.inj (hl.symm.trans hb)
  rcases stationCk_output p b false Tile.Construction.Passes.Lift.Lift1J.parentC _
      ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b w).ck false) en hen d l hl hne with
          hn | he | hg | hg
  · exact Or.inl hn
  · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr (Or.inr (guard hg)))
  · rcases stationCk_output p b true Tile.Construction.Passes.Lift.Lift1J.parentC _
        ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b w).ck true) en hen d l hl hne with
        hn | he | hg' | hg'
    · exact Or.inl hn
    · exact Or.inr (Or.inr (Or.inl he))
    · exact Or.inr (Or.inr (Or.inr (guard hg')))
    · have bad := hg.symm.trans hg'
      norm_num [Tile.Construction.Passes.Lift.Lift1J.exitGuardC] at bad

private theorem nonprivate_output_dir
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (b w : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent) (hen : en ∈
        Tile.Construction.Passes.Lift.Lift1J.ents p b w)
    (d : Direction 3) (l : Tile.Construction.Passes.Lift.Lift1J.LL)
    (hl : en.t d = some l) (hne : d ≠ en.ind)
    (hp : Tile.Construction.Passes.Lift.Lift1J.isPriv l = false) :
    d = (Tile.Construction.Passes.Lift.Lift1J.dirF l).opposite := by
  rcases ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b w).ent en hen).2 d with
      hb | hi | ⟨l', hl', hcases⟩
  · rw [hl] at hb
    cases hb
  · exact (hne hi).elim
  · have heq : l = l' := Option.some.inj (hl.symm.trans hl')
    subst l'
    rcases hcases with ⟨hpriv, _⟩ | ⟨_, hd⟩
    · rw [hp] at hpriv
      cases hpriv
    · exact hd

private theorem station_rot_opposite (f : Fin 4) (d : Direction 3) :
    rot f d.opposite = (rot f d).opposite :=
  rot_opp f d

private theorem station_lift_mem
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (s :
        Tile.Construction.Passes.Lift.Lft1Control.State) (b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b
        (Tile.Construction.Passes.Lift.Lft1Control.written s b)) :
    Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s b en ∈
        Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock := by
  rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.stock_union]
  apply Finset.mem_union_left
  rw [Tile.Construction.Passes.Lift.Lft1Shear.lift1Family,
      Tile.Construction.Family.Family.stock_union]
  exact Finset.mem_union_left _
    (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_mem_station p s b en hen)

private theorem station_lift_route_mem
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (k :
        Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE) :
    Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p k en ∈
        Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock := by
  rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.stock_union]
  apply Finset.mem_union_left
  rw [Tile.Construction.Passes.Lift.Lft1Shear.lift1Family,
      Tile.Construction.Family.Family.stock_union]
  exact Finset.mem_union_right _
    (Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.lift_route_mem p k en hen)

private theorem lift_lu_mem (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    Tile.Construction.Passes.Lift.Lft1Reader.readerTile p s false .lu ∈
        Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock := by
  obtain ⟨en, head, _, tile⟩ :=
    (Tile.Construction.Passes.Lift.Lift1J.allShapes p false
        (Tile.Construction.Passes.Lift.Lft1Control.written s false)).head
  have full : Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s false en =
      Tile.Construction.Passes.Lift.Lft1Reader.readerTile p s false .lu := by
    rw [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile, tile,
        Tile.Construction.Passes.Lift.Lift1J.readerTile_eq]
  rw [← full]
  exact station_lift_mem p s false en (List.mem_of_mem_head? head)

private theorem lift_lu_fibre (f : Fin 4) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    starInventory.fibre (rot f zm)
      (some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell (.lo p s 3)))) =
      {Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Lift.Lft1Reader.readerTile p
          s false .lu)} := by
  obtain ⟨en, head, cell, tile⟩ :=
    (Tile.Construction.Passes.Lift.Lift1J.allShapes p false
        (Tile.Construction.Passes.Lift.Lft1Control.written s false)).head
  have direction := station_head_input p false _ en head cell
  have label : Tile.Construction.Passes.Lift.Lift1J.spellG
      (Tile.Construction.Passes.Lift.Lift1J.tag p s false
      (Tile.Construction.Passes.Lift.Lift1J.inLab en)) =
      Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell (.lo p s 3) := by
    rw [Tile.Construction.Passes.Lift.Lift1J.inLab, tile, direction]
    rfl
  have full : Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s false en =
      Tile.Construction.Passes.Lift.Lft1Reader.readerTile p s false .lu := by
    rw [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile, tile,
        Tile.Construction.Passes.Lift.Lift1J.readerTile_eq]
  have h := Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_lift_station p s false
      en
    (List.mem_of_mem_head? head) f
  rw [direction, label, full] at h
  exact h

private theorem station_tail_head_member :
    Tile.Construction.Passes.Lift.Lift1RouteJ.headE Tile.Construction.Passes.Lift.Lift1RouteJ.eT ∈
      Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE := by
  have first : Tile.Construction.Passes.Lift.Lift1RouteJ.headE
              Tile.Construction.Passes.Lift.Lift1RouteJ.eT ∈
              Tile.Construction.Passes.Lift.Lift1RouteJ.eT := by
    cases shape : Tile.Construction.Passes.Lift.Lift1RouteJ.eT with
    | nil => exact (Tile.Construction.Passes.Lift.Lift1RouteJ.eT_ne shape).elim
    | cons a rest =>
        simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.headE, List.headD_cons,
            List.mem_cons_self]
  simp only [Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE,
      List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl first)))

private theorem lift_tail_fibre (f : Fin 4) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    starInventory.fibre (rot f ym)
      (some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lft1Route.resetStart p k))) =
      {Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p k
            (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
            Tile.Construction.Passes.Lift.Lift1RouteJ.eT))} := by
  have h := Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_lift_route p k _
    station_tail_head_member f
  rw [show (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
      Tile.Construction.Passes.Lift.Lift1RouteJ.eT).ind = ym by rfl,
    show Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR
        (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
        Tile.Construction.Passes.Lift.Lift1RouteJ.eT) =
      .resetStart by rfl] at h
  exact h

private theorem copy_tail_fibre (f : Fin 4) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (j : Fin 2) (mu : Bool) :
    starInventory.fibre (rot f ym)
      (some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
            (Tile.Construction.Passes.Lift.Lft1Route.resetStart p .D)))) =
      {Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Passes.Lift.LftCopyGrammar.copyRouteTile p j mu
          (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
              Tile.Construction.Passes.Lift.Lift1RouteJ.eT))} := by
  have h := Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_route p j mu _
    station_tail_head_member f
  rw [show (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
      Tile.Construction.Passes.Lift.Lift1RouteJ.eT).ind = ym by rfl,
    show Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR
        (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
        Tile.Construction.Passes.Lift.Lift1RouteJ.eT) =
      .resetStart by rfl] at h
  exact h

private theorem lift_station_result
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (s :
        Tile.Construction.Passes.Lift.Lft1Control.State) (b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b
        (Tile.Construction.Passes.Lift.Lft1Control.written s b))
    (f : Fin 4) (d : Direction 3) (l : Tile.Construction.Passes.Lift.Lift1J.LL)
    (hl : en.t d = some l) (he : d ≠ en.ind)
    (u : PhysicalTile 3 String)
    (hu : u ∈ starInventory.stock)
    (face : u (rot f d).opposite =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Lift.Lift1J.spellG
          (Tile.Construction.Passes.Lift.Lift1J.tag p s b l)))) :
    SameBlock u := by
  rcases station_output p b _ en hen d l hl he with
      ⟨n, hn, hd, hlabel⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
  · rw [hd, ← station_rot_opposite, Direction.opposite_opposite, hlabel] at face
    exact fibre_block f (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s b n)
      (station_lift_mem p s b n hn) n.ind
      (Tile.Construction.Passes.Lift.Lift1J.spellG (Tile.Construction.Passes.Lift.Lift1J.tag p s b
          (Tile.Construction.Passes.Lift.Lift1J.inLab n))) u hu
      (Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_lift_station p s b n hn f)
          face
  · rw [← station_rot_opposite] at face
    change u (rot f zm) = some (Tile.Construction.Frames.Frozen.label f
      (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell
          (.lo p (Tile.Construction.Passes.Lift.Lft1Control.step s b) 3))) at face
    exact fibre_block f
      (Tile.Construction.Passes.Lift.Lft1Reader.readerTile p
          (Tile.Construction.Passes.Lift.Lft1Control.step s b) false .lu)
      (lift_lu_mem p (Tile.Construction.Passes.Lift.Lft1Control.step s b)) zm
      (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell
          (.lo p (Tile.Construction.Passes.Lift.Lft1Control.step s b) 3)) u hu
      (lift_lu_fibre f p (Tile.Construction.Passes.Lift.Lft1Control.step s b)) face
  · rw [← station_rot_opposite] at face
    change u (rot f ym) = some (Tile.Construction.Frames.Frozen.label f
      (Tile.Construction.Passes.Lift.Lift1J.spellG (.rdr p
          (Tile.Construction.Passes.Lift.Lft1Control.step s b) .reset))) at face
    cases hk : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Tile.Construction.Passes.Lift.Lft1Control.step s b) with
    | none =>
        exact star_reset_block p (Tile.Construction.Passes.Lift.Lft1Control.step s b) hk f u hu face
    | some key =>
        rw [Tile.Construction.Passes.Lift.Lift1J.final_reset_spell p _ key hk] at face
        exact fibre_block f
          (Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p key
              (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
              Tile.Construction.Passes.Lift.Lift1RouteJ.eT))
          (station_lift_route_mem p key _ station_tail_head_member) ym
          (Tile.Construction.Passes.Lift.Lft1Route.resetStart p key) u hu (lift_tail_fibre f p key)
              face
  · have hd : d = (branchEntry (!b)).ind.opposite := by
      simpa only [Tile.Construction.Passes.Lift.Lift1J.dirF, branchEntry] using
        nonprivate_output_dir p b _ en hen d (.branch (!b)) hl he rfl
    have hlabel :
        Tile.Construction.Passes.Lift.Lift1J.spellG (Tile.Construction.Passes.Lift.Lift1J.tag p s b
            (.branch (!b))) =
          Tile.Construction.Passes.Lift.Lift1J.spellG
            (Tile.Construction.Passes.Lift.Lift1J.tag p s (!b)
                (Tile.Construction.Passes.Lift.Lift1J.inLab (branchEntry (!b)))) := by
      rw [branchEntry_inLab]
      rfl
    rw [hd, ← station_rot_opposite, Direction.opposite_opposite, hlabel] at face
    have hn := branchEntry_mem p (!b) (Tile.Construction.Passes.Lift.Lft1Control.written s (!b))
    exact fibre_block f (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s (!b)
        (branchEntry (!b)))
      (station_lift_mem p s (!b) _ hn) (branchEntry (!b)).ind
      (Tile.Construction.Passes.Lift.Lift1J.spellG
        (Tile.Construction.Passes.Lift.Lift1J.tag p s (!b)
            (Tile.Construction.Passes.Lift.Lift1J.inLab (branchEntry (!b))))) u hu
      (Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_lift_station p s (!b) _ hn f)
          face

private theorem copy_station_result
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (j : Fin 2) (mu b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent) (hen : en ∈
        Tile.Construction.Passes.Lift.Lift1J.ents p b b)
    (f : Fin 4) (d : Direction 3) (l : Tile.Construction.Passes.Lift.Lift1J.LL)
    (hl : en.t d = some l) (he : d ≠ en.ind)
    (u : PhysicalTile 3 String)
    (hu : u ∈ starInventory.stock)
    (face : u (rot f d).opposite = some (Tile.Construction.Frames.Frozen.label f
      (Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu
          (Tile.Construction.Passes.Lift.Lift1J.tag p
          Tile.Construction.Passes.Lift.CopyFamily.identityState b l)))) :
    SameBlock u := by
  rcases station_output p b b en hen d l hl he with
      ⟨n, hn, hd, hlabel⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
  · rw [hd, ← station_rot_opposite, Direction.opposite_opposite, hlabel] at face
    exact fibre_block f (Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p j mu b n)
      (Tile.Construction.Passes.Lift.LftCopyGrammar.copy_mem_lft _
        (Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.station_mem p j mu b n hn))
      n.ind (Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu
        (Tile.Construction.Passes.Lift.Lift1J.tag p
            Tile.Construction.Passes.Lift.CopyFamily.identityState b
            (Tile.Construction.Passes.Lift.Lift1J.inLab n))) u hu
      (Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_station p j mu b n hn f)
          face
  · rw [← station_rot_opposite] at face
    have hlabel :
        Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu
          (Tile.Construction.Passes.Lift.Lift1J.tag p
              Tile.Construction.Passes.Lift.CopyFamily.identityState b (.lo true 3)) =
        Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
          (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell
              (.lo p Tile.Construction.Passes.Lift.CopyFamily.identityState 3)) := by
      simp only [Tile.Construction.Passes.Lift.Lift1J.tag,
          Tile.Construction.Passes.Lift.Lift1J.tag',
          Tile.Construction.Passes.Lift.CopyFamily.identity_step]
      rfl
    rw [hlabel] at face
    exact fibre_block f (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p j mu)
        (copy_lu_mem p j mu) zm
      (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
        (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell
            (.lo p Tile.Construction.Passes.Lift.CopyFamily.identityState 3))) u hu
      (copy_lu_fibre f p j mu) face
  · rw [← station_rot_opposite] at face
    have hlabel :
        Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu (Tile.Construction.Passes.Lift.Lift1J.tag
            p Tile.Construction.Passes.Lift.CopyFamily.identityState b .reset) =
        Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
            (Tile.Construction.Passes.Lift.Lft1Route.resetStart p .D) := by
      change Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
        (Tile.Construction.Passes.Lift.Lift1J.spellG
          (.rdr p (Tile.Construction.Passes.Lift.Lft1Control.step
              Tile.Construction.Passes.Lift.CopyFamily.identityState b) .reset)) = _
      rw [Tile.Construction.Passes.Lift.CopyFamily.identity_step,
        Tile.Construction.Passes.Lift.Lift1J.final_reset_spell p _ .D
            Tile.Construction.Passes.Lift.PaintLiftCopy.identity_key]
    rw [hlabel] at face
    exact fibre_block f
      (Tile.Construction.Passes.Lift.LftCopyGrammar.copyRouteTile p j mu
          (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
          Tile.Construction.Passes.Lift.Lift1RouteJ.eT))
      (Tile.Construction.Passes.Lift.LftCopyGrammar.copy_mem_lft _
        (Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.route_mem p j mu _
            station_tail_head_member))
      ym (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
          (Tile.Construction.Passes.Lift.Lft1Route.resetStart p .D)) u hu
      (copy_tail_fibre f p j mu) face
  · have hd : d = (branchEntry (!b)).ind.opposite := by
      simpa only [Tile.Construction.Passes.Lift.Lift1J.dirF, branchEntry] using
        nonprivate_output_dir p b b en hen d (.branch (!b)) hl he rfl
    have hlabel :
        Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu
          (Tile.Construction.Passes.Lift.Lift1J.tag p
              Tile.Construction.Passes.Lift.CopyFamily.identityState b (.branch (!b))) =
        Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu
          (Tile.Construction.Passes.Lift.Lift1J.tag p
              Tile.Construction.Passes.Lift.CopyFamily.identityState (!b)
            (Tile.Construction.Passes.Lift.Lift1J.inLab (branchEntry (!b)))) := by
      rw [branchEntry_inLab]
      rfl
    rw [hd, ← station_rot_opposite, Direction.opposite_opposite, hlabel] at face
    have hn := branchEntry_mem p (!b) (!b)
    exact fibre_block f (Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p j mu (!b)
        (branchEntry (!b)))
      (Tile.Construction.Passes.Lift.LftCopyGrammar.copy_mem_lft _
        (Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.station_mem p j mu (!b) _
            hn))
      (branchEntry (!b)).ind (Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu
        (Tile.Construction.Passes.Lift.Lift1J.tag p
            Tile.Construction.Passes.Lift.CopyFamily.identityState (!b)
          (Tile.Construction.Passes.Lift.Lift1J.inLab (branchEntry (!b))))) u hu
      (Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_station p j mu (!b) _ hn
          f) face

/-! ## Whole-stock cone clause -/

private theorem Native.outputs (a : Native) (f : Fin 4)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (e : Direction 3) (L : String)
    (source : Tile.Construction.Frames.Frozen.tile f a.tile e = some L)
    (neighbour : u e.opposite = some L)
    (he : e ≠ rot f a.dir) :
    SameBlock u ∨ TRVChild u e := by
  let d : Direction 3 := (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow f.val)).symm e
  have hd : rot f d = e := Equiv.apply_symm_apply _ e
  have he' : d ≠ a.dir := by
    intro same
    exact he (hd.symm.trans (congrArg (rot f) same))
  rw [Tile.Construction.Frames.Frozen.tile_apply] at source
  obtain ⟨base, native, label⟩ := Option.map_eq_some_iff.mp source
  change a.tile d = some base at native
  have receiver : u (rot f d).opposite = some (Tile.Construction.Frames.Frozen.label f base) := by
    rw [hd, label]
    exact neighbour
  have result : SameBlock u ∨ TRVChild u (rot f d) := by
    cases a with
    | liftStation p s b en hen =>
      change Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s b en d =
          some base at native
      rw [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_eq] at native
      change ((en.t d).map (tag p s b)).map spellG = some base at native
      rw [Option.map_map] at native
      obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp native
      exact Or.inl (lift_station_result p s b en hen f d l hl he' u hu receiver)
    | liftRoute p key en hen =>
      change (en.t d).map (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p key) =
          some base at native
      obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp native
      exact lift_route_output p key en hen f d l hl he' u hu receiver
    | copyStation p pass mu b en hen =>
      change ((en.t d).map (tag p identityState b)).map (spellG2 pass mu) =
        some base at native
      rw [Option.map_map] at native
      obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp native
      exact Or.inl (copy_station_result p pass mu b en hen f d l hl he' u hu receiver)
    | copyRoute p pass mu en hen =>
      change (en.t d).map (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mu)) =
        some base at native
      obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp native
      exact copy_route_output p pass mu en hen f d l hl he' u hu receiver
  simpa only [hd] using result

/-- The row-22 cone block, on every original family tile in every frame. -/
theorem lftCopy_case (s : Src) : Case s := by
  apply case_of_outputs
  intro u e hu hpos he
  obtain ⟨L,h1,h2⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨a,ha⟩ := Native.of_member s.2.val s.2.property
  have oriented : OrientedBy RecvLft s.2.val a.dir := by
    rw [ha]
    exact a.oriented
  have hi := input_eq_of_oriented s a.dir oriented
  exact Native.outputs a s.1 u hu e L
    (by simpa only [tileRaw,ha] using h1) h2
    (by simpa only [hi] using he)

/-- The row-22 cone block on every original family tile in every frame. -/
theorem case (s : Src) : Case s := lftCopy_case s

end Tile.Construction.Orientation.Lft

#print axioms Tile.Construction.Orientation.Lft.case
#print axioms Tile.Construction.Orientation.Lft.lftCopy_case
#print axioms Tile.Construction.Orientation.Lft.hin
#print axioms Tile.Construction.Orientation.Lft.hinOK
#print axioms Tile.Construction.Orientation.Lft.tile_mem
