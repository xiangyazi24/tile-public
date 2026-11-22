/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Progress.CaseHeadNoClaim
import Tile.Construction.Tower.Chronology
import Tile.Construction.Arm.Cube
import Tile.Construction.Intake.Bands
import Tile.Construction.Labels.SenderOutputs

/-! Foreign outgoing material at an actual receiver's intake.
The envelope excludes deep sites and the centre claim. The sender induction
retains the actual dispatch root and chain bay; no incoming-edge or payload
identity is assumed for an independent outgoing occurrence. -/
set_option autoImplicit false
namespace Tile.Construction.Labels.ForeignIntakeGeometry
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Invariant.RootOwnership
open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Actual
variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw) (materials :
      SourceMaterial.AuthenticatedMaterials ancestry)

include materials

/-- Foreign actual material cannot occupy a receiver site deeper than its envelope. -/
theorem foreign_not_deep (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hne : x.owner ≠ c.receiver)
    (hp : (history.placement o).position = r.move.1)
    (hd : DeepIn code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed c.receiver)
        r.move.1) : False := by
  have hc := Tile.Construction.Intake.ReceiverCube.receiverCube c r
  have he := Tile.Construction.Tower.Sites.registrationEnvelope code hcode hseed st history raw
      ancestry materials o
  rw [hx] at he
  change EnvelopeAt code.tiles.length x.owner True (history.placement o).position at he
  rcases he with ho | ⟨-,f,-,hdepth⟩
  · rw [hp,hc] at ho
    exact hne (embed_injective ho.symm)
  · rw [hp,hc] at hdepth
    have := hd f
    omega

/-- No foreign exporter occupies the claim centre, without a selected sender. -/
theorem foreign_no_claim (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hne : x.owner ≠ c.receiver)
    (hp : (history.placement o).position = r.move.1) : ¬ IsClaim r := by
  intro hclaim
  cases r <;> first | exact hclaim.elim | skip
  apply foreign_not_deep ancestry materials o x hx c .claim hne hp
  change DeepIn code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed c.receiver)
      (c.centre hcode hseed)
  rw [Tile.Construction.Intake.ReceiverCube.context_centre]
  exact centre_deepIn code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed
      c.receiver)

omit materials

/-- The actual sender induction already supplies the outgoing chain invariant. -/
theorem registered_O_at (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x) :
    ∃ (ρ : Dispatch.Root) (bay : Fin 3), O_at code hcode hseed ρ bay x := by
  obtain ⟨ρ,bay,-,-,-,-,-,-,hO⟩ := Tile.Construction.Labels.SenderOutputs.outgoing_O
    (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed) ancestry o x hx
  obtain ⟨b,-,hb,-⟩ := hO
  exact ⟨ρ,b,hb⟩

/-- At a foreign intake coincidence the actual chain's destination is this receiver.
This names the chain's own outgoing edge, not the receiver's incoming face. -/
theorem foreign_destination (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hne : x.owner ≠ c.receiver)
    (hp : (history.placement o).position = r.move.1)
    {ρ : Dispatch.Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x) :
    Tile.Construction.Model.ServiceInstallLayout.destination
      (ρ.word.sender,Tile.Construction.Model.ServiceInstallLayout.exitSide
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay) = c.receiver := by
  have hn := (ancestry.registration o).node_eq
  rw [hx] at hn
  have hxpos : x.position = (history.placement o).position := congrArg Prod.fst hn
  have hc := Tile.Construction.Intake.ReceiverCube.receiverCube c r
  rw [← hp,← hxpos] at hc
  have howner : x.owner = ρ.word.sender := by
    obtain ⟨-,-,s,-,idx,i,-,hsend,-⟩ := hO
    exact hsend
  rcases Tile.Construction.Arm.Cube.o_cube hO with ho | ho
  · have he : ρ.word.sender = c.receiver := embed_injective (ho.symm.trans hc)
    exact (hne (howner.trans he)).elim
  · exact embed_injective (ho.symm.trans hc)

/-- The actual foreign coincidence is outside its dispatch root's owner cube. -/
theorem foreign_outside (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hne : x.owner ≠ c.receiver) (hp : (history.placement o).position = r.move.1)
    {ρ : Dispatch.Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) x.position ≠
      Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender := by
  intro he
  have hn := (ancestry.registration o).node_eq
  rw [hx] at hn
  have hxpos : x.position = (history.placement o).position := congrArg Prod.fst hn
  have hc := Tile.Construction.Intake.ReceiverCube.receiverCube c r
  rw [← hp,← hxpos,he] at hc
  have howner : x.owner = ρ.word.sender := by
    obtain ⟨-,-,s,-,idx,i,-,hsend,-⟩ := hO
    exact hsend
  exact hne (howner.trans (embed_injective hc))

end Actual

/-- A non-DELAY leg's actual run kind is non-DELAY. -/
theorem at_not_delay {n : Nat} {ρ : Dispatch.Root} {bay : Fin 3} {s idx i : Nat}
    {ctx : RunContext} {frame : NativeFrame} (h : At n ρ bay s idx i ctx frame)
    (hd : ∀ j, segAt bay idx ≠ .dly j) : ∀ run, ctx.kind ≠ .delay run := by
  intro run hrun
  have hcl := h.2.2.2.2
  cases hseg : segAt bay idx with
  | dly j => exact hd j hseg
  | out => rw [hseg] at hcl; rw [hcl.2.2.1] at hrun; cases hrun
  | lift =>
    rw [hseg] at hcl
    rcases hcl.2 with ⟨-,⟨p,hp⟩,-⟩ | ⟨-,⟨p,hp⟩,-⟩ | ⟨-,⟨p,hp⟩,-⟩ <;>
      rw [hp] at hrun <;> cases hrun
  | trv j => rw [hseg] at hcl; obtain ⟨-,-,⟨p,hp⟩,-⟩ := hcl; rw [hp] at hrun; cases hrun
  | tdm j => rw [hseg] at hcl; obtain ⟨-,h3,p,hp,-⟩ := hcl; rw [hp] at hrun; cases hrun
  | tdn => rw [hseg] at hcl; obtain ⟨-,h3,p,hp,-⟩ := hcl; rw [hp] at hrun; cases hrun

/-- Only non-DELAY legs can leave the sender cube. The actual frame, pass,
word and control clause are retained from `O_at`. -/
theorem o_std_or_home {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (h : O_at code hcode hseed ρ bay x) :
    Tile.Construction.Progress.FiniteEnvelope.InCube code ρ.word.sender x.position ∨
    ∃ s idx i : Nat, ρ.frame.turn.val = s % 4 ∧
      At code.tiles.length ρ bay s idx i x.source.context x.frame ∧
      (∀ j, segAt bay idx ≠ .dly j) ∧
      x.frame = fr code.tiles.length ρ bay s idx i ∧
      (legAt code.tiles.length bay idx).lo ≤ (i : Int) ∧
      (i : Int) ≤ (legAt code.tiles.length bay idx).hi := by
  obtain ⟨-,-,s,hs,idx,i,hAt⟩ := h
  have hidx := hAt.1
  have hlen := hAt.2.2.1
  have hcl := hAt.2.2.2.2
  have finish : (∀ j, segAt bay idx ≠ .dly j) →
      x.frame = fr code.tiles.length ρ bay s idx i →
      (i : Int) ≤ (legAt code.tiles.length bay idx).hi →
      ∃ s idx i : Nat, ρ.frame.turn.val = s % 4 ∧
        At code.tiles.length ρ bay s idx i x.source.context x.frame ∧
        (∀ j, segAt bay idx ≠ .dly j) ∧
        x.frame = fr code.tiles.length ρ bay s idx i ∧
        (legAt code.tiles.length bay idx).lo ≤ (i : Int) ∧
        (i : Int) ≤ (legAt code.tiles.length bay idx).hi := by
    intro hd hfr hhi
    refine ⟨s,idx,i,hs,hAt,hd,hfr,?_,hhi⟩
    rw [legAt_lo _ bay hidx]
    exact Nat.cast_nonneg _
  cases hseg : segAt bay idx with
  | out =>
    right
    rw [hseg] at hcl
    obtain ⟨rfl,hfr,-,-⟩ := hcl
    obtain ⟨-,hhi,-⟩ := out_leg code.tiles.length bay hidx hseg
    exact finish (not_dly_out hseg) hfr (by rw [hhi]; rfl)
  | lift =>
    right
    rw [hseg] at hcl
    obtain ⟨hfr,hcases⟩ := hcl
    obtain ⟨-,hhi,-⟩ := lift_leg code.tiles.length bay hidx hseg
    apply finish (not_dly_lift hseg) hfr
    rw [hhi]
    rcases hcases with ⟨rfl,-⟩ | ⟨rfl,-⟩ | ⟨rfl,-⟩ <;> norm_num
  | trv j =>
    right
    rw [hseg] at hcl
    obtain ⟨hfr,hi,-,-⟩ := hcl
    obtain ⟨-,hhi,-⟩ := trv_leg code.tiles.length bay hidx hseg
    exact finish (not_dly_trv hseg) hfr (by rw [hhi]; exact_mod_cast hi)
  | tdm j =>
    right
    rw [hseg] at hcl
    obtain ⟨hfr,hi,-⟩ := hcl
    obtain ⟨hhi,-⟩ := tdm_leg code.tiles.length bay hidx hseg
    exact finish (not_dly_tdm hseg) hfr (by rw [hhi]; omega)
  | tdn =>
    right
    rw [hseg] at hcl
    obtain ⟨hfr,hi,-⟩ := hcl
    obtain ⟨-,hhi,-⟩ := tdn_leg code.tiles.length bay hidx hseg
    exact finish (fun j hj => by rw [hseg] at hj; cases hj) hfr (by rw [hhi]; omega)
  | dly j =>
    left
    rw [hseg] at hcl
    obtain ⟨run,hctx,hfr,hF,hg,-,hw,hG⟩ := hcl
    obtain ⟨-,hdz,hmem⟩ := dly_leg code.tiles.length bay hidx hseg
    have hk : x.source.context.kind = .delay run := by rw [hctx]
    have hrl : run.word.bits.length = Tile.Construction.Model.Scale.wordLengthR5
        code.tiles.length := by rw [← hlen,hctx]
    have holen : run.original.bits.length = Tile.Construction.Model.Scale.wordLengthR5
        code.tiles.length := by
      rw [← hrl]
      exact (Tile.Construction.Passes.Delay.Word.stageRow_length _ _).symm
    have hbox := Tile.Construction.Passes.Delay.Cube.delay_moves_box x.source run hk
      (by rw [hrl]; have := two_le_L code.tiles.length; omega) x.frame.turn
      (List.getElem_mem x.index.isLt)
    rw [hrl] at hbox
    have hF0 : run.entryFrame = Tile.Construction.Passes.Out.OutgoingFrames.legFrame
        code.tiles.length
        (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s
            (legAt code.tiles.length bay idx) 0 := by
      rw [hF]
      unfold fr
      simp
    have hframe := Tile.Construction.Passes.Out.OutgoingFrames.delay_frame code.tiles.length run hF0
        hdz
    have hGd : (run.generation : Int) ≤ Tile.Construction.Chain.Footprint.dlyLast
        code.tiles.length := by
      have he := Tile.Construction.Chain.DelayBox.lastPass_eq_dlyLast (w := run.original.bits)
          code.tiles.length holen
      have hg' : (run.generation : Int) ≤ (Tile.Construction.Passes.Delay.Generation.lastGeneration
          run.original.bits : Int) := by
        exact_mod_cast hG
      exact hg'.trans (le_of_eq he)
    change Blocks.blockIndex _ (x.frame.place x.localMove.1) = _
    rw [hfr,hframe,Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place]
    apply Tile.Construction.Passes.Delay.Cube.delay_leg_cube code.tiles.length _ s hmem
        (Nat.cast_nonneg _)
    · unfold Tile.Construction.Chain.Footprint.dlyLast at hGd
      have : (2 : Int) ≤ Tile.Construction.Chain.RetentionHome.Lz code.tiles.length := by
        unfold Tile.Construction.Chain.RetentionHome.Lz
        exact_mod_cast two_le_L code.tiles.length
      omega
    · exact hbox

/-- The exact five crossing windows for any outgoing occurrence outside its owner.
This is a source-indexed geometric witness, not an asserted payload identity. -/
theorem o_cross_window {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (h : O_at code hcode hseed ρ bay x)
    (hout : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        x.position ≠
      Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) :
    ∃ (s idx i : Nat) (site : Tile.Construction.Chain.RetentionHome.Site), ρ.frame.turn.val = s %
        4 ∧
      At code.tiles.length ρ bay s idx i x.source.context x.frame ∧
      Tile.Construction.Chain.CrossSplit.siteLeg code.tiles.length site =
          chainLegAt code.tiles.length bay idx ∧
      (Tile.Construction.Chain.RetentionHome.leg code.tiles.length site).lo ≤ (i : Int) ∧
      (i : Int) ≤ (Tile.Construction.Chain.RetentionHome.leg code.tiles.length site).hi ∧
      Tile.Construction.Chain.Footprint.stdBox code.tiles.length
          (Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1) ∧
      x.position = Tile.Construction.Chain.RetentionHome.place code.tiles.length
          (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s
        ((Tile.Construction.Chain.RetentionHome.leg code.tiles.length site).place (i : Int)
          (Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1)) := by
  rcases o_std_or_home h with home | ⟨s,idx,i,hs,hAt,hd,hfr,hlo,hhi⟩
  · exact (hout home).elim
  have hm : x.localMove ∈ x.source.moves x.frame.turn := List.getElem_mem _
  have hbox := std_piece_box x.source (at_not_delay hAt hd)
    (by rw [hAt.2.2.1]; have := two_le_L code.tiles.length; omega) x.frame.turn hm
  rw [hAt.2.2.1] at hbox
  have hpos : x.position = Tile.Construction.Chain.RetentionHome.place code.tiles.length
      (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s
      ((legAt code.tiles.length bay idx).place (i : Int)
          (Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1)) := by
    change x.frame.place x.localMove.1 = _
    rw [hfr]
    unfold fr
    exact Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place _ _ _ _ _ _
  have hk := kind_std code.tiles.length bay hAt.1 hd
  rcases Tile.Construction.Chain.CrossSplit.chain_split code.tiles.length
      ⟨s % 4,Nat.mod_lt _ (by norm_num)⟩
    (chainLegAt_mem code.tiles.length bay hAt.1) hlo hhi (by rw [hk]; exact hbox) with
    home | ⟨site,hsite,hl,hh⟩
  · apply (hout ?_).elim
    rw [hpos,place_mod,Tile.Construction.Chain.RetentionCommit.place_eq_at]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at _ _ home
  · refine ⟨s,idx,i,site,hs,hAt,hsite,hl,hh,hbox,?_⟩
    rw [hpos,← Tile.Construction.Chain.CrossSplit.siteLeg_place, hsite]
    rfl

/-- Each receiving strip lies in the corresponding strict intake quadrant. -/
theorem strip_band {H : Int} (hH : 125 ≤ H) (f : Fin 4) (v : Tile.Construction.Model.Scale.Pt)
    (h : Tile.Construction.Chain.RetentionCommit.InStrip H f v) :
    ∃ u : Tile.Construction.Model.Scale.Pt, Tile.Construction.Intake.Bands.Band u ∧ v =
        Tile.Construction.Model.ServiceInstallLayout.rotSide f u := by
  obtain ⟨x,y,z⟩ := v
  fin_cases f <;> simp only [Tile.Construction.Chain.RetentionCommit.InStrip] at h
  · exact ⟨(x,y,z),⟨by dsimp only; omega,by dsimp only; omega⟩,rfl⟩
  · exact ⟨(-y,x,z),⟨by dsimp only; omega,by dsimp only; omega⟩,by
      simp [Tile.Construction.Model.ServiceInstallLayout.rotSide]⟩
  · exact ⟨(-x,-y,z),⟨by dsimp only; omega,by dsimp only; omega⟩,by
      simp [Tile.Construction.Model.ServiceInstallLayout.rotSide]⟩
  · exact ⟨(y,-x,z),⟨by dsimp only; omega,by dsimp only; omega⟩,by
      simp [Tile.Construction.Model.ServiceInstallLayout.rotSide]⟩

/-- The five-window witness locates the point in its actual crossed receiving strip. -/
theorem o_cross_strip {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (h : O_at code hcode hseed ρ bay x)
    (hout : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        x.position ≠
      Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) :
    ∃ v : Tile.Construction.Model.Scale.Pt,
      Tile.Construction.Chain.RetentionCommit.InStrip (Tile.Construction.Model.Repr.halfScale
          code.tiles.length)
        (Tile.Construction.Model.ServiceInstallLayout.exitSide
            (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay) v ∧
      x.position = Tile.Construction.Chain.RetentionCommit.at_ code.tiles.length
        (Tile.Construction.Encoding.GridLayout.slice.embed
            (Tile.Construction.Model.ServiceInstallLayout.destination
          (ρ.word.sender,Tile.Construction.Model.ServiceInstallLayout.exitSide
              (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay))) v := by
  obtain ⟨s,idx,i,site,hs,hAt,hsite,hlo,hhi,hbox,hpos⟩ := o_cross_window h hout
  let sd : Fin 4 := ⟨s % 4,Nat.mod_lt _ (by norm_num)⟩
  have hsd : sd = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side := by
    apply Fin.ext
    change s % 4 = _
    rw [← hs,ρ.frame_eq]
  have hface : Tile.Construction.Chain.RetentionCommit.face sd site =
      Tile.Construction.Model.ServiceInstallLayout.exitSide
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay := by
    rw [crossFace_exit code.tiles.length bay
      (chainLegAt_mem_chainOf code.tiles.length bay hAt.1) hsite sd,hsd]
  have hnot : ¬ Tile.Construction.Chain.RetentionCommit.InCube
      (Tile.Construction.Model.Repr.halfScale code.tiles.length)
      (Tile.Construction.Model.Scale.rot ((Tile.Construction.Chain.RetentionHome.leg
          code.tiles.length site).place (i : Int)
        (Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1)) (s % 4)) := by
    intro hin
    apply hout
    rw [hpos,place_mod,Tile.Construction.Chain.RetentionCommit.place_eq_at]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at _ _ hin
  have hstrip := Tile.Construction.Chain.RetentionCommit.strip_of_outside code.tiles.length sd site
      (i : Int)
    (Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1) hlo hhi hbox hnot
  change Tile.Construction.Chain.RetentionCommit.InStrip _
      (Tile.Construction.Chain.RetentionCommit.face sd site) _ at hstrip
  have hpoint := hpos
  rw [place_mod,Tile.Construction.Chain.RetentionCommit.place_eq_at,
    Tile.Construction.Chain.RetentionCommit.at_recv code.tiles.length _
        (Tile.Construction.Chain.RetentionCommit.face sd site)] at hpoint
  rw [hface] at hpoint hstrip
  rw [← Tile.Construction.Model.ServiceInstallLayout.embed_destination
    (ρ.word.sender,Tile.Construction.Model.ServiceInstallLayout.exitSide
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay)] at hpoint
  exact ⟨_,hstrip,hpoint⟩

section ActualEdge
variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw) (materials :
      SourceMaterial.AuthenticatedMaterials ancestry)
include materials

/-- A foreign coincidence identifies the exact incoming macro-edge.
The proof uses the two sources' point geometry, without identifying their words. -/
theorem foreign_edge (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hne : x.owner ≠ c.receiver) (hr : r ∈ intakeRoles hcode hseed c)
    (hp : (history.placement o).position = r.move.1)
    {ρ : Dispatch.Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x) :
    (ρ.word.sender,Tile.Construction.Model.ServiceInstallLayout.exitSide
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay) =
      Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side := by
  have hdest := foreign_destination ancestry o x hx c r hne hp hO
  obtain ⟨v,hstrip,hpoint⟩ := o_cross_strip hO (foreign_outside ancestry o x hx c r hne hp hO)
  rw [hdest] at hpoint
  obtain ⟨u,hu,hm⟩ := Tile.Construction.Intake.Bands.intake_band c r
    (Tile.Construction.Intake.Bands.isIntake_of_mem c r hr)
        (foreign_no_claim ancestry materials o x hx c r hne hp)
  have hn := (ancestry.registration o).node_eq
  rw [hx] at hn
  have hxpos : x.position = (history.placement o).position := congrArg Prod.fst hn
  have he : v = Tile.Construction.Model.ServiceInstallLayout.rotSide
      (Tile.Construction.Model.ServiceInstallLayout.opp c.side) u :=
    Tile.Construction.Intake.Bands.at_inj _ _ (hpoint.symm.trans (hxpos.trans (hp.trans hm)))
  obtain ⟨w,hw,hv⟩ := strip_band (by have := Tile.Construction.Chain.RetentionCommit.half_ge
                                      code.tiles.length; omega) _ v hstrip
  have hface : Tile.Construction.Model.ServiceInstallLayout.exitSide
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay =
      Tile.Construction.Model.ServiceInstallLayout.opp c.side := by
    by_contra hne
    exact Tile.Construction.Intake.Bands.band_apart _ _ hne w u hw hu (hv.symm.trans he)
  apply (Tile.Construction.Model.ServiceInstallLayout.eq_incoming_iff _ _ _).mp
  refine ⟨hdest,?_⟩
  change Tile.Construction.Model.ServiceInstallLayout.opp _ = _
  rw [hface,Tile.Construction.Model.ServiceInstallLayout.opp_opp]

end ActualEdge

end
end Tile.Construction.Labels.ForeignIntakeGeometry

open Tile.Construction.Labels.ForeignIntakeGeometry in
#print axioms registered_O_at
open Tile.Construction.Labels.ForeignIntakeGeometry in
#print axioms foreign_destination

open Tile.Construction.Labels.ForeignIntakeGeometry in
#print axioms o_cross_window

open Tile.Construction.Labels.ForeignIntakeGeometry in
#print axioms foreign_edge
