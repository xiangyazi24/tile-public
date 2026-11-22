/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Labels.ForeignIntakeDisjoint
import Tile.Construction.Labels.ForeignIntakeCoupling
import Tile.Construction.Invariant.ReceiverInput

/-! Actual Q6 entry provenance and foreign final-TDN word coupling.
The seed and actual outgoing-handoff branches retain their own source data.
An arbitrary chain invariant is never substituted for an actual dispatch. -/
set_option autoImplicit false
namespace Tile.Construction.Labels.ForeignIntakePrefix
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource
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

section History
variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw)

/-- The actual receiver HEAD has either its literal seed anchor or an
actual outgoing parent with the exact Q6 word and first affine frame. -/
theorem receiver_seed_or_handoff (child : history.NonseedOccurrence)
    (c : ReceiverContext code) (role : ReceiverRole hcode hseed c)
    (hreg : (ancestry.registration child).source=.receiver c role) :
    Tile.Construction.Invariant.ReceiverInput.SeedAnchored (hcode := hcode) (hseed := hseed) c ∨
    ∃ (parent : history.NonseedOccurrence) (x : Occurrence),
      (ancestry.registration parent).source=.outgoing x ∧
      x.source.handoff x.frame=some (.q6 c.original true c.firstFrame) := by
  obtain ⟨head,hle,⟨column,index,hhead,hcol,hidx⟩,href,hpos,htile⟩ :=
    Tile.Construction.Progress.ReceiverIdentity.receiver_head_root ancestry hreg
  rcases ancestry.source_edge head with hinit | ⟨parent,hparent,hedge⟩
  · rw [hhead] at hinit
    obtain ⟨anchor,hword,hrecv,hside,-⟩ := hinit
    exact Or.inl ⟨anchor,hword,hrecv,hside⟩
  · rw [hhead] at hedge
    generalize hps : (ancestry.registration parent).source=ps at hedge
    cases hedge with
    | receiver _ before _ edge =>
      exfalso
      cases edge <;> omega
    | outgoingReceiver x _ _ _ target _ _ _ _ =>
      exact Or.inr ⟨parent,x,hps,target⟩

end History

/-- An actual Q6 handoff preserves both its final delivered bits and the
same physical incoming macro-edge, including the sender and face. -/
theorem handoff_word_edge {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (c : ReceiverContext code) (hO : O_at code hcode hseed ρ bay x)
    (target : x.source.handoff x.frame=some (.q6 c.original true c.firstFrame)) :
    c.original.bits=wFin ρ bay ∧
      (ρ.word.sender,Tile.Construction.Model.ServiceInstallLayout.exitSide
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay)=
        Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side := by
  obtain ⟨w,pass,p,hsrc,hbits⟩ := Tile.Construction.Invariant.ReceiverInput.handoff_q6 target
  have hctx : x.source.context=⟨w,.tdn pass p⟩ := by rw [hsrc]; rfl
  have hframe := Tile.Construction.Intake.DeliveryGeometry.q6_frame hO target
  obtain ⟨-, -,s,hs,idx,i,hidx,hsend,hlen,hbit,hcl⟩ := hO
  rw [hctx] at hcl hsend
  obtain ⟨hseg,hfr⟩ := Tile.Construction.Transport.ReceiverGeometry.tdn_at hcl
  rw [hseg] at hcl
  obtain ⟨-,hpass,q,hkind,hword⟩ := hcl
  refine ⟨hbits.trans hword,?_⟩
  have hface := congrArg NativeFrame.turn hframe
  change c.side+2=Tile.Construction.Model.ServiceInstallLayout.exitSide
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay at hface
  have hsender : c.original.sender=w.sender := by
    rw [hsrc] at target
    simp only [SourcePiece.handoff] at target
    split at target
    · simp at target
    · simp only [Option.some.injEq,HandoffTarget.q6.injEq] at target
      rw [← target.1]
      rfl
  apply Prod.ext
  · exact hsend.symm.trans (hsender.symm.trans c.sender_eq)
  · exact hface.symm

/-- The TDN context clause identifies the actual source word, rather than
only its length or its represented payload. -/
theorem tdn_word {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (hO : O_at code hcode hseed ρ bay x) (j : Fin 12) (p : Bool)
    (hkind : x.source.context.kind=.tdn j p) : x.source.context.word.bits=wFin ρ bay := by
  have hctx : x.source.context=⟨x.source.context.word,.tdn j p⟩ := by
    cases h : x.source.context with
    | mk word kind => simp only [h] at hkind ⊢; cases hkind; rfl
  obtain ⟨-, -,s,hs,idx,i,hidx,hsend,hlen,hbit,hcl⟩ := hO
  rw [hctx] at hcl
  obtain ⟨hseg,-⟩ := Tile.Construction.Transport.ReceiverGeometry.tdn_at hcl
  rw [hseg] at hcl
  obtain ⟨-,hpass,q,hkind,hword⟩ := hcl
  exact hword

/-- The entire final TDN pass has the receiver's exact next-pass frame,
including station atoms that do not themselves carry a handoff. -/
theorem tdn_final_frame {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (c : ReceiverContext code) (hO : O_at code hcode hseed ρ bay x)
    (hkind : x.source.context.kind=.tdn 11 false)
    (hedge : (ρ.word.sender,Tile.Construction.Model.ServiceInstallLayout.exitSide
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay)=
      Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) :
    x.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7))=c.firstFrame := by
  have hctx : x.source.context=⟨x.source.context.word,.tdn 11 false⟩ := by
    cases h : x.source.context with
    | mk word kind => simp only [h] at hkind ⊢; cases hkind; rfl
  obtain ⟨-, -,s,hs,idx,i,hidx,hsend,hlen,hbit,hcl⟩ := hO
  rw [hctx] at hcl
  obtain ⟨hseg,hfr⟩ := Tile.Construction.Transport.ReceiverGeometry.tdn_at hcl
  rw [hseg] at hcl
  obtain ⟨-,hpass,q,hkind,hword⟩ := hcl
  have hi : (i : Int)=(legAt code.tiles.length bay idx).hi := by
    rw [(tdn_leg code.tiles.length bay hidx hseg).2.1]
    have hv := congrArg Fin.val (RunKind.tdn.inj hkind).1
    simp only [Fin.val_natCast] at hv
    omega
  have he : (Tile.Construction.Model.ServiceInstallLayout.exitSide
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay).val =
      (Tile.Construction.Passes.Fan.StructuralWord.chainId bay+s)%4 := by
    rw [Tile.Construction.Intake.DeliveryGeometry.exitSide_eq,← ρ.frame_eq,hs,Nat.add_comm,
        Nat.add_mod_mod]
  rw [hfr]
  unfold fr
  rw [hi,Tile.Construction.Intake.DeliveryGeometry.tdnFrameLanding code.tiles.length ρ.word.sender s
      bay hidx hseg _ he]
  change ⟨Tile.Construction.Intake.Lane.laneCell code.tiles.length
    (ρ.word.sender,Tile.Construction.Model.ServiceInstallLayout.exitSide
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay) 0,
    (ρ.word.sender,Tile.Construction.Model.ServiceInstallLayout.exitSide
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay).2⟩=c.firstFrame
  rw [hedge]
  rfl

/-- Retain the exact source word while putting a structural final-TDN
atom in the legacy consumer frame: a position of the TDN position schedule
(`fullCells`). This is a position-only adapter. -/
theorem tdn_native_consumer_cells (x : Occurrence) (hkind : x.source.context.kind=.tdn 11 false) :
    ∃ (b : Bool) (w : List Bool) (q : Position 3),
      x.source.context.word.bits=b::w ∧
      q ∈ Tile.Construction.Passes.Tdn.KPass.fullCells false b w
          (Tile.Construction.Passes.Tdn.KPass.consumerBase w.length) ∧
      x.localMove.1=Tile.Checker.TreeStock.pos 0 17 (-7)+q := by
  obtain ⟨b,w,hw,hcells⟩ := Tile.Construction.Labels.ForeignIntakeDisjoint.tdn_piece_cells x.source
      x.frame.turn
    x.localMove (List.getElem_mem _) 11 false hkind x.nonemptyWord
  rw [← Tile.Construction.Passes.Lift.TdnTailTraceGeometry.fullCells_local false b w
    (Tile.Construction.Passes.Tdn.KPass.consumerBase w.length)] at hcells
  obtain ⟨q,hq,heq⟩ := List.mem_map.mp hcells
  refine ⟨b,w,q,hw,hq,?_⟩
  have h0 := congrArg Prod.fst heq
  have h1 := congrArg (fun p : Tile.Construction.Model.Scale.Pt => p.2.1) heq
  have h2 := congrArg (fun p : Tile.Construction.Model.Scale.Pt => p.2.2) heq
  simp only [Tile.Construction.Chain.TdnBox.legLocal,
      Tile.Construction.Passes.Tdn.KPass.consumerBase,
      Tile.Construction.Passes.Out.OutgoingFrames.ptOf,
    Tile.Construction.Passes.Tdn.TDNPieceGenerated.pos,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons] at h0 h1 h2
  apply Tile.Construction.Passes.Tdn.KPass.pos_ext <;>
    simp only [Pi.add_apply,Tile.Checker.TreeStock.pos,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] <;> omega

/-- Exact same-word final TDN and actual odd Q6 share no position. The
comparison covers guards and ports as well as ordinary lane positions. -/
theorem same_word_q6_miss (c : ReceiverContext code) (x : Occurrence)
    (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length)
    (hkind : x.source.context.kind=.tdn 11 false)
    (hword : x.source.context.word.bits=c.original.bits)
    (hframe : x.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7))=c.firstFrame)
    (hpoint : x.position=(ReceiverRole.move (hcode := hcode) (hseed := hseed)
      (context := c) (.q6 column index)).1) : False := by
  obtain ⟨b,w,q0,hw,hq0,hlocal⟩ := tdn_native_consumer_cells x hkind
  obtain ⟨g,hg,q,hq,hread,hrole⟩ :=
      Tile.Construction.Labels.ForeignIntakeDisjoint.q6_native_geometry c column index
  have hplace : x.position=c.place q0 := by
    change x.frame.place x.localMove.1=_
    rw [hlocal,← Tile.Construction.Dispatch.Cube.shift_place,hframe,
        Tile.Construction.Intake.DeliveryGeometry.firstFrame_place]
  have hcoordinates : q0=Tile.Construction.Chain.Chain.cp (column.val : Int) q :=
    Tile.Construction.Intake.OwnIntakeRet.place_inj c (hplace.symm.trans (hpoint.trans hrole))
  obtain ⟨κ,k,cell,hcell,⟨hk,hcopy⟩,hpos⟩ := Tile.Construction.Passes.Tdn.Chain.fullCells_kind hq0
  have hbits : b::w=c.original.bits := hw.symm.trans hword
  have hj : column.val≤w.length := by
    have hc : column.val<c.original.bits.length := column.isLt
    have hlen := congrArg List.length hbits
    simp only [List.length_cons] at hlen
    omega
  apply Tile.Construction.Model.ServiceSeam.seam_frame false κ hcell w.length k hk hg (q := q) hq
    column.val hj
  · intro bit hκ hkj
    have hbit := Tile.Construction.Model.ServiceSeam.bitAt_getD (hcopy bit hκ)
    rw [hbits] at hbit
    have hi : w.length-k=column.val := by omega
    rw [hi,List.getD_eq_getElem _ _ column.isLt] at hbit
    exact hread.trans hbit
  · exact hpos.symm.trans hcoordinates

section History
variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw)

/-- A nonseed-fed actual receiver obtains its complete original word from
an actual registered dispatch root on its precise incoming edge. -/
theorem receiver_delivery (child : history.NonseedOccurrence)
    (c : ReceiverContext code) (role : ReceiverRole hcode hseed c)
    (hreg : (ancestry.registration child).source=.receiver c role) :
    Tile.Construction.Invariant.ReceiverInput.SeedAnchored (hcode := hcode) (hseed := hseed) c ∨
    ∃ (parent : history.NonseedOccurrence) (x : Occurrence)
      (src : history.NonseedOccurrence) (dispatch : Dispatch.Occurrence) (bay : Fin 3),
      (ancestry.registration parent).source=.outgoing x ∧
      x.source.handoff x.frame=some (.q6 c.original true c.firstFrame) ∧
      (ancestry.registration src).source=.dispatch dispatch ∧
      O_at code hcode hseed dispatch.source.root bay x ∧
      c.original.bits=wFin dispatch.source.root bay ∧
      (dispatch.source.root.word.sender,Tile.Construction.Model.ServiceInstallLayout.exitSide
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex dispatch.source.root.side) bay)=
          Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side := by
  rcases receiver_seed_or_handoff ancestry child c role hreg with hseed | ⟨parent,x,hx,target⟩
  · exact Or.inl hseed
  · obtain ⟨src,dispatch,bay,hdispatch,hanc,hlt,hO⟩ :=
      Tile.Construction.Labels.ForeignIntakeCoupling.registered_outgoing_dispatch ancestry parent x
          hx
    obtain ⟨hword,hedge⟩ := handoff_word_edge c hO target
    exact Or.inr ⟨parent,x,src,dispatch,bay,hx,target,hdispatch,hO,hword,hedge⟩

end History
/-- In the actual nonseed-handoff branch, a foreign TDN meeting Q6 carries
the receiver's exact original word. The seed branch remains explicit. -/
theorem foreign_q6_word
    {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
        placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw) (materials :
        SourceMaterial.AuthenticatedMaterials ancestry)
    (child : (SourceHistory.finite placements run).NonseedOccurrence)
    (c : ReceiverContext code) (role : ReceiverRole hcode hseed c)
    (hreg : (ancestry.registration child).source=.receiver c role)
    (o : (SourceHistory.finite placements run).NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source=.outgoing x) (hne : x.owner≠c.receiver)
    (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length)
    (hp : ((SourceHistory.finite placements run).placement o).position=
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).1) :
    Tile.Construction.Invariant.ReceiverInput.SeedAnchored (hcode := hcode) (hseed := hseed) c ∨
      x.source.context.word.bits=c.original.bits := by
  rcases receiver_delivery ancestry child c role hreg with hseed | ⟨parent,y,src₂,d₂,bay₂,
      hy,target,h₂,hO₂,hword₂,hedge₂⟩
  · exact Or.inl hseed
  · obtain ⟨src₁,d₁,bay₁,h₁,hanc₁,hlt₁,hO₁⟩ :=
      Tile.Construction.Labels.ForeignIntakeCoupling.registered_outgoing_dispatch ancestry o x hx
    have hedge₁ := Tile.Construction.Labels.ForeignIntakeGeometry.foreign_edge ancestry materials o
        x hx c
      (.q6 column index) hne (Tile.Construction.Progress.CaseHeadNoClaim.mem_intakeRoles c _
          trivial) hp hO₁
    have hw := Tile.Construction.Labels.ForeignIntakeCoupling.registered_dispatch_edge_wFin_unique
        ancestry
      src₁ src₂ d₁ d₂ bay₁ bay₂ h₁ h₂ (hedge₁.trans hedge₂.symm)
    have hkind := Tile.Construction.Labels.ForeignIntakeDisjoint.foreign_q6_final ancestry materials
        o x hx c
      column index hne hp hO₁
    exact Or.inr ((tdn_word hO₁ 11 false hkind).trans (hw.trans hword₂.symm))

/-- Any surviving actual foreign Q6 coincidence would have to be seed-fed.
The entire nonseed-handoff branch, including guards and ports, is excluded. -/
theorem foreign_q6_seed_only
    {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
        placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw) (materials :
        SourceMaterial.AuthenticatedMaterials ancestry)
    (child : (SourceHistory.finite placements run).NonseedOccurrence)
    (c : ReceiverContext code) (role : ReceiverRole hcode hseed c)
    (hreg : (ancestry.registration child).source=.receiver c role)
    (o : (SourceHistory.finite placements run).NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source=.outgoing x) (hne : x.owner≠c.receiver)
    (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length)
    (hp : ((SourceHistory.finite placements run).placement o).position=
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).1) :
    Tile.Construction.Invariant.ReceiverInput.SeedAnchored (hcode := hcode) (hseed := hseed) c := by
  rcases foreign_q6_word ancestry materials child c role hreg o x hx hne column index hp with
      hs | hw
  · exact hs
  · obtain ⟨src,dispatch,bay,hdispatch,hanc,hlt,hO⟩ :=
      Tile.Construction.Labels.ForeignIntakeCoupling.registered_outgoing_dispatch ancestry o x hx
    have hkind := Tile.Construction.Labels.ForeignIntakeDisjoint.foreign_q6_final ancestry materials
        o x hx c
      column index hne hp hO
    have hedge := Tile.Construction.Labels.ForeignIntakeGeometry.foreign_edge ancestry materials o x
        hx c
      (.q6 column index) hne (Tile.Construction.Progress.CaseHeadNoClaim.mem_intakeRoles c _
          trivial) hp hO
    have hf := tdn_final_frame c hO hkind hedge
    have hn := (ancestry.registration o).node_eq
    rw [hx] at hn
    have hpoint : x.position=(ReceiverRole.move (hcode := hcode) (hseed := hseed)
        (context := c) (.q6 column index)).1 := (congrArg Prod.fst hn).trans hp
    exact False.elim (same_word_q6_miss c x column index hkind hw hf hpoint)

end
end Tile.Construction.Labels.ForeignIntakePrefix

open Tile.Construction.Labels.ForeignIntakePrefix in
#print axioms receiver_delivery

open Tile.Construction.Labels.ForeignIntakePrefix in
#print axioms foreign_q6_word

open Tile.Construction.Labels.ForeignIntakePrefix in
#print axioms tdn_final_frame

open Tile.Construction.Labels.ForeignIntakePrefix in
#print axioms same_word_q6_miss

open Tile.Construction.Labels.ForeignIntakePrefix in
#print axioms foreign_q6_seed_only
