/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarForeignIntakeDisjoint
import Tile.Section4.Round3.R5StarForeignIntakeCoupling
import Tile.Section4.Round3.R5StarReceiverInput

/-! Actual Q6 entry provenance and foreign final-TDN word coupling.
The seed and actual outgoing-handoff branches retain their own source data.
An arbitrary chain invariant is never substituted for an actual dispatch. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarForeignIntakeQ6
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarOutgoingSource
open R5StarOutgoingEnvelope R5StarOutgoingLegs
noncomputable section
attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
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
    R5StarReceiverInput.SeedAnchored (hcode := hcode) (hseed := hseed) c ∨
    ∃ (parent : history.NonseedOccurrence) (x : Occurrence),
      (ancestry.registration parent).source=.outgoing x ∧
      x.source.handoff x.frame=some (.q6 c.original true c.firstFrame) := by
  obtain ⟨head,hle,⟨column,index,hhead,hcol,hidx⟩,href,hpos,htile⟩ :=
    R5StarReceiverIdentity.receiver_head_root ancestry hreg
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
      (ρ.word.sender,R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ.side) bay)=
        R5ServiceInstallLayout.incoming c.receiver c.side := by
  obtain ⟨w,pass,p,hsrc,hbits⟩ := R5StarReceiverInput.handoff_q6 target
  have hctx : x.source.context=⟨w,.tdn pass p⟩ := by rw [hsrc]; rfl
  have hframe := R5StarDeliveryGeometry.q6_frame hO target
  obtain ⟨-, -,s,hs,idx,i,hidx,hsend,hlen,hbit,hcl⟩ := hO
  rw [hctx] at hcl hsend
  obtain ⟨hseg,hfr⟩ := R5StarReceiverGeometry.tdn_at hcl
  rw [hseg] at hcl
  obtain ⟨-,hpass,q,hkind,hword⟩ := hcl
  refine ⟨hbits.trans hword,?_⟩
  have hface := congrArg NativeFrame.turn hframe
  change c.side+2=R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ.side) bay at hface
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
  obtain ⟨hseg,-⟩ := R5StarReceiverGeometry.tdn_at hcl
  rw [hseg] at hcl
  obtain ⟨-,hpass,q,hkind,hword⟩ := hcl
  exact hword

/-- The entire final TDN pass has the receiver's exact next-pass frame,
including station atoms that do not themselves carry a handoff. -/
theorem tdn_final_frame {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (c : ReceiverContext code) (hO : O_at code hcode hseed ρ bay x)
    (hkind : x.source.context.kind=.tdn 11 false)
    (hedge : (ρ.word.sender,R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ.side) bay)=
      R5ServiceInstallLayout.incoming c.receiver c.side) :
    x.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7))=c.firstFrame := by
  have hctx : x.source.context=⟨x.source.context.word,.tdn 11 false⟩ := by
    cases h : x.source.context with
    | mk word kind => simp only [h] at hkind ⊢; cases hkind; rfl
  obtain ⟨-, -,s,hs,idx,i,hidx,hsend,hlen,hbit,hcl⟩ := hO
  rw [hctx] at hcl
  obtain ⟨hseg,hfr⟩ := R5StarReceiverGeometry.tdn_at hcl
  rw [hseg] at hcl
  obtain ⟨-,hpass,q,hkind,hword⟩ := hcl
  have hi : (i : Int)=(legAt code.tiles.length bay idx).hi := by
    rw [(tdn_leg code.tiles.length bay hidx hseg).2.1]
    have hv := congrArg Fin.val (RunKind.tdn.inj hkind).1
    simp only [Fin.val_natCast] at hv
    omega
  have he : (R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ.side) bay).val =
      (FanStructuralWord.chainId bay+s)%4 := by
    rw [R5StarDeliveryGeometry.exitSide_eq,← ρ.frame_eq,hs,Nat.add_comm,Nat.add_mod_mod]
  rw [hfr]
  unfold fr
  rw [hi,R5StarDeliveryGeometry.tdnFrameLanding code.tiles.length ρ.word.sender s bay hidx hseg _ he]
  change ⟨R5LaneR5.laneCell code.tiles.length
    (ρ.word.sender,R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ.side) bay) 0,
    (ρ.word.sender,R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ.side) bay).2⟩=c.firstFrame
  rw [hedge]
  rfl

/-- Retain the exact source word while putting a structural final-TDN
atom in the legacy consumer frame. This is a position-only adapter. -/
theorem tdn_native_consumer (x : Occurrence) (hkind : x.source.context.kind=.tdn 11 false) :
    ∃ (b : Bool) (w : List Bool) (pl : R5NativeWritersFull.witnessSys.Placement),
      x.source.context.word.bits=b::w ∧
      pl ∈ PassDriverTdnKPass.fullSched 11 R5NativeWritersFull.witnessSys false b w
        (PassDriverTdnKPass.consumerBase w.length) ∧
      x.localMove.1=Tile.Checker.TreeStock.pos 0 17 (-7)+pl.position := by
  obtain ⟨b,w,hw,hcells⟩ := R5StarForeignIntakeDisjoint.tdn_piece_cells x.source x.frame.turn
    x.localMove (List.getElem_mem _) 11 false hkind x.nonemptyWord
  rw [← G10RealSlot8TraceGeometry.original_cells 11 R5NativeWritersFull.witnessSys
    false b w (PassDriverTdnKPass.consumerBase w.length)] at hcells
  obtain ⟨pl,hpl,heq⟩ := List.mem_map.mp hcells
  refine ⟨b,w,pl,hw,hpl,?_⟩
  have h0 := congrArg Prod.fst heq
  have h1 := congrArg (fun p : ScaleR5.Pt => p.2.1) heq
  have h2 := congrArg (fun p : ScaleR5.Pt => p.2.2) heq
  simp only [R5ChainTdnBox.legLocal,PassDriverTdnKPass.consumerBase,R5StarOutgoingFrames.ptOf,
    PassDriverTDNPieceGenerated.pos,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons] at h0 h1 h2
  apply PassDriverTdnKPass.pos_ext <;>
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
  obtain ⟨b,w,pl,hw,hpl,hlocal⟩ := tdn_native_consumer x hkind
  obtain ⟨g,hg,q,hq,hread,hrole⟩ := R5StarForeignIntakeDisjoint.q6_native_geometry c column index
  have hplace : x.position=c.place pl.position := by
    change x.frame.place x.localMove.1=_
    rw [hlocal,← R5StarDispatchCube.shift_place,hframe,R5StarDeliveryGeometry.firstFrame_place]
  have hcoordinates : pl.position=PassDriverChain.cp (column.val : Int) q :=
    R5StarOwnIntakeRet.place_inj c (hplace.symm.trans (hpoint.trans hrole))
  obtain ⟨κ,k,cell,hcell,⟨hk,hcopy⟩,hpos⟩ := PassDriverTdnChain.placed_kind hpl
  have hbits : b::w=c.original.bits := hw.symm.trans hword
  have hj : column.val≤w.length := by
    have hc : column.val<c.original.bits.length := column.isLt
    have hlen := congrArg List.length hbits
    simp only [List.length_cons] at hlen
    omega
  apply R5ServiceSeam.seam_frame false κ hcell w.length k hk hg (q := q) hq
    column.val hj
  · intro bit hκ hkj
    have hbit := R5ServiceSeam.bitAt_getD (hcopy bit hκ)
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
    R5StarReceiverInput.SeedAnchored (hcode := hcode) (hseed := hseed) c ∨
    ∃ (parent : history.NonseedOccurrence) (x : Occurrence)
      (src : history.NonseedOccurrence) (dispatch : Dispatch.Occurrence) (bay : Fin 3),
      (ancestry.registration parent).source=.outgoing x ∧
      x.source.handoff x.frame=some (.q6 c.original true c.firstFrame) ∧
      (ancestry.registration src).source=.dispatch dispatch ∧
      O_at code hcode hseed dispatch.source.root bay x ∧
      c.original.bits=wFin dispatch.source.root bay ∧
      (dispatch.source.root.word.sender,R5ServiceInstallLayout.exitSide
        (CBPElbow.cbpFrameIndex dispatch.source.root.side) bay)=
          R5ServiceInstallLayout.incoming c.receiver c.side := by
  rcases receiver_seed_or_handoff ancestry child c role hreg with hseed | ⟨parent,x,hx,target⟩
  · exact Or.inl hseed
  · obtain ⟨src,dispatch,bay,hdispatch,hanc,hlt,hO⟩ :=
      R5StarForeignIntakeCoupling.registered_outgoing_dispatch ancestry parent x hx
    obtain ⟨hword,hedge⟩ := handoff_word_edge c hO target
    exact Or.inr ⟨parent,x,src,dispatch,bay,hx,target,hdispatch,hO,hword,hedge⟩

end History
/-- In the actual nonseed-handoff branch, a foreign TDN meeting Q6 carries
the receiver's exact original word. The seed branch remains explicit. -/
theorem foreign_q6_word
    {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw) (materials : SourceMaterial.AuthenticatedMaterials ancestry)
    (child : (SourceHistory.finite placements run).NonseedOccurrence)
    (c : ReceiverContext code) (role : ReceiverRole hcode hseed c)
    (hreg : (ancestry.registration child).source=.receiver c role)
    (o : (SourceHistory.finite placements run).NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source=.outgoing x) (hne : x.owner≠c.receiver)
    (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length)
    (hp : ((SourceHistory.finite placements run).placement o).position=
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).1) :
    R5StarReceiverInput.SeedAnchored (hcode := hcode) (hseed := hseed) c ∨
      x.source.context.word.bits=c.original.bits := by
  rcases receiver_delivery ancestry child c role hreg with hseed | ⟨parent,y,src₂,d₂,bay₂,
      hy,target,h₂,hO₂,hword₂,hedge₂⟩
  · exact Or.inl hseed
  · obtain ⟨src₁,d₁,bay₁,h₁,hanc₁,hlt₁,hO₁⟩ :=
      R5StarForeignIntakeCoupling.registered_outgoing_dispatch ancestry o x hx
    have hedge₁ := R5StarForeignIntakeGeometry.foreign_edge ancestry materials o x hx c
      (.q6 column index) hne (R5StarCaseHeadNoClaim.mem_intakeRoles c _ trivial) hp hO₁
    have hw := R5StarForeignIntakeCoupling.registered_dispatch_edge_wFin_unique ancestry
      src₁ src₂ d₁ d₂ bay₁ bay₂ h₁ h₂ (hedge₁.trans hedge₂.symm)
    have hkind := R5StarForeignIntakeDisjoint.foreign_q6_final ancestry materials o x hx c
      column index hne hp hO₁
    exact Or.inr ((tdn_word hO₁ 11 false hkind).trans (hw.trans hword₂.symm))

/-- Any surviving actual foreign Q6 coincidence would have to be seed-fed.
The entire nonseed-handoff branch, including guards and ports, is excluded. -/
theorem foreign_q6_seed_only
    {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw) (materials : SourceMaterial.AuthenticatedMaterials ancestry)
    (child : (SourceHistory.finite placements run).NonseedOccurrence)
    (c : ReceiverContext code) (role : ReceiverRole hcode hseed c)
    (hreg : (ancestry.registration child).source=.receiver c role)
    (o : (SourceHistory.finite placements run).NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source=.outgoing x) (hne : x.owner≠c.receiver)
    (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length)
    (hp : ((SourceHistory.finite placements run).placement o).position=
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).1) :
    R5StarReceiverInput.SeedAnchored (hcode := hcode) (hseed := hseed) c := by
  rcases foreign_q6_word ancestry materials child c role hreg o x hx hne column index hp with hs | hw
  · exact hs
  · obtain ⟨src,dispatch,bay,hdispatch,hanc,hlt,hO⟩ :=
      R5StarForeignIntakeCoupling.registered_outgoing_dispatch ancestry o x hx
    have hkind := R5StarForeignIntakeDisjoint.foreign_q6_final ancestry materials o x hx c
      column index hne hp hO
    have hedge := R5StarForeignIntakeGeometry.foreign_edge ancestry materials o x hx c
      (.q6 column index) hne (R5StarCaseHeadNoClaim.mem_intakeRoles c _ trivial) hp hO
    have hf := tdn_final_frame c hO hkind hedge
    have hn := (ancestry.registration o).node_eq
    rw [hx] at hn
    have hpoint : x.position=(ReceiverRole.move (hcode := hcode) (hseed := hseed)
        (context := c) (.q6 column index)).1 := (congrArg Prod.fst hn).trans hp
    exact False.elim (same_word_q6_miss c x column index hkind hw hf hpoint)

end
end Tile.Section4.Round3.R5StarForeignIntakeQ6

open Tile.Section4.Round3.R5StarForeignIntakeQ6 in
#print axioms receiver_delivery

open Tile.Section4.Round3.R5StarForeignIntakeQ6 in
#print axioms foreign_q6_word

open Tile.Section4.Round3.R5StarForeignIntakeQ6 in
#print axioms tdn_final_frame

open Tile.Section4.Round3.R5StarForeignIntakeQ6 in
#print axioms same_word_q6_miss

open Tile.Section4.Round3.R5StarForeignIntakeQ6 in
#print axioms foreign_q6_seed_only
