/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.RankMaps
import Tile.Construction.Tower.PullbackMaterials
import Tile.Construction.Invariant.ReceiverInput

/-! Rigid and coupled records along a transport step
(`docs/r5-m3-tower-limit-proof.md` Lemmas 1.1–1.2).

A record is *unbound* if it is an OUT station or CBP station with no choice, or a
SELECT station with no choice. Every other record is *bound*.
* `strict`: along `Source f a b` a bound `a` has `b = reindex f a`; hence
  `reindex g (reindex f a) = reindex (g ∘ f) a` (`reindex_comp`).
* `unbound_forward`: unboundness is kept by a transport step.
* `factor`: `Source f a b → Source g b (reindex (g ∘ f) a)` for every record
  (the pending OUT/CBP/SELECT presentations by their invariant views).
* Coupling: an unbound record is a parent only of a nonreceiver of its own owner
  (`edge_unbound`); an unbound recipe writer has the consumer's level and every
  auxiliary is bound (`writer_unbound_lvl`, `aux_bound`). So mutable records are
  only read at their own level. -/
set_option autoImplicit false
namespace Tile.Construction.Tower.Sites
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Tower.RecordReindex
open Tile.Construction.Tower.PullbackAncestry Tile.Construction.Tower.LineageTransport
open Classical
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## Unbound records -/

def IsOutStation : SourcePiece → Prop
  | .outStation .. => True
  | _ => False

def IsCbpStation : Dispatch.SourcePiece → Prop
  | .cbpStation .. => True
  | _ => False

/-- OUT/CBP stations and SELECT stations before their choice. -/
def Unbound : AuthSource code hcode hseed → Prop
  | .outgoing r => r.choice = none ∧ IsOutStation r.source
  | .dispatch r => r.choice = none ∧ IsCbpStation r.source
  | .selectStation _ c => c = none
  | _ => False

theorem isOutStation_of_view {p : SourcePiece} (h : (outView p).isSome = true) :
    IsOutStation p := by
  cases p <;> first | trivial | (simp [outView] at h)

theorem isCbpStation_of_view {p : Dispatch.SourcePiece} (h : (dispView p).isSome = true) :
    IsCbpStation p := by
  cases p <;> first | trivial | (simp [dispView] at h)

theorem view_of_isOutStation {p : SourcePiece} (h : IsOutStation p) : (outView p).isSome =
    true := by
  cases p <;> first | rfl | exact h.elim

theorem view_of_isCbpStation {p : Dispatch.SourcePiece} (h : IsCbpStation p) :
    (dispView p).isSome = true := by
  cases p <;> first | rfl | exact h.elim

theorem pendingOutgoing_unbound {f : ℕ → ℕ} {r r' : Occurrence}
    (h : SourceTransport.PendingOutgoing f r r') :
    (r.choice = none ∧ IsOutStation r.source) ∧ (r'.choice = none ∧ IsOutStation r'.source) := by
  obtain ⟨⟨v,ha,hb⟩,hc,hc',-⟩ := (pendingOut_iff f r r').mp h
  exact ⟨⟨hc,isOutStation_of_view (by rw [ha]; rfl)⟩,⟨hc',isOutStation_of_view (by rw [hb]; rfl)⟩⟩

theorem pendingDispatch_unbound {f : ℕ → ℕ} {r r' : Dispatch.Occurrence}
    (h : SourceTransport.PendingDispatch f r r') :
    (r.choice = none ∧ IsCbpStation r.source) ∧ (r'.choice = none ∧ IsCbpStation r'.source) := by
  obtain ⟨⟨v,ha,hb⟩,hc,hc',-⟩ := (pendingDisp_iff f r r').mp h
  exact ⟨⟨hc,isCbpStation_of_view (by rw [ha]; rfl)⟩,⟨hc',isCbpStation_of_view (by rw [hb]; rfl)⟩⟩

/-! ## Extensionality of roles -/

theorem selectStationRole_ext {r s : SelectStationRole} (hw : r.word = s.word)
    (hs : r.side = s.side)
    (ho : r.odd = s.odd) (hf : r.frame = s.frame) (hc : r.column.val = s.column.val)
    (hsl : r.slot.val = s.slot.val) (hst : r.trace.state = s.trace.state)
    (hwp : r.trace.writtenPrefix = s.trace.writtenPrefix) (hrow : r.trace.row = s.trace.row) :
    r = s := by
  rcases r with ⟨w,sd,od,c,⟨wp,st,path,row,rm,se,re⟩,sl,fr,fe⟩
  rcases s with ⟨w',sd',od',c',⟨wp',st',path',row',rm',se',re'⟩,sl',fr',fe'⟩
  simp only at hw hs ho hf hc hsl hst hwp hrow
  subst hw hs ho hf hst hwp hrow
  have e : c = c' := Fin.ext hc
  subst e
  have e2 : sl = sl' := Fin.ext hsl
  subst e2
  rfl

theorem selectReturnRole_ext {r s : SelectReturnRole} (hw : r.word = s.word) (hs : r.side = s.side)
    (ho : r.odd = s.odd) (hf : r.frame = s.frame) (he : r.extra = s.extra)
    (hi : r.index.val = s.index.val) (hc : r.exit.column.val = s.exit.column.val)
    (hk : r.exit.key = s.exit.key) (hst : r.exit.trace.state = s.exit.trace.state)
    (hwp : r.exit.trace.writtenPrefix = s.exit.trace.writtenPrefix)
    (hrow : r.exit.trace.row = s.exit.trace.row) : r = s := by
  rcases r with ⟨w,sd,od,fr,fe,⟨c,fin,⟨wp,st,path,row,rm,se,re⟩,key,live⟩,ex,idx⟩
  rcases s with ⟨w',sd',od',fr',fe',⟨c',fin',⟨wp',st',path',row',rm',se',re'⟩,key',live'⟩,ex',idx'⟩
  simp only at hw hs ho hf he hi hc hk hst hwp hrow
  subst hw hs ho hf he hk hst hwp hrow
  have e : c = c' := Fin.ext hc
  subst e
  have e2 : idx = idx' := Fin.ext hi
  subst e2
  rfl

theorem receiverIndex_inj {context : ReceiverContext code} {r s : ReceiverRole hcode hseed context}
    (h : SourceTransport.receiverIndex r = SourceTransport.receiverIndex s) : r = s := by
  cases r <;> cases s <;> simp only [SourceTransport.receiverIndex,Prod.mk.injEq] at h
  all_goals first
    | rfl
    | (obtain ⟨-,h1,h2⟩ := h
       have e := Fin.ext h1
       subst e
       rw [Fin.ext h2])
    | (obtain ⟨-,-,h2⟩ := h
       rw [Fin.ext h2])
    | (simp at h)

/-! ## Strictness of bound records -/

theorem strict {f : ℕ → ℕ} {a b : AuthSource code hcode hseed} (hu : ¬ Unbound a)
    (h : SourceTransport.Source f a b) : b = AuthSource.reindex f a := by
  cases a with
  | receiver c r =>
    cases b with
    | receiver c' r' =>
      obtain ⟨hc,hi⟩ := h
      subst hc
      exact congrArg _ (receiverIndex_inj (hi.trans (ReceiverRole.reindex_index f c r).symm))
    | _ => exact h.elim
  | selectStation role choice =>
    cases b with
    | selectStation role' choice' =>
      obtain ⟨hw,hs,ho,hf,hc,hsl,hst,hwp,hrest⟩ := h
      cases choice with
      | none => exact (hu rfl).elim
      | some ref =>
        obtain ⟨hnc,hrow⟩ := hrest
        subst hnc
        change _ = AuthSource.selectStation (SelectStationRole.reindex f role)
            (some (ref.reindex f))
        rw [selectStationRole_ext (r := role') (s := SelectStationRole.reindex f role)
          hw hs ho hf hc hsl hst hwp hrow]
    | _ => exact h.elim
  | selectReturn role choice =>
    cases b with
    | selectReturn role' choice' =>
      obtain ⟨⟨hw,hs,ho,hf,he,hi,hc,hk,hst,hwp,hrow⟩,hch⟩ := h
      subst hch
      change _ = AuthSource.selectReturn (SelectReturnRole.reindex f role) (choice.reindex f)
      rw [selectReturnRole_ext (r := role') (s := SelectReturnRole.reindex f role)
        hw hs ho hf he hi hc hk hst hwp hrow]
    | _ => exact h.elim
  | dispatch r =>
    cases b with
    | dispatch r' =>
      obtain ⟨href,hpar,hidx,hst | hp⟩ := h
      · exact congrArg AuthSource.dispatch (dispatchOccurrence_ext href hpar hst.1 hidx hst.2)
      · exact (hu (pendingDispatch_unbound hp).1).elim
    | _ => exact h.elim
  | outgoing r =>
    cases b with
    | outgoing r' =>
      obtain ⟨href,hpar,hfr,hidx,hst | hp⟩ := h
      · exact congrArg AuthSource.outgoing (outgoingOccurrence_ext href hpar hst.1 hfr hidx hst.2)
      · exact (hu (pendingOutgoing_unbound hp).1).elim
    | _ => exact h.elim

theorem unbound_forward {f : ℕ → ℕ} {a b : AuthSource code hcode hseed}
    (h : SourceTransport.Source f a b) (hu : Unbound a) : Unbound b := by
  cases a with
  | outgoing r =>
    cases b with
    | outgoing r' =>
      have hv := out_step_view f h
      have hc := out_step_choice f h
      refine ⟨by rw [hc,hu.1]; rfl,isOutStation_of_view ?_⟩
      rw [hv]
      have := view_of_isOutStation hu.2
      cases hw : outView r.source with
      | none => rw [hw] at this; cases this
      | some v => rfl
    | _ => exact h.elim
  | dispatch r =>
    cases b with
    | dispatch r' =>
      have hv := disp_step_view f h
      have hc := disp_step_choice f h
      refine ⟨by rw [hc,hu.1]; rfl,isCbpStation_of_view ?_⟩
      rw [hv]
      have := view_of_isCbpStation hu.2
      cases hw : dispView r.source with
      | none => rw [hw] at this; cases this
      | some v => rfl
    | _ => exact h.elim
  | selectStation role choice =>
    cases b with
    | selectStation role' choice' =>
      change choice = none at hu
      subst hu
      exact h.2.2.2.2.2.2.2.2.1
    | _ => exact h.elim
  | _ => exact hu.elim

theorem bound_backward {f : ℕ → ℕ} {a b : AuthSource code hcode hseed}
    (h : SourceTransport.Source f a b) (hb : ¬ Unbound b) : ¬ Unbound a :=
  fun hu => hb (unbound_forward h hu)

theorem reindex_comp_bound (f g : ℕ → ℕ) {a : AuthSource code hcode hseed} (hu : ¬ Unbound a) :
    AuthSource.reindex g (AuthSource.reindex f a) = AuthSource.reindex (g ∘ f) a :=
  strict hu (source_comp f g a _ _ (source_reindex f a) (source_reindex g _))

/-! ## Factoring a transport step -/

theorem outgoing_factor {f g : ℕ → ℕ} {a b : Occurrence} (h : SourceTransport.Outgoing f a b) :
    SourceTransport.Outgoing g b (outgoingReindex (g ∘ f) a) := by
  obtain ⟨href,hpar,hfr,hidx,hst | hp⟩ := h
  · refine ⟨?_,?_,hfr.symm,hidx.symm,Or.inl ⟨?_,?_⟩⟩
    · change a.ref.reindex (g ∘ f) = _
      rw [href,EntryRef.reindex_comp]
    · change a.parent.reindex (g ∘ f) = _
      rw [hpar,EntryRef.reindex_comp]
    · change SourceTransport.outgoingPiece (g ∘ f) a.source = _
      rw [hst.1,outgoingPiece_comp]
    · change a.choice.map (EntryRef.reindex (g ∘ f)) = _
      rw [hst.2,ref_option_comp]
  · obtain ⟨⟨v,ha,hb⟩,hc,hc',hseen⟩ := (pendingOut_iff f a b).mp hp
    refine ⟨?_,?_,hfr.symm,hidx.symm,Or.inr ((pendingOut_iff g b _).mpr
        ⟨⟨outViewReindex f v,hb,?_⟩,hc',?_,?_⟩)⟩
    · change a.ref.reindex (g ∘ f) = _
      rw [href,EntryRef.reindex_comp]
    · change a.parent.reindex (g ∘ f) = _
      rw [hpar,EntryRef.reindex_comp]
    · change outView (SourceTransport.outgoingPiece (g ∘ f) a.source) = _
      rw [outView_piece,ha,Option.map_some,outViewReindex_comp]
    · change a.choice.map (EntryRef.reindex (g ∘ f)) = none
      rw [hc]
      rfl
    · rw [← hseen]
      change _ = ((SourceTransport.outgoingPiece (g ∘ f) a.source).moves a.frame.turn).take
        (a.index.val+1)
      rw [outgoing_moves_reindex]

theorem dispatching_factor {f g : ℕ → ℕ} {a b : Dispatch.Occurrence}
    (h : SourceTransport.Dispatching f a b) :
    SourceTransport.Dispatching g b (dispatchReindex (g ∘ f) a) := by
  obtain ⟨href,hpar,hidx,hst | hp⟩ := h
  · refine ⟨?_,?_,hidx.symm,Or.inl ⟨?_,?_⟩⟩
    · change a.ref.reindex (g ∘ f) = _
      rw [href,EntryRef.reindex_comp]
    · change a.parent.reindex (g ∘ f) = _
      rw [hpar,EntryRef.reindex_comp]
    · change SourceTransport.dispatchPiece (g ∘ f) a.source = _
      rw [hst.1,dispatchPiece_comp]
    · change a.choice.map (EntryRef.reindex (g ∘ f)) = _
      rw [hst.2,ref_option_comp]
  · obtain ⟨⟨v,ha,hb⟩,hc,hc',hseen⟩ := (pendingDisp_iff f a b).mp hp
    refine ⟨?_,?_,hidx.symm,Or.inr ((pendingDisp_iff g b _).mpr
        ⟨⟨dispViewReindex f v,hb,?_⟩,hc',?_,?_⟩)⟩
    · change a.ref.reindex (g ∘ f) = _
      rw [href,EntryRef.reindex_comp]
    · change a.parent.reindex (g ∘ f) = _
      rw [hpar,EntryRef.reindex_comp]
    · change dispView (SourceTransport.dispatchPiece (g ∘ f) a.source) = _
      rw [dispView_piece,ha,Option.map_some,dispViewReindex_comp]
    · change a.choice.map (EntryRef.reindex (g ∘ f)) = none
      rw [hc]
      rfl
    · rw [← hseen]
      change _ = (SourceTransport.dispatchPiece (g ∘ f) a.source).moves.take (a.index.val+1)
      rw [dispatch_moves_reindex]

theorem selecting_factor {f g : ℕ → ℕ} {a b : SelectStationRole} {c0 c1 : Option EntryRef}
    (h : SourceTransport.Selecting f a b c0 c1) :
    SourceTransport.Selecting g b (SelectStationRole.reindex (g ∘ f) a) c1
      (c0.map (EntryRef.reindex (g ∘ f))) := by
  obtain ⟨hw,hs,ho,hf,hc,hsl,hst,hwp,hrest⟩ := h
  refine ⟨?_,hs.symm,ho.symm,hf.symm,hc.symm,hsl.symm,hst.symm,hwp.symm,?_⟩
  · change a.word.reindex (g ∘ f) = _
    rw [hw,WordVersion.reindex_comp]
  · cases c0 with
    | none =>
      obtain ⟨rfl,hp⟩ := hrest
      exact ⟨rfl,hp.symm⟩
    | some ref =>
      obtain ⟨rfl,hrow⟩ := hrest
      exact ⟨by rw [Option.map_some,EntryRef.reindex_comp],hrow.symm⟩

/-- Every transport step factors through the reindex of its source. -/
theorem factor {f g : ℕ → ℕ} {a b : AuthSource code hcode hseed}
    (h : SourceTransport.Source f a b) :
    SourceTransport.Source g b (AuthSource.reindex (g ∘ f) a) := by
  cases a with
  | outgoing r =>
    cases b with
    | outgoing r' => exact outgoing_factor h
    | _ => exact h.elim
  | dispatch r =>
    cases b with
    | dispatch r' => exact dispatching_factor h
    | _ => exact h.elim
  | selectStation role choice =>
    cases b with
    | selectStation role' choice' => exact selecting_factor h
    | _ => exact h.elim
  | receiver c r =>
    have hu : ¬ Unbound (AuthSource.receiver c r : AuthSource code hcode hseed) := id
    rw [strict hu h,← reindex_comp_bound f g hu]
    exact source_reindex g _
  | selectReturn role choice =>
    have hu : ¬ Unbound (AuthSource.selectReturn role choice : AuthSource code hcode hseed) := id
    rw [strict hu h,← reindex_comp_bound f g hu]
    exact source_reindex g _

/-! ## Coupling of unbound records -/

/-- Not a receiver record. -/
def NonReceiver (s : AuthSource code hcode hseed) : Prop :=
  ∀ (c : ReceiverContext code) (r : ReceiverRole hcode hseed c), s ≠ .receiver c r

theorem nonReceiver_of_unbound {s : AuthSource code hcode hseed} (h : Unbound s) :
    NonReceiver s := by
  rintro c r rfl
  exact h

/-- An unbound parent has a nonreceiver child of its own owner. -/
theorem edge_unbound {ref : EntryRef} {a b : AuthSource code hcode hseed}
    (he : AuthSourceEdge ref a b) (hu : Unbound a) : a.owner = b.owner ∧ NonReceiver b := by
  have hown := Tile.Construction.Tower.OwnerStable.ownerStable ref a b he
  cases he with
  | receiver => exact hu.elim
  | receiverSelect => exact hu.elim
  | selectStation before after oldChoice newChoice edge choice =>
    refine ⟨?_,by rintro c r h; cases h⟩
    rcases hown with h | ⟨_,_,_,_,-,h⟩
    · exact h
    · cases h
  | selectReset => cases hu
  | selectReturn => exact hu.elim
  | selectDispatch => exact hu.elim
  | dispatch before after edge =>
    refine ⟨?_,by rintro c r h; cases h⟩
    rcases hown with h | ⟨_,_,_,_,-,h⟩
    · exact h
    · cases h
  | dispatchOutgoing before after edge =>
    refine ⟨?_,by rintro c r h; cases h⟩
    rcases hown with h | ⟨_,_,_,_,-,h⟩
    · exact h
    · cases h
  | outgoing before after edge =>
    refine ⟨?_,by rintro c r h; cases h⟩
    rcases hown with h | ⟨_,_,_,_,-,h⟩
    · exact h
    · cases h
  | outgoingReceiver before context column index target last gate firstColumn first =>
    exfalso
    obtain ⟨w,pass,p,hp,-⟩ := Tile.Construction.Invariant.ReceiverInput.handoff_q6 target
    have := hu.2
    rw [hp] at this
    exact this

namespace TowerData
variable (T : TowerData code hcode hseed)

theorem lvl_edge_unbound {ref : EntryRef} {a b : AuthSource code hcode hseed}
    (he : AuthSourceEdge ref a b) (hu : Unbound a) : T.lvl a = T.lvl b := by
  obtain ⟨hown,hnr⟩ := edge_unbound he hu
  rw [T.lvl_nonreceiver (nonReceiver_of_unbound hu),T.lvl_nonreceiver hnr,hown]

end TowerData

end

end Tile.Construction.Tower.Sites

open Tile.Construction.Tower.Sites in
#print axioms strict
open Tile.Construction.Tower.Sites in
#print axioms factor
open Tile.Construction.Tower.Sites in
#print axioms reindex_comp_bound
open Tile.Construction.Tower.Sites in
#print axioms TowerData.lvl_edge_unbound
