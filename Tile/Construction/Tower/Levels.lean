/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.Height
import Tile.Construction.Tower.OwnerStable
import Tile.Construction.Progress.OwnerDescent

/-! Level monotonicity of the stagewise requirements of a lineage tower
(the source analysis §§6–7, `docs/r5-m3-tower-limit-proof.md` Lemma 2.3).

At one stage certificate, every occurrence that a record or a material of the
tower must keep strictly earlier in the limit has level at most the level of
the record (or entry) it serves:

* `DNeed N z o`: raw parent, atoms of the parent Commit decoration, bound
  choice, receiver HEAD, selected root, SELECT terminal, material entry;
* `CNeed N w z e`: writer, auxiliary and their Commit atoms for the entry `e`
  of the material of consumer `w`.

Each is strictly earlier in the stage history (`dneed_lt`, `cneed_lt`) and
not higher in level (`dneed_lvl`, `cneed_lvl`). The entry's level equals its
consumer's level. -/
set_option autoImplicit false
namespace Tile.Construction.Tower.Sites
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Prefix.DecoderWitness
open Tile.Construction.Tower.ReferenceOwner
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

namespace TowerData
variable (T : TowerData code hcode hseed)

/-! ## Stage levels -/

/-- The level named by a stage tag. -/
def stageLvl : SourceMaterial.Stage code → ℕ
  | .receiver c _ => T.recvLvl c
  | .select data => T.hgt data.word.sender
  | .dispatch root _ => T.hgt root.word.sender
  | .outgoing context _ => T.hgt context.word.sender

theorem lvl_of_stage {s : AuthSource code hcode hseed} {t : SourceMaterial.Stage code}
    (h : SourceMaterial.stage s = some t) : T.lvl s = T.stageLvl t := by
  cases s with
  | receiver context role =>
    cases role <;> simp only [SourceMaterial.stage, Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;> rfl
  | selectStation role choice =>
    simp only [SourceMaterial.stage, Option.some.injEq] at h
    subst h
    rfl
  | selectReturn role choice =>
    simp only [SourceMaterial.stage, Option.some.injEq] at h
    subst h
    rfl
  | dispatch role =>
    rcases role with ⟨ref,parent,source,index,choice,choiceEq⟩
    cases source <;> simp only [SourceMaterial.stage, Option.some.injEq] at h <;> subst h <;> rfl
  | outgoing role =>
    simp only [SourceMaterial.stage, Option.some.injEq] at h
    subst h
    rfl

theorem nonreceiver_of_choice {s : AuthSource code hcode hseed} {r : EntryRef}
    (h : choiceRef s = some r) :
    ∀ (c : ReceiverContext code) (role : ReceiverRole hcode hseed c), s ≠ .receiver c role := by
  rintro c role rfl
  simp [choiceRef] at h

/-! ## Source edges -/

theorem edge_lvl {N : ℕ} {ref : EntryRef} {z o : T.Occ N}
    (he : AuthSourceEdge ref (T.reg N z) (T.reg N o)) :
    T.lvl (T.reg N z) ≤ T.lvl (T.reg N o) := by
  have hown := Tile.Construction.Tower.OwnerStable.ownerStable ref _ _ he
  have hcb := ((T.cs N).ancestry.registration z).choice_bound
  change (T.reg N z).ChoiceBound _ _ at hcb
  generalize hs : T.reg N z = s at he hown hcb
  generalize ho : T.reg N o = s' at he hown
  cases he
  case receiver context before after edge => exact le_refl _
  case receiverSelect context index after last word side parity frame column first =>
    rw [T.sender_le_of_afterClaim z hs trivial]
    change T.hgt context.receiver ≤ T.hgt after.word.sender
    rw [word]
    exact le_refl _
  case outgoingReceiver before context column index target last gate firstColumn first =>
    obtain ⟨href,-,-⟩ := hcb
    have hg : context.gate = .birth ((T.cs N).history.rank z) := gate.trans href
    rw [T.lvl_receiver_birth hg]
    change T.hgt before.source.context.word.sender ≤ _
    rw [← handoff_q6_sender target]
    exact le_max_right _ _
  all_goals
    rcases hown with h | ⟨_,_,_,_,h1,h2⟩
    · rw [T.lvl_nonreceiver (by intro c r hc; cases hc),
        T.lvl_nonreceiver (by intro c r hc; cases hc),h]
    · cases h2

theorem parent_lvl {N : ℕ} {z o : T.Occ N}
    (hp : ((T.cs N).raw.parent o).atom.ref = .birth (T.rk N z)) :
    T.lvl (T.reg N z) ≤ T.lvl (T.reg N o) := by
  rcases (T.cs N).ancestry.source_edge o with hinit | ⟨q,hq,hedge⟩
  · exfalso
    change (T.reg N o).Initial _ _ at hinit
    rw [hp] at hinit
    rcases hr : T.reg N o with ⟨c,role⟩ | _ | _ | _ | _
    all_goals rw [hr] at hinit
    · cases role
      all_goals try exact hinit.elim
      obtain ⟨anchor,hrest⟩ := hinit
      have h1 := hrest.2.2.2.2.2.1
      have h2 := hrest.2.2.2.2.1
      rw [h2] at h1
      cases h1
    all_goals exact hinit.elim
  · have hzq : z = q := T.rk_injective (by
      have := hp.symm.trans hq
      injection this)
    subst hzq
    exact T.edge_lvl hedge

/-! ## Commit atoms -/

theorem atom_lvl {N : ℕ} {x : T.Occ N} {po : Position 2}
    (dc : DecoratedCommit (T.cs N).history x po)
    (cell : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length))
    (mem : dc.commit.witness.ContainsCell cell) {z : T.Occ N}
    (hz : (commitAtom dc cell mem).ref = .birth (T.rk N z)) :
    T.lvl (T.reg N z) ≤ T.hgt po := by
  obtain ⟨hpos,-⟩ := Tile.Construction.Tower.DecorationReindex.commitAtom_spec dc cell mem
  have hb := (commitAtom dc cell mem).bound
  rw [hz] at hb
  change (T.cs N).history.lookup ((T.cs N).history.rank z) = some _ at hb
  rw [SourceHistory.lookup_rank] at hb
  have hzpos : T.pos N z = (commitAtom dc cell mem).position := by
    have := congrArg (fun p => p.map Prod.fst) hb
    show ((T.cs N).history.placement z).position = _
    simpa using this
  have hm : cell ∈ dc.commit.witness.cells := by
    unfold ExactDecoderWitness.ContainsCell at mem; exact mem
  have sub := Tile.Construction.Invariant.ParentPresent.past_sub x dc.commit.past
  let w := Tile.Construction.Tower.WitnessTransfer.transferSub dc.commit.witness sub
  have uses : w.UsesOccurrence (T.cs N).history z := by
    refine ⟨cell,?_,hzpos.trans hpos⟩
    change cell ∈ (Tile.Construction.Tower.WitnessTransfer.transfer dc.commit.witness _).cells
    rw [Tile.Construction.Tower.WitnessTransfer.transfer_cells]
    exact hm
  have howner : (T.reg N z).owner = po := ((T.cs N).roots po _ w).2 z uses
  have hc : cell ∈ T.cellsOf po := by rw [← T.decoration_cells dc]; exact hm
  exact T.lvl_le_of_cell z hc (hzpos.trans hpos) howner

/-! ## Bound choices and HEADs -/

theorem choice_target {N : ℕ} (child : T.Occ N) {ref : EntryRef}
    (h : choiceRef (T.reg N child) = some ref) (x : T.Occ N) (hx : ref = .birth (T.rk N x)) :
    ∃ r, choiceRef (T.reg N x) = some r := by
  suffices key : ∀ k : Nat, ∀ child : T.Occ N, T.rk N child = k →
      ∀ ref, choiceRef (T.reg N child) = some ref → ref = .birth (T.rk N x) →
      ∃ r, choiceRef (T.reg N x) = some r from key _ child rfl ref h hx
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro child hk ref h hx
    have self : ref = .birth (T.rk N child) → ∃ r, choiceRef (T.reg N x) = some r := by
      intro hs
      have hr : T.rk N x = T.rk N child := EntryRef.birth.inj (hx.symm.trans hs)
      rw [T.rk_injective hr]
      exact ⟨ref,h⟩
    change choiceRef ((T.cs N).ancestry.registration child).source = some ref at h
    rcases (T.cs N).ancestry.source_edge child with hinit | ⟨parent,href,hedge⟩
    · rw [initial_choiceRef hinit] at h
      cases h
    · rcases edge_choice hedge h with hr | hr | ⟨hp,-⟩
      · exact self hr
      · exact self (ownRef_birth ((T.cs N).ancestry.registration child).choice_bound hr)
      · have hlt : T.rk N parent < T.rk N child := by
          have hearlier := ((T.cs N).raw.parent child).atom.earlier
          rw [href] at hearlier
          exact hearlier
        exact ih _ (hk ▸ hlt) parent rfl ref hp hx

theorem choice_lvl {N : ℕ} {z o : T.Occ N}
    (h : choiceRef (T.reg N o) = some (.birth (T.rk N z))) :
    T.lvl (T.reg N z) = T.lvl (T.reg N o) := by
  obtain ⟨r,hr⟩ := T.choice_target o h z rfl
  have hown := choice_owner (T.cs N).ancestry o h z rfl
  rw [T.lvl_nonreceiver (nonreceiver_of_choice hr),T.lvl_nonreceiver (nonreceiver_of_choice h)]
  exact congrArg T.hgt hown

theorem head_lvl {N : ℕ} {z o : T.Occ N} {c : ReceiverContext code}
    {role : ReceiverRole hcode hseed c} (hr : T.reg N o = .receiver c role)
    (hz : c.head = .birth (T.rk N z)) : T.lvl (T.reg N z) = T.lvl (T.reg N o) := by
  obtain ⟨hd,-,⟨col,idx,hq,-⟩,hh,-⟩ :=
    Tile.Construction.Progress.ReceiverIdentity.receiver_head_root (T.cs N).ancestry (show
      ((T.cs N).ancestry.registration o).source = .receiver c role from hr)
  have : hd = z := T.rk_injective (by
    have := hh.symm.trans hz
    injection this)
  subst this
  change T.reg N hd = _ at hq
  rw [hq,hr]
  rfl

/-! ## Selected roots -/

theorem selected_lvl {N : ℕ} {z o : T.Occ N} {dsp : Dispatch.Occurrence}
    (hr : T.reg N o = .dispatch dsp) (hz : dsp.source.root.selected = .birth (T.rk N z)) :
    T.lvl (T.reg N z) = T.lvl (T.reg N o) := by
  obtain ⟨sel,-,role,-,-,hsel,-,-,hselreg,-,-,-,-,-,-,-,hsender,-⟩ :=
    (T.cs N).ancestry.selected_root o dsp hr
  have : sel = z := T.rk_injective (by
    have := hsel.symm.trans hz
    injection this)
  subst this
  change T.reg N sel = _ at hselreg
  rw [hselreg,hr]
  change T.hgt role.word.sender = T.hgt dsp.owner
  rw [hsender,Tile.Construction.Progress.OwnerDescent.dispatch_owner_root]

/-! ## Material entries, writers, auxiliaries -/

theorem entry_lvl {N : ℕ} {w : T.Occ N} {Tg : SourceMaterial.Stage code}
    (hT : SourceMaterial.stage (T.reg N w) = some Tg) :
    T.lvl (T.reg N ((T.cs N).materials.material w Tg hT).entry) = T.lvl (T.reg N w) := by
  have h1 : SourceMaterial.stage (T.reg N ((T.cs N).materials.material w Tg hT).entry) = some Tg :=
    ((T.cs N).materials.material w Tg hT).sameStage
  rw [T.lvl_of_stage h1,T.lvl_of_stage hT]

/-- A registered SELECT entry descends from a C′/D′ record whose context
reached its claim; the SELECT receiver writer belongs to that context. -/
theorem selectReceiver_lvl {N : ℕ} {e v : T.Occ N} {context : ReceiverContext code}
    {data : SourceMaterial.SelectStage} {writer : ReceiverRole hcode hseed context}
    (hword : data.word = context.selectWord)
    (hstage : SourceMaterial.stage (T.reg N e) = some (.select data))
    (hentry : SourceMaterial.IsEntry (T.reg N e))
    (hv : T.reg N v = .receiver context writer) :
    T.recvLvl context ≤ T.hgt context.receiver := by
  rcases he : T.reg N e with _ | ⟨role,ch⟩ | ⟨role,ch⟩ | _ | _
  · rw [he] at hstage
    rename_i c r
    cases r <;> simp [SourceMaterial.stage] at hstage
  · rw [he] at hstage
    simp only [SourceMaterial.stage,Option.some.injEq,SourceMaterial.Stage.select.injEq] at hstage
    have hrw : role.word = context.selectWord := by rw [← hword,← hstage]
    obtain ⟨src,c',index,-,hsrc,hw',-⟩ :=
      Tile.Construction.Invariant.SourceAncestry.select_station_ancestor (T.cs N).ancestry e role ch
          he
    have hsrc' : T.reg N src = .receiver c' (.cd index) := hsrc
    have hsel : context.selectWord = c'.selectWord := hrw.symm.trans hw'
    have hhead : context.head = c'.head := congrArg WordVersion.anchor hsel
    obtain ⟨h1,-,⟨col1,idx1,hq1,-⟩,hh1,-⟩ :=
      Tile.Construction.Progress.ReceiverIdentity.receiver_head_root (T.cs N).ancestry (show
        ((T.cs N).ancestry.registration v).source = .receiver context writer from hv)
    obtain ⟨h2,-,⟨col2,idx2,hq2,-⟩,hh2,-⟩ :=
      Tile.Construction.Progress.ReceiverIdentity.receiver_head_root (T.cs N).ancestry hsrc
    have h12 : h1 = h2 := T.rk_injective (by
      have := (hh1.symm.trans hhead).trans hh2
      injection this)
    subst h12
    rw [hq1] at hq2
    simp only [AuthSource.receiver.injEq] at hq2
    obtain ⟨rfl,-⟩ := hq2
    have := T.sender_le_of_afterClaim src hsrc' trivial
    rw [T.lvl_receiver] at this
    rw [this]
  · rw [he] at hentry
    exact hentry.elim
  · rw [he] at hstage
    rename_i role
    rcases role with ⟨ref,parent,source,index,choice,choiceEq⟩
    cases source <;> simp [SourceMaterial.stage] at hstage
  · rw [he] at hstage
    simp [SourceMaterial.stage] at hstage

theorem realized_writer_lvl {N : ℕ} {e : T.Occ N} {own : Position 2}
    {Tg : SourceMaterial.Stage code} {need : SourceMaterial.Need}
    (q : SourceMaterial.Recipe code hcode hseed Tg need)
    (z : SourceMaterial.Realized (T.cs N).ancestry e own q)
    (hstage : SourceMaterial.stage (T.reg N e) = some Tg)
    (hentry : SourceMaterial.IsEntry (T.reg N e))
    {src : AuthSource code hcode hseed} (hs : q.writer = some src) :
    T.lvl src ≤ T.stageLvl Tg := by
  cases q with
  | receiver context phase need writer allowed site =>
    simp only [SourceMaterial.Recipe.writer,Option.some.injEq] at hs
    subst hs
    exact le_refl _
  | selectReceiver context data need writer allowed word side parity frame site =>
    simp only [SourceMaterial.Recipe.writer,Option.some.injEq] at hs
    subst hs
    have hv := (z.writer _ rfl).source_eq
    change T.reg N (z.writer _ rfl).occurrence = _ at hv
    rw [T.lvl_receiver]
    change T.recvLvl context ≤ T.hgt data.word.sender
    rw [word]
    exact T.selectReceiver_lvl word hstage hentry hv
  | incoming context phase need allowed gate writer target last gateRef sameSource =>
    simp only [SourceMaterial.Recipe.writer,Option.some.injEq] at hs
    subst hs
    have hreg := z.auxiliary (.outgoing gate) (List.mem_singleton_self _)
    have hcb := ((T.cs N).ancestry.registration hreg.occurrence).choice_bound
    change (T.reg N hreg.occurrence).ChoiceBound _ _ at hcb
    have hsrc : T.reg N hreg.occurrence = .outgoing gate := hreg.source_eq
    rw [hsrc] at hcb
    obtain ⟨href,-,-⟩ := hcb
    change T.hgt writer.source.context.word.sender ≤ T.recvLvl context
    rw [T.recvLvl_birth (gateRef.trans href),sameSource,← handoff_q6_sender target]
    exact le_max_right _ _
  | seed => simp [SourceMaterial.Recipe.writer] at hs
  | dispatchPrevious root phase need writer previous site =>
    simp only [SourceMaterial.Recipe.writer,Option.some.injEq] at hs
    subst hs
    change T.hgt writer.owner ≤ T.hgt root.word.sender
    rw [Tile.Construction.Progress.OwnerDescent.dispatch_owner_root]
    rcases writer with ⟨ref,parent,source,index,choice,choiceEq⟩
    cases phase <;> cases source <;> simp only [SourceMaterial.DispatchPrecedes] at previous <;>
      first | exact previous.elim | (obtain ⟨rfl,-⟩ := previous; exact le_refl
                                      _) | (obtain ⟨rfl,-,-⟩ := previous; exact le_refl _)
  | selectPhaseZero root phase need zero final choice writer allowed word owner =>
    simp only [SourceMaterial.Recipe.writer,Option.some.injEq] at hs
    subst hs
    change _ ≤ T.hgt root.word.sender
    cases writer with
    | selectStation role ch =>
      obtain ⟨hw,-⟩ := allowed
      change T.hgt role.word.sender ≤ _
      rw [hw,owner]
    | selectReturn role ch =>
      obtain ⟨hw,-⟩ := allowed
      change T.hgt role.word.sender ≤ _
      rw [hw,owner]
    | _ => exact allowed.elim
  | fanOutgoing context frame need gate writer root live bay source word kind nativeFrame
      allowed =>
    simp only [SourceMaterial.Recipe.writer,Option.some.injEq] at hs
    subst hs
    change T.hgt writer.owner ≤ T.hgt context.word.sender
    rw [Tile.Construction.Progress.OwnerDescent.dispatch_owner_root,word]
    rcases writer with ⟨ref,parent,source,index,choice,choiceEq⟩
    cases source <;> simp only [SourceMaterial.FanWriter] at allowed <;>
      first | exact allowed.elim | (subst allowed; exact le_refl _)
  | outgoing context frame need gate writer target last sameSource =>
    simp only [SourceMaterial.Recipe.writer,Option.some.injEq] at hs
    subst hs
    change T.hgt writer.source.context.word.sender ≤ T.hgt context.word.sender
    rw [sameSource,Tile.Construction.Progress.OwnerDescent.handoff_sender target]
  | delayFinal context frame need gate writer run deposit source target last allowed =>
    simp only [SourceMaterial.Recipe.writer,Option.some.injEq] at hs
    subst hs
    change T.hgt writer.source.context.word.sender ≤ T.hgt context.word.sender
    rw [Tile.Construction.Progress.OwnerDescent.handoff_sender target,source]
    rcases writer with ⟨ref,parent,wsource,frame',fe,nw,idx,ch,ce⟩
    cases wsource <;> simp only [SourceMaterial.DelayWriter] at allowed <;>
      first | exact allowed.elim | (obtain ⟨h,-⟩ := allowed; simp only
                                      [SourcePiece.context,DelayRun.word,h,le_refl])

theorem realized_aux_lvl {N : ℕ} {e : T.Occ N} {own : Position 2}
    {Tg : SourceMaterial.Stage code} {need : SourceMaterial.Need}
    (q : SourceMaterial.Recipe code hcode hseed Tg need)
    (z : SourceMaterial.Realized (T.cs N).ancestry e own q)
    {src : AuthSource code hcode hseed} (hs : src ∈ q.auxiliary) :
    T.lvl src ≤ T.stageLvl Tg := by
  cases q with
  | incoming context phase need allowed gate writer target last gateRef sameSource =>
    simp only [SourceMaterial.Recipe.auxiliary,List.mem_singleton] at hs
    subst hs
    have hreg := z.auxiliary (.outgoing gate) (List.mem_singleton_self _)
    have hcb := ((T.cs N).ancestry.registration hreg.occurrence).choice_bound
    change (T.reg N hreg.occurrence).ChoiceBound _ _ at hcb
    have hsrc : T.reg N hreg.occurrence = .outgoing gate := hreg.source_eq
    rw [hsrc] at hcb
    obtain ⟨href,-,-⟩ := hcb
    change T.hgt gate.source.context.word.sender ≤ T.recvLvl context
    rw [T.recvLvl_birth (gateRef.trans href),← handoff_q6_sender target]
    exact le_max_right _ _
  | selectPhaseZero root phase need zero final choice writer allowed word owner =>
    simp only [SourceMaterial.Recipe.auxiliary,List.mem_singleton] at hs
    subst hs
    change T.hgt final.word.sender ≤ T.hgt root.word.sender
    rw [owner]
  | fanOutgoing context frame need gate writer root live bay source word =>
    simp only [SourceMaterial.Recipe.auxiliary,List.mem_singleton] at hs
    subst hs
    change T.hgt gate.owner ≤ T.hgt context.word.sender
    rw [Tile.Construction.Progress.OwnerDescent.dispatch_owner_root,source,word]
    rfl
  | outgoing context frame need gate writer target =>
    simp only [SourceMaterial.Recipe.auxiliary,List.mem_singleton] at hs
    subst hs
    change T.hgt gate.source.context.word.sender ≤ T.hgt context.word.sender
    rw [Tile.Construction.Progress.OwnerDescent.handoff_sender target]
  | delayFinal context frame need gate writer run deposit source target =>
    simp only [SourceMaterial.Recipe.auxiliary,List.mem_singleton] at hs
    subst hs
    change T.hgt gate.source.context.word.sender ≤ T.hgt context.word.sender
    rw [Tile.Construction.Progress.OwnerDescent.handoff_sender target]
  | _ => simp [SourceMaterial.Recipe.auxiliary] at hs

/-! ## The requirements -/

/-- A registered writer or auxiliary, or a birth atom of its Commit decoration. -/
def RegNeed {N : ℕ} {e : T.Occ N} {own : Position 2} {s : AuthSource code hcode hseed}
    (v : SourceMaterial.RegisteredEarlier (T.cs N).ancestry e own s) (z : T.Occ N) : Prop :=
  v.occurrence = z ∨ ∃ (dc : DecoratedCommit (T.cs N).history e s.owner)
    (cell : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length))
    (mem : dc.commit.witness.ContainsCell cell),
    v.decoration = .represented dc ∧ (commitAtom dc cell mem).ref = .birth (T.rk N z)

/-- What the record of `o` itself needs strictly earlier (or the entry, at or before). -/
def DNeed (N : ℕ) (z o : T.Occ N) : Prop :=
  ((T.cs N).raw.parent o).atom.ref = .birth (T.rk N z) ∨
  (∃ (q : T.Occ N) (hq : ((T.cs N).raw.parent o).atom.ref = .birth (T.rk N q))
    (dc : DecoratedCommit (T.cs N).history o (T.reg N q).owner)
    (cell : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length))
    (mem : dc.commit.witness.ContainsCell cell),
    (T.cs N).ancestry.represented_parent o q hq = .represented dc ∧
    (commitAtom dc cell mem).ref = .birth (T.rk N z)) ∨
  (choiceRef (T.reg N o) = some (.birth (T.rk N z)) ∧ z ≠ o) ∨
  (∃ (c : ReceiverContext code) (role : ReceiverRole hcode hseed c),
    T.reg N o = .receiver c role ∧ c.head = .birth (T.rk N z) ∧ z ≠ o) ∨
  (∃ dsp : Dispatch.Occurrence, T.reg N o = .dispatch dsp ∧
    dsp.source.root.selected = .birth (T.rk N z)) ∨
  (∃ (dsp : Dispatch.Occurrence) (final : SelectReturnRole) (lc : EntryRef),
    T.reg N o = .dispatch dsp ∧ T.reg N z = .selectReturn final lc ∧
    final.word.sender = dsp.source.root.word.sender ∧ T.rk N z < T.rk N o) ∨
  (∃ (Tg : SourceMaterial.Stage code) (hT : SourceMaterial.stage (T.reg N o) = some Tg),
    ((T.cs N).materials.material o Tg hT).entry = z ∧ z ≠ o)

/-- What the material of consumer `w` needs strictly before its entry `e`. -/
def CNeed (N : ℕ) (w z e : T.Occ N) : Prop :=
  ∃ (Tg : SourceMaterial.Stage code) (hT : SourceMaterial.stage (T.reg N w) = some Tg),
    ((T.cs N).materials.material w Tg hT).entry = e ∧
    ∃ i, (∃ src hs, T.RegNeed ((((T.cs N).materials.material w Tg hT).realized i).writer src hs)
        z) ∨
      (∃ src hs, T.RegNeed ((((T.cs N).materials.material w Tg hT).realized i).auxiliary src hs) z)

/-! ## Order -/

theorem earlierOrSelf_lt {N : ℕ} {z o : T.Occ N}
    (h : (T.cs N).history.Earlier (.birth (T.rk N z)) o ∨
      (EntryRef.birth (T.rk N z) : EntryRef) = .birth ((T.cs N).history.rank o))
    (hne : z ≠ o) : T.rk N z < T.rk N o := by
  rcases h with h | h
  · exact h
  · exact absurd (T.rk_injective (by injection h)) hne

theorem dneed_lt {N : ℕ} {z o : T.Occ N} (h : T.DNeed N z o) : T.rk N z < T.rk N o := by
  rcases h with h | ⟨q,hq,dc,cell,mem,-,h⟩ | ⟨h,hne⟩ | ⟨c,role,hr,hh,hne⟩ | ⟨dsp,hr,hs⟩ |
    ⟨-,-,-,-,-,-,h⟩ | ⟨Tg,hT,he,hne⟩
  · have := ((T.cs N).raw.parent o).atom.earlier
    rw [h] at this; exact this
  · have := (commitAtom dc cell mem).earlier
    rw [h] at this; exact this
  · have hb := ((T.cs N).ancestry.registration o).choice_bound
    change (T.reg N o).ChoiceBound _ _ at hb
    generalize T.reg N o = s at hb h
    cases s with
    | receiver => simp [choiceRef] at h
    | selectStation role choice =>
      simp only [choiceRef] at h
      subst h
      obtain ⟨i,-,hrest⟩ := hb
      exact T.earlierOrSelf_lt hrest.2.2 hne
    | selectReturn role choice =>
      simp only [choiceRef,Option.some.injEq] at h
      subst h
      exact hb.2
    | dispatch role =>
      rcases hb.2.2 _ h with hE | hE
      · exact hE
      · exact T.earlierOrSelf_lt (Or.inr (hE.trans hb.1)) hne
    | outgoing role =>
      rcases hb.2.2 _ h with hE | hE
      · exact hE
      · exact T.earlierOrSelf_lt (Or.inr (hE.trans hb.1)) hne
  · have hb := ((T.cs N).ancestry.registration o).root_bound
    change (T.reg N o).RootBound _ _ at hb
    rw [hr] at hb
    obtain ⟨⟨hd,hhd,hle,-⟩,-⟩ := hb
    have : hd = z := T.rk_injective (by
      have := hhd.symm.trans hh
      injection this)
    subst this
    rcases Nat.lt_or_eq_of_le hle with hl | hl
    · exact hl
    · exact absurd (T.rk_injective hl) hne
  · obtain ⟨sel,-,-,-,-,hsel,hearly,-⟩ := (T.cs N).ancestry.selected_root o dsp hr
    rw [hs] at hearly
    exact hearly
  · exact h
  · have hle := ((T.cs N).materials.material o Tg hT).at_or_before
    rw [he] at hle
    rcases Nat.lt_or_eq_of_le hle with hl | hl
    · exact hl
    · exact absurd (T.rk_injective hl) hne

theorem regNeed_lt {N : ℕ} {e : T.Occ N} {own : Position 2} {s : AuthSource code hcode hseed}
    {v : SourceMaterial.RegisteredEarlier (T.cs N).ancestry e own s} {z : T.Occ N}
    (h : T.RegNeed v z) : T.rk N z < T.rk N e := by
  rcases h with rfl | ⟨dc,cell,mem,-,h⟩
  · exact v.earlier
  · have := (commitAtom dc cell mem).earlier
    rw [h] at this; exact this

theorem cneed_lt {N : ℕ} {w z e : T.Occ N} (h : T.CNeed N w z e) : T.rk N z < T.rk N e := by
  obtain ⟨Tg,hT,he,i,⟨src,hs,h⟩ | ⟨src,hs,h⟩⟩ := h
  · have := T.regNeed_lt h; rw [he] at this; exact this
  · have := T.regNeed_lt h; rw [he] at this; exact this

/-! ## Levels -/

theorem dneed_lvl {N : ℕ} {z o : T.Occ N} (h : T.DNeed N z o) :
    T.lvl (T.reg N z) ≤ T.lvl (T.reg N o) := by
  rcases h with h | ⟨q,hq,dc,cell,mem,hd,h⟩ | ⟨h,-⟩ | ⟨c,role,hr,hh,-⟩ | ⟨dsp,hr,hs⟩ |
    ⟨dsp,final,lc,hr,hz,hsend,-⟩ | ⟨Tg,hT,he,-⟩
  · exact T.parent_lvl h
  · exact le_trans (T.atom_lvl dc cell mem h)
      (le_trans (T.hgt_owner_le_lvl _) (T.parent_lvl hq))
  · exact (T.choice_lvl h).le
  · exact (T.head_lvl hr hh).le
  · exact (T.selected_lvl hr hs).le
  · rw [hz,hr]
    change T.hgt final.word.sender ≤ T.hgt dsp.owner
    rw [hsend,Tile.Construction.Progress.OwnerDescent.dispatch_owner_root]
  · rw [← he]; exact (T.entry_lvl hT).le

theorem regNeed_lvl {N : ℕ} {e : T.Occ N} {own : Position 2} {s : AuthSource code hcode hseed}
    {v : SourceMaterial.RegisteredEarlier (T.cs N).ancestry e own s} {z : T.Occ N}
    (h : T.RegNeed v z) : T.lvl (T.reg N z) ≤ T.lvl s := by
  rcases h with rfl | ⟨dc,cell,mem,-,h⟩
  · have : T.reg N v.occurrence = s := v.source_eq
    rw [this]
  · exact le_trans (T.atom_lvl dc cell mem h) (T.hgt_owner_le_lvl s)

theorem cneed_lvl {N : ℕ} {w z e : T.Occ N} (h : T.CNeed N w z e) :
    T.lvl (T.reg N z) ≤ T.lvl (T.reg N e) ∧ T.lvl (T.reg N e) = T.lvl (T.reg N w) := by
  obtain ⟨Tg,hT,he,i,hh⟩ := h
  set m := (T.cs N).materials.material w Tg hT
  have hent : T.lvl (T.reg N e) = T.lvl (T.reg N w) := by rw [← he]; exact T.entry_lvl hT
  refine ⟨?_,hent⟩
  have hstage : SourceMaterial.stage (T.reg N m.entry) = some Tg := m.sameStage
  have hlvlE : T.lvl (T.reg N m.entry) = T.stageLvl Tg := T.lvl_of_stage hstage
  rw [← he,hlvlE]
  rcases hh with ⟨src,hs,h⟩ | ⟨src,hs,h⟩
  · exact le_trans (T.regNeed_lvl h)
      (T.realized_writer_lvl (m.recipe i) (m.realized i) hstage m.first hs)
  · exact le_trans (T.regNeed_lvl h) (T.realized_aux_lvl (m.recipe i) (m.realized i) hs)

end TowerData
end

#print axioms TowerData.lvl_of_stage
#print axioms TowerData.edge_lvl
#print axioms TowerData.atom_lvl
#print axioms TowerData.choice_lvl
#print axioms TowerData.selectReceiver_lvl
#print axioms TowerData.realized_writer_lvl
#print axioms TowerData.realized_aux_lvl
#print axioms TowerData.dneed_lt
#print axioms TowerData.cneed_lt
#print axioms TowerData.dneed_lvl
#print axioms TowerData.cneed_lvl

end Tile.Construction.Tower.Sites
