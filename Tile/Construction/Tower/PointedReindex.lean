/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.DecorationReindex

/-! Pointed rank-map transport (`docs/r5-m3-tower-limit-proof.md` Lemma 1.3(b)(c)).

The transports of `Tile.Construction.Tower.BindingReindex` and
`Tile.Construction.Tower.DecorationReindex` use the order of the good ranks only against the rank of
the child `x`. Here that is the hypothesis: every good rank BELOW the child's rank maps below the
child's image. No order among the other references is assumed. This is the form the tower limit
supplies, where only the chronology edges into a site are order-preserved. -/
set_option autoImplicit false
namespace Tile.Construction.Tower.PointedReindex
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Tower.RecordReindex Tile.Construction.Prefix.DecoderWitness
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

section MapA
variable {X Y : (simulator code hcode hseed).State}
  {old : SourceHistory code hcode hseed X} {new : SourceHistory code hcode hseed Y}
  {rk : ℕ → ℕ} {Good : ℕ → Prop}
  (hlook : ∀ n, Good n → new.lookup (rk n) = old.lookup n)
  {x : old.NonseedOccurrence} {y : new.NonseedOccurrence}
  (hlt : ∀ m, Good m → m < old.rank x → rk m < rk (old.rank x))
  (hy : new.rank y = rk (old.rank x))
include hlook hlt hy

theorem earlier_reindex {ref : EntryRef} (hg : Tile.Construction.Tower.BindingReindex.RefGood Good
    ref) (h : old.Earlier ref x) :
    new.Earlier (ref.reindex rk) y := by
  cases ref with
  | seed q => trivial
  | birth n =>
    change rk n < new.rank y
    rw [hy]
    exact hlt _ hg h

theorem self_reindex {ref : EntryRef} (h : ref = .birth (old.rank x)) :
    ref.reindex rk = .birth (new.rank y) := by
  rw [h,hy]
  rfl

theorem earlierOrSelf_reindex {ref : EntryRef} (hg :
    Tile.Construction.Tower.BindingReindex.RefGood Good ref)
    (h : old.Earlier ref x ∨ ref = .birth (old.rank x)) :
    new.Earlier (ref.reindex rk) y ∨ ref.reindex rk = .birth (new.rank y) := by
  rcases h with h | h
  · exact Or.inl (earlier_reindex hlook hlt hy hg h)
  · exact Or.inr (self_reindex hlook hlt hy h)

end MapA

section Registration
variable {X Y : (simulator code hcode hseed).State}
  {old : SourceHistory code hcode hseed X} {new : SourceHistory code hcode hseed Y}
  {rk : ℕ → ℕ} {Good : ℕ → Prop}
  (hlook : ∀ n, Good n → new.lookup (rk n) = old.lookup n)
  {x : old.NonseedOccurrence} {y : new.NonseedOccurrence}
  (hlt : ∀ m, Good m → m < old.rank x → rk m < rk (old.rank x))
  (hy : new.rank y = rk (old.rank x))
include hlook hlt hy

theorem choiceBound_reindex {a : AuthSource code hcode hseed}
    (hg : Tile.Construction.Tower.BindingReindex.ChoiceRefsGood Good a)
    (h : a.ChoiceBound old x) : (AuthSource.reindex rk a).ChoiceBound new y := by
  have hlook' : ∀ n, Good n → new.lookup (rk n) = old.lookup n := hlook
  cases a with
  | receiver => trivial
  | selectStation role choice =>
    change (SelectStationRole.reindex rk role).ChoiceBinding new y
        (choice.map (EntryRef.reindex rk))
    cases choice with
    | none => exact h
    | some ref =>
      have hgr : Tile.Construction.Tower.BindingReindex.RefGood Good ref := hg ref rfl
      obtain ⟨i,hi,hm,hb,he⟩ := h
      exact ⟨i,hi,hm,Tile.Construction.Tower.BindingReindex.historyBinding_reindex hlook' hgr hb,
        earlierOrSelf_reindex hlook hlt hy hgr he⟩
  | selectReturn role choice =>
    obtain ⟨hb,he⟩ := h
    exact ⟨Tile.Construction.Tower.BindingReindex.exit_choiceBinding_reindex hlook' role.exit
        role.frame hg hb,
      earlier_reindex hlook hlt hy hg he⟩
  | dispatch role =>
    obtain ⟨href,hb,hc⟩ := h
    refine
        ⟨self_reindex hlook hlt hy href,
        Tile.Construction.Tower.BindingReindex.dispatch_choiceBinding_reindex hlook' hg hb,?_⟩
    intro ref hr
    change role.choice.map (EntryRef.reindex rk) = some ref at hr
    cases hrc : role.choice with
    | none => rw [hrc] at hr; cases hr
    | some r0 =>
      rw [hrc] at hr
      cases hr
      rcases hc r0 hrc with he | he
      · exact Or.inl (earlier_reindex hlook hlt hy (hg r0 hrc) he)
      · exact Or.inr (congrArg (EntryRef.reindex rk) he)
  | outgoing role =>
    obtain ⟨href,hb,hc⟩ := h
    refine
        ⟨self_reindex hlook hlt hy href,
        Tile.Construction.Tower.BindingReindex.outgoing_choiceBinding_reindex hlook' hg hb,?_⟩
    intro ref hr
    change role.choice.map (EntryRef.reindex rk) = some ref at hr
    cases hrc : role.choice with
    | none => rw [hrc] at hr; cases hr
    | some r0 =>
      rw [hrc] at hr
      cases hr
      rcases hc r0 hrc with he | he
      · exact Or.inl (earlier_reindex hlook hlt hy (hg r0 hrc) he)
      · exact Or.inr (congrArg (EntryRef.reindex rk) he)

theorem rootBound_reindex {a : AuthSource code hcode hseed}
    (hg : Tile.Construction.Tower.BindingReindex.HeadGood Good a)
    (h : a.RootBound old x) : (AuthSource.reindex rk a).RootBound new y := by
  cases a with
  | receiver context role =>
    obtain ⟨⟨head,hhead,hle,hpos,htile⟩,hq⟩ := h
    have hgh : Good (old.rank head) := by
      have := hg
      change Tile.Construction.Tower.BindingReindex.RefGood Good context.head at this
      rw [hhead] at this
      exact this
    have hl := hlook _ hgh
    rw [SourceHistory.lookup_rank] at hl
    obtain ⟨z,hz,zpos,ztile⟩ := Tile.Construction.Tower.BindingReindex.lookup_some new hl
    refine ⟨⟨z,?_,?_,?_,?_⟩,?_⟩
    · change context.head.reindex rk = _
      rw [hhead,hz]
      rfl
    · rw [hz,hy]
      rcases Nat.lt_or_eq_of_le hle with hlt' | heq
      · exact (hlt _ hgh hlt').le
      · rw [heq]
    · rw [zpos,hpos]
      rfl
    · rw [ztile,htile]
      rfl
    · cases role with
      | q6 column index =>
        intro c0 i0
        have := hq c0 i0
        change context.head.reindex rk = _
        rw [this,hy]
        rfl
      | _ => trivial
  | _ => trivial

def registration_reindex (r : AuthRegistration old x)
    (hplace : new.placement y = old.placement x)
    (hc : Tile.Construction.Tower.BindingReindex.ChoiceRefsGood Good r.source)
        (hh : Tile.Construction.Tower.BindingReindex.HeadGood Good r.source) :
    AuthRegistration new y where
  source := AuthSource.reindex rk r.source
  node_eq := by rw [move_reindex,r.node_eq,hplace]
  choice_bound := choiceBound_reindex hlook hlt hy hc r.choice_bound
  root_bound := rootBound_reindex hlook hlt hy hh r.root_bound

end Registration

section Deco
variable {X Y : (simulator code hcode hseed).State}
  {old : SourceHistory code hcode hseed X} {new : SourceHistory code hcode hseed Y}
  {rk : ℕ → ℕ} {Good : ℕ → Prop}
  (hlook : ∀ n, Good n → new.lookup (rk n) = old.lookup n)
  {x : old.NonseedOccurrence} {y : new.NonseedOccurrence}
  (hlt : ∀ m, Good m → m < old.rank x → rk m < rk (old.rank x))
  (hy : new.rank y = rk (old.rank x))
include hlook hlt hy

/-- A good earlier atom of `x`, as an earlier atom of `y`. -/
def atom_reindex (a : old.EarlierAtom x) (hg : Tile.Construction.Tower.BindingReindex.RefGood Good
    a.ref) : new.EarlierAtom y where
  ref := a.ref.reindex rk
  position := a.position
  tile := a.tile
  bound := Tile.Construction.Tower.BindingReindex.historyBinding_reindex hlook hg a.bound
  earlier := earlier_reindex hlook hlt hy hg a.earlier

theorem atom_reindex_rel (a : old.EarlierAtom x) (hg :
    Tile.Construction.Tower.BindingReindex.RefGood Good a.ref) :
    CertificateTransport.Atom rk a (atom_reindex hlook hlt hy a hg) := ⟨rfl,rfl,rfl⟩

/-- A good earlier atom of `x` is present in every finite past of `y`. -/
theorem atom_present (a : old.EarlierAtom x) (hg :
    Tile.Construction.Tower.BindingReindex.RefGood Good a.ref)
    (past : new.FinitePast y) : past.state.1 a.position = some a.tile := by
  rcases hr : a.ref with q | n
  · have hb := a.bound
    rw [hr] at hb
    obtain ⟨hq,hs⟩ := hb
    have h0 : ((simulator code hcode hseed).seedState).1 a.position = some a.tile := by
      rw [seedState_raw,← hq]
      exact hs
    exact past.run.isSubconfiguration _ _ _ h0
  · have hb := a.bound
    rw [hr] at hb
    have he := a.earlier
    rw [hr] at he
    have hgn : Good n := by
      have := hg
      rw [hr] at this
      exact this
    change old.lookup n = some (a.position,a.tile) at hb
    have hl := hlook n hgn
    rw [hb] at hl
    obtain ⟨z,hz,zpos,ztile⟩ := Tile.Construction.Tower.BindingReindex.lookup_some new hl
    have hzy : new.rank z < new.rank y := by
      rw [hz,hy]
      exact hlt _ hgn he
    have hmem := Tile.Construction.Tower.KeptHistory.placement_mem_placementsBefore new hzy
    have := past.run.final_value_of_mem _ hmem
    rw [zpos,ztile] at this
    exact this

/-- A decorated Commit whose atoms are all good transfers to `y`. -/
def commit_reindex {owner : Position 2} (c : DecoratedCommit old x owner)
    (hg : ∀ cell member, Tile.Construction.Tower.BindingReindex.RefGood Good
        (commitAtom c cell member).ref) :
    DecoratedCommit new y owner := by
  let past := Classical.choice (new.finitePast_nonempty y)
  have keep : ∀ cell ∈ c.commit.witness.cells, ∀ τ,
      Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length)
          c.commit.past.state.1
          (Tile.Construction.Encoding.GridLayout.slice.embed owner) cell = some τ →
        Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) past.state.1
          (Tile.Construction.Encoding.GridLayout.slice.embed owner) cell = some τ := by
    intro cell hcell τ hτ
    have member : c.commit.witness.ContainsCell cell := by
      unfold ExactDecoderWitness.ContainsCell
      exact hcell
    obtain ⟨hpos,htile⟩ := Tile.Construction.Tower.DecorationReindex.commitAtom_spec c cell member
    unfold FullAtomAt EarlierCommit.raw at htile
    rw [Blocks.extract_apply] at hτ ⊢
    rw [hpos] at htile
    rw [htile] at hτ
    cases hτ
    have hp := atom_present hlook hlt hy (commitAtom c cell member) (hg cell member) past
    rw [hpos] at hp
    exact hp
  let w := Tile.Construction.Tower.WitnessTransfer.transfer c.commit.witness keep
  have hcells : w.cells = c.commit.witness.cells :=
      Tile.Construction.Tower.WitnessTransfer.transfer_cells _ keep
  have mem : ∀ cell, w.ContainsCell cell → c.commit.witness.ContainsCell cell := by
    intro cell m
    unfold ExactDecoderWitness.ContainsCell at m ⊢
    rw [hcells] at m
    exact m
  refine ⟨⟨past,c.commit.targetTile,w⟩,?_⟩
  unfold CommitDependencies
  exact {
    atom := fun cell m => atom_reindex hlook hlt hy (commitAtom c cell (mem cell m))
      (hg cell (mem cell m))
    position_eq := fun cell m => (Tile.Construction.Tower.DecorationReindex.commitAtom_spec c cell
                                    (mem cell m)).1
    tile_eq := fun cell m => by
      unfold FullAtomAt EarlierCommit.raw
      exact atom_present hlook hlt hy (commitAtom c cell (mem cell m))
        (hg cell (mem cell m)) past }

theorem commit_reindex_rel {owner : Position 2} (c : DecoratedCommit old x owner)
    (hg : ∀ cell member, Tile.Construction.Tower.BindingReindex.RefGood Good
        (commitAtom c cell member).ref) :
    CertificateTransport.Commit rk c (commit_reindex hlook hlt hy c hg) := by
  unfold CertificateTransport.Commit
  refine ⟨rfl,rfl,Tile.Construction.Tower.WitnessTransfer.transfer_selection _ _,
    Tile.Construction.Tower.WitnessTransfer.transfer_cells _ _,?_⟩
  intro cell oldMember newMember
  with_unfolding_all exact ⟨rfl,rfl,rfl⟩

/-- A parent decoration whose Commit atoms are all good transfers to `y`. -/
def decoration_reindex {parentOwner childOwner : Position 2}
    (d : ParentDecoration old x parentOwner childOwner)
    (hg : ∀ c, d = .represented c → ∀ cell member, Tile.Construction.Tower.BindingReindex.RefGood
        Good (commitAtom c cell member).ref) :
    ParentDecoration new y parentOwner childOwner :=
  match d, hg with
  | .same e, _ => .same e
  | .represented c, hg => .represented (commit_reindex hlook hlt hy c (hg c rfl))

theorem decoration_reindex_rel {parentOwner childOwner : Position 2}
    (d : ParentDecoration old x parentOwner childOwner)
    (hg : ∀ c, d = .represented c → ∀ cell member, Tile.Construction.Tower.BindingReindex.RefGood
        Good (commitAtom c cell member).ref) :
    CertificateTransport.Decoration rk d (decoration_reindex hlook hlt hy d hg) := by
  cases d with
  | same e => exact ⟨rfl,rfl,trivial⟩
  | represented c => exact ⟨rfl,rfl,commit_reindex_rel hlook hlt hy c (hg c rfl)⟩

end Deco

end

end Tile.Construction.Tower.PointedReindex

#print axioms Tile.Construction.Tower.PointedReindex.registration_reindex
#print axioms Tile.Construction.Tower.PointedReindex.commit_reindex_rel
#print axioms Tile.Construction.Tower.PointedReindex.decoration_reindex_rel
