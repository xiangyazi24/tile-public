/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Progress.OwnerDescent

/-! # M4: identity of the actual receiver context

`docs/r5-m4-proof.md` §2.2 (line 115, "Same-q actual material … by guarded birth
induction on the actual predecessor path") and §2.3 (line 135, "Actual
matched-parent descent fixes the root"). The structural part:

* `receiver_head_root`: every actual receiver occurrence of context `c`
  descends, along the chosen positive parents, from an occurrence registered as
  `c`'s first Q6 tile; that occurrence is `c`'s HEAD (`c.head` is its birth) and
  lies at `c.headPosition`;
* `context_unique`: in a finite actual history, two receiver contexts with the
  same receiver block and side that both carry actual material are equal: their
  HEADs sit at the same site, positions of a run are distinct, and the HEAD's
  registration is a single source value. Hence all actual same-side intake
  material of `y` belongs to ONE context (one raw word, one frame). -/
set_option autoImplicit false
namespace Tile.Construction.Progress.ReceiverIdentity
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.OwnerDescent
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

/-- Birth rank identifies the occurrence. -/
theorem rank_injective {source : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed source) {a b : history.NonseedOccurrence}
    (h : history.rank a = history.rank b) : a = b := by
  cases history with
  | finite placements run => exact Fin.ext h
  | omega src trace finish_eq => exact h

/-- In a finite actual history each site is placed at most once. -/
theorem finite_occurrence_eq_of_position {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {a b : (SourceHistory.finite placements run).NonseedOccurrence}
    (h : ((SourceHistory.finite placements run).placement a).position =
      ((SourceHistory.finite placements run).placement b).position) : a = b := by
  change Fin placements.length at a b
  have hnodup := run.positions_nodup (simulator code hcode hseed)
  change (placements.get a).position = (placements.get b).position at h
  have ha : (placements.map System.Placement.position).get
      ⟨a.val,by rw [List.length_map]; exact a.isLt⟩ = (placements.get a).position := by
    simp
  have hb : (placements.map System.Placement.position).get
      ⟨b.val,by rw [List.length_map]; exact b.isLt⟩ = (placements.get b).position := by
    simp
  have := (List.Nodup.get_inj_iff hnodup).mp (ha.trans (h.trans hb.symm))
  exact Fin.ext (by simpa using this)

/-- Material of context `c`. -/
def MaterialOf (c : ReceiverContext code) (s : AuthSource code hcode hseed) : Prop :=
  ∃ role : ReceiverRole hcode hseed c, s = .receiver c role

/-- The first Q6 tile of context `c`. -/
def FirstQ6Of (c : ReceiverContext code) (s : AuthSource code hcode hseed) : Prop :=
  ∃ (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length),
    s = .receiver c (.q6 column index) ∧ column.val = 0 ∧ index.val = 0

theorem materialOf_init (c : ReceiverContext code) (s : AuthSource code hcode hseed)
    (parent self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) (h : s.Initial parent self)
    (hP : MaterialOf c s) : FirstQ6Of c s := by
  obtain ⟨role,rfl⟩ := hP
  cases role with
  | q6 column index =>
    obtain ⟨-,-,-,-,-,-,-,-,hcol,hidx⟩ := h
    exact ⟨column,index,rfl,hcol,hidx⟩
  | chain => exact h.elim
  | probe => exact h.elim
  | reset => exact h.elim
  | apex => exact h.elim
  | claim => exact h.elim
  | ret => exact h.elim
  | cd => exact h.elim

theorem materialOf_edge (c : ReceiverContext code)
    (ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (s t : AuthSource code hcode hseed) (hedge : AuthSourceEdge ref s t)
    (hP : MaterialOf c t) : FirstQ6Of c t ∨ MaterialOf c s := by
  obtain ⟨role,hrole⟩ := hP
  cases hedge with
  | receiver context before after edge =>
    simp only [AuthSource.receiver.injEq] at hrole
    obtain ⟨rfl,-⟩ := hrole
    exact Or.inr ⟨before,rfl⟩
  | outgoingReceiver before context column index target last gate firstColumn first =>
    simp only [AuthSource.receiver.injEq] at hrole
    obtain ⟨rfl,-⟩ := hrole
    exact Or.inl ⟨column,index,rfl,firstColumn,first⟩
  | receiverSelect => cases hrole
  | selectStation => cases hrole
  | selectReset => cases hrole
  | selectReturn => cases hrole
  | selectDispatch => cases hrole
  | dispatch => cases hrole
  | dispatchOutgoing => cases hrole
  | outgoing => cases hrole

section State
variable {source : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}

/-- Every actual receiver occurrence of `c` descends from `c`'s HEAD: an
occurrence registered as `c`'s first Q6 tile, born no later, whose birth is
`c.head` and which lies at `c.headPosition` with the HEAD tile. -/
theorem receiver_head_root (ancestry : AuthenticatedAncestry raw)
    {child : history.NonseedOccurrence} {c : ReceiverContext code}
    {role : ReceiverRole hcode hseed c}
    (hreg : (ancestry.registration child).source = .receiver c role) :
    ∃ head : history.NonseedOccurrence,
      history.rank head ≤ history.rank child ∧
      FirstQ6Of c (ancestry.registration head).source ∧
      c.head = .birth (history.rank head) ∧
      (history.placement head).position = c.headPosition ∧
      (history.placement head).tile = AuthSource.receiverHeadTile c := by
  have hP : MaterialOf c (ancestry.registration child).source := ⟨role,hreg⟩
  obtain ⟨head,hle,hQ⟩ := exists_ancestor (materialOf_init c) (materialOf_edge c) ancestry child hP
  refine ⟨head,hle,hQ,?_⟩
  obtain ⟨column,index,hq,hcol,hidx⟩ := hQ
  have hroot := (ancestry.registration head).root_bound
  rw [hq] at hroot
  obtain ⟨⟨h',hh',-,hpos,htile⟩,hself⟩ := hroot
  have hselfeq : c.head = .birth (history.rank head) := hself hcol hidx
  have hrank : history.rank h' = history.rank head := by
    rw [hh'] at hselfeq
    injection hselfeq
  have heq : h' = head := rank_injective history hrank
  subst heq
  exact ⟨hselfeq,hpos,htile⟩

end State

/-- The HEAD site depends only on the receiver block and the side. -/
theorem headPosition_eq {c₁ c₂ : ReceiverContext code} (hr : c₁.receiver = c₂.receiver)
    (hs : c₁.side = c₂.side) : c₁.headPosition = c₂.headPosition := by
  unfold ReceiverContext.headPosition ReceiverContext.place
  rw [hr,hs]

/-- **Context identity.** In a finite actual history, receiver material of two
contexts with the same receiver block and side belongs to the same context. -/
theorem context_unique {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    {o₁ o₂ : (SourceHistory.finite placements run).NonseedOccurrence}
    {c₁ c₂ : ReceiverContext code} {r₁ : ReceiverRole hcode hseed c₁}
    {r₂ : ReceiverRole hcode hseed c₂}
    (h₁ : (ancestry.registration o₁).source = .receiver c₁ r₁)
    (h₂ : (ancestry.registration o₂).source = .receiver c₂ r₂)
    (hr : c₁.receiver = c₂.receiver) (hs : c₁.side = c₂.side) : c₁ = c₂ := by
  obtain ⟨a,-,⟨col₁,idx₁,ha,-⟩,-,hpa,-⟩ := receiver_head_root ancestry h₁
  obtain ⟨b,-,⟨col₂,idx₂,hb,-⟩,-,hpb,-⟩ := receiver_head_root ancestry h₂
  have hab : a = b := finite_occurrence_eq_of_position
    (hpa.trans ((headPosition_eq hr hs).trans hpb.symm))
  subst hab
  rw [ha] at hb
  simp only [AuthSource.receiver.injEq] at hb
  exact hb.1

#print axioms rank_injective
#print axioms finite_occurrence_eq_of_position
#print axioms materialOf_init
#print axioms materialOf_edge
#print axioms receiver_head_root
#print axioms headPosition_eq
#print axioms context_unique

end
end Tile.Construction.Progress.ReceiverIdentity
