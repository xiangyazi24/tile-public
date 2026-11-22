/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.OwnerStable
import Tile.Construction.Tower.DecorationReindex
import Tile.Construction.Tower.LineageTransport
import Tile.Construction.Tower.FrozenBirthContract

/-!
# One frozen finite birth: the constructive export of the corrected tower

Review the source analysis §2.2 (`FrozenFiniteBirth`, the export consumed by `relative_extension`)
and the source analysis §4 (the corrected tower).  Given a source certificate `c` whose history is
the finite run `ps`, and one actual attachment `p` after it, the appended finite history
`J = ps ++ [p]` carries records `raw, anc, mat` and a `SourceEmbedding c ⟨J, raw, anc, mat, _⟩`
with rank map `id` that copies every old source literally.

Construction (no re-choice of any old field; the new event's data are chosen once):
* every old record is copied to `J` literally: the raw parent atom (`atomT`, same reference,
  site, tile), the registration (`regT`: same source; choice and HEAD bindings move because
  `J`'s lookups extend those of `ps`), the represented-parent decoration (`decorationT`, the
  checked `Tile.Construction.Tower.DecorationReindex.decoration_reindex` at rank map `id`) and the
  entry material (`entryT`, same entry, recipes, writers and auxiliaries);
* the copied records form a corrected `Tower` of height `|ps|` on `J` (`oldLD`);
* the new event `ν` (rank `|ps|`) gets its positive parent from `positiveParentExists` and its
  registration with `LocalData` from the local step
  `Tile.Construction.Tower.BirthStep.localStep_of`, i.e. from the three step items
  `SourceRegistration`, `SenderCommitB`, `MaterialStep` (owner stability and the cross-owner
  decoration are proved);
* the ancestry and materials of `J` are the copies at old occurrences and the local-step data at
  `ν`; the embedding is field by field the identity relation.

`frozenFiniteBirth_of` states the exported proposition verbatim (the source analysis §2.2).
-/

set_option autoImplicit false

namespace Tile.Construction.Tower.FrozenBirth

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Tower.BirthChain
open Tile.Construction.Tower.BindingReindex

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

/-! ### Bindings along an extension of the event lookup -/

section Event
variable {seed : RawAssembly 3 (GluePort String)}
  {e e' : Nat → Option (Position 3 × TileType 3 (GluePort String))}
  (hm : ∀ n v, e n = some v → e' n = some v)
include hm

theorem historyBinding_mono {ref : EntryRef} {q : Position 3} {t : TileType 3 (GluePort String)}
    (h : HistoryBinding seed e ref q t) : HistoryBinding seed e' ref q t := by
  cases ref with
  | seed _ => exact h
  | birth n => exact hm n _ h

theorem outgoing_choiceBinding_mono {r : Occurrence} (h : r.ChoiceBinding seed e) :
    r.ChoiceBinding seed e' := by
  rcases r with ⟨ref0,par,src,fr,fe,nw,idx,ch,ce⟩
  cases ch with
  | none =>
    unfold Occurrence.ChoiceBinding
    cases src <;> trivial
  | some ref =>
    cases src <;> unfold Occurrence.ChoiceBinding at h ⊢ <;> try exact h.elim
    all_goals
      obtain ⟨i,hi,hmm,hb⟩ := h
      exact ⟨i,hi,hmm,historyBinding_mono hm hb⟩

theorem dispatch_choiceBinding_mono {r : Dispatch.Occurrence} (h : r.ChoiceBinding seed e) :
    r.ChoiceBinding seed e' := by
  rcases r with ⟨ref0,par,src,idx,ch,ce⟩
  cases ch with
  | none =>
    unfold Dispatch.Occurrence.ChoiceBinding
    cases src <;> trivial
  | some ref =>
    cases src <;> unfold Dispatch.Occurrence.ChoiceBinding at h ⊢ <;> try exact h.elim
    all_goals
      first
        | (obtain ⟨i,hi,hmm,hb⟩ := h
           exact ⟨i,hi,hmm,historyBinding_mono hm hb⟩)
        | (unfold Dispatch.CbpExit.choiceBinding at h ⊢
           obtain ⟨i,hi,hmm,hb⟩ := h
           exact ⟨i,hi,hmm,historyBinding_mono hm hb⟩)

theorem exit_choiceBinding_mono {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : Dispatch.CbpExit word side odd start) (frame : NativeFrame) {ref : EntryRef}
    (h : exit.choiceBinding frame ref seed e) : exit.choiceBinding frame ref seed e' := by
  unfold Dispatch.CbpExit.choiceBinding at h ⊢
  obtain ⟨i,hi,hmm,hb⟩ := h
  exact ⟨i,hi,hmm,historyBinding_mono hm hb⟩

end Event

/-! ### Literal copies of old records along a lookup extension -/

/-- A birth rank with an occurrence in the old history. -/
def LookGood {X : (simulator code hcode hseed).State} (O : SourceHistory code hcode hseed X)
    (n : ℕ) : Prop :=
  ∃ v, O.lookup n = some v

section Hist
variable {X Y : (simulator code hcode hseed).State}
  {O : SourceHistory code hcode hseed X} {J : SourceHistory code hcode hseed Y}
  (hmono : ∀ n v, O.lookup n = some v → J.lookup n = some v)

include hmono in
theorem hlook (n : ℕ) (hn : LookGood O n) : J.lookup (id n) = O.lookup n := by
  obtain ⟨v, hv⟩ := hn
  rw [hv]
  exact hmono n v hv

omit hmono in
theorem hlt (m n : ℕ) (_ : LookGood O m) (_ : LookGood O n) (h : m < n) : id m < id n := h

omit hmono in
theorem good_rank (x : O.NonseedOccurrence) : LookGood O (O.rank x) := ⟨_, O.lookup_rank x⟩

omit hmono in
theorem atom_good {x : O.NonseedOccurrence} (a : O.EarlierAtom x) :
    RefGood (LookGood O) a.ref := by
  obtain ⟨ref, q, t, hb, -⟩ := a
  cases ref with
  | seed _ => trivial
  | birth n => exact ⟨_, hb⟩

variable {x : O.NonseedOccurrence} {y : J.NonseedOccurrence} (hrank : J.rank y = O.rank x)

include hrank in
omit hmono in
theorem earlier_mono {ref : EntryRef} (h : O.Earlier ref x) : J.Earlier ref y := by
  cases ref with
  | seed _ => trivial
  | birth n =>
    change n < J.rank y
    rw [hrank]
    exact h

include hmono hrank in
/-- The old earlier atom, as an earlier atom of the copy. -/
def atomT (a : O.EarlierAtom x) : J.EarlierAtom y where
  ref := a.ref
  position := a.position
  tile := a.tile
  bound := historyBinding_mono hmono a.bound
  earlier := earlier_mono hrank a.earlier

include hmono hrank in
theorem choiceBound_mono {s : AuthSource code hcode hseed} (h : s.ChoiceBound O x) :
    s.ChoiceBound J y := by
  cases s with
  | receiver => trivial
  | selectStation role choice =>
    cases choice with
    | none => exact h
    | some ref =>
      obtain ⟨i, hi, hmm, hb, he⟩ := h
      refine ⟨i, hi, hmm, historyBinding_mono hmono hb, ?_⟩
      rcases he with he | he
      · exact Or.inl (earlier_mono hrank he)
      · exact Or.inr (by rw [he, hrank])
  | selectReturn role choice =>
    obtain ⟨hb, he⟩ := h
    exact ⟨exit_choiceBinding_mono hmono role.exit role.frame hb, earlier_mono hrank he⟩
  | dispatch role =>
    obtain ⟨href, hb, hc⟩ := h
    refine ⟨by rw [hrank]; exact href, dispatch_choiceBinding_mono hmono hb, ?_⟩
    intro ref hr
    rcases hc ref hr with he | he
    · exact Or.inl (earlier_mono hrank he)
    · exact Or.inr he
  | outgoing role =>
    obtain ⟨href, hb, hc⟩ := h
    refine ⟨by rw [hrank]; exact href, outgoing_choiceBinding_mono hmono hb, ?_⟩
    intro ref hr
    rcases hc ref hr with he | he
    · exact Or.inl (earlier_mono hrank he)
    · exact Or.inr he

include hmono hrank in
theorem rootBound_mono {s : AuthSource code hcode hseed} (h : s.RootBound O x) :
    s.RootBound J y := by
  cases s with
  | receiver context role =>
    obtain ⟨⟨head, hhead, hle, hpos, htile⟩, hq⟩ := h
    have hl := hmono _ _ (O.lookup_rank head)
    obtain ⟨z, hz, zpos, ztile⟩ := lookup_some J hl
    refine ⟨⟨z, by rw [hhead, hz], by rw [hz, hrank]; exact hle, by rw [zpos, hpos],
      by rw [ztile, htile]⟩, ?_⟩
    cases role with
    | q6 column index =>
      intro c0 i0
      rw [hq c0 i0, hrank]
    | _ => trivial
  | _ => trivial

include hmono hrank in
/-- The old registration, copied literally (same source). -/
def regT (r : AuthRegistration O x) (hplace : J.placement y = O.placement x) :
    AuthRegistration J y where
  source := r.source
  node_eq := by rw [r.node_eq, hplace]
  choice_bound := choiceBound_mono hmono hrank r.choice_bound
  root_bound := rootBound_mono hmono hrank r.root_bound

include hmono hrank in
/-- The old parent decoration, at the copy (rank map `id`). -/
def decorationT {po co : Position 2} (d : ParentDecoration O x po co) :
    ParentDecoration J y po co :=
  Tile.Construction.Tower.DecorationReindex.decoration_reindex (rk := id) (Good := LookGood O)
      (hlook hmono) hlt
    (good_rank x) hrank d (fun _ _ _ _ => atom_good _)

include hmono hrank in
theorem decorationT_rel {po co : Position 2} (d : ParentDecoration O x po co) :
    CertificateTransport.Decoration id d (decorationT hmono hrank d) :=
  Tile.Construction.Tower.DecorationReindex.decoration_reindex_rel (rk := id) (Good := LookGood O)
      (hlook hmono) hlt
    (good_rank x) hrank d (fun _ _ _ _ => atom_good _)

end Hist

/-- Owner-changing cast of a parent decoration. -/
def castDecoration {Y : (simulator code hcode hseed).State}
    {hist : SourceHistory code hcode hseed Y} {y : hist.NonseedOccurrence}
    {po po' co co' : Position 2} (hp : po = po') (hc : co = co')
    (d : ParentDecoration hist y po co) : ParentDecoration hist y po' co' :=
  hp ▸ hc ▸ d

theorem decoration_cast_rel {X Y : (simulator code hcode hseed).State}
    {old : SourceHistory code hcode hseed X} {hist : SourceHistory code hcode hseed Y}
    {x : old.NonseedOccurrence} {y : hist.NonseedOccurrence} {f : ℕ → ℕ}
    {qo qc po po' co co' : Position 2} (hp : po = po') (hc : co = co')
    (d0 : ParentDecoration old x qo qc) (d : ParentDecoration hist y po co)
    (rel : CertificateTransport.Decoration f d0 d) :
    CertificateTransport.Decoration f d0 (castDecoration hp hc d) := by
  subst hp
  subst hc
  exact rel

theorem forall₂_source_id (l : List (AuthSource code hcode hseed)) :
    List.Forall₂ (SourceTransport.Source id) l l := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih => exact List.Forall₂.cons (Tile.Construction.Tower.LineageTransport.source_id a) ih

/-! ### The appended finite history -/

section Prefix
variable {G : (simulator code hcode hseed).State} {ps : List (simulator code hcode hseed).Placement}
  (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState ps G)
  (p : (simulator code hcode hseed).Placement)
  (enabled : (simulator code hcode hseed).CanAttach G p.position p.tile)

/-- The old finite history. -/
abbrev oldH : SourceHistory code hcode hseed G := .finite ps run

/-- The appended history `ps ++ [p]`. -/
abbrev newH : SourceHistory code hcode hseed
    ((simulator code hcode hseed).attachState G p.position p.tile enabled) :=
  .finite (ps ++ [p]) (System.PlacementRun.snoc (simulator code hcode hseed) run
    (placement := p) enabled rfl)

theorem lookup_old_lt {n : ℕ} {v : Position 3 × TileType 3 (GluePort String)}
    (h : (oldH run).lookup n = some v) : n < ps.length := by
  change ps[n]?.map (fun pl => (pl.position, pl.tile)) = some v at h
  by_contra hcon
  rw [List.getElem?_eq_none (Nat.le_of_not_lt hcon)] at h
  cases h

theorem hmonoP (n : ℕ) (v : Position 3 × TileType 3 (GluePort String))
    (h : (oldH run).lookup n = some v) : (newH run p enabled).lookup n = some v := by
  have hn := lookup_old_lt run h
  change (ps ++ [p])[n]?.map (fun pl => (pl.position, pl.tile)) = some v
  change ps[n]?.map (fun pl => (pl.position, pl.tile)) = some v at h
  rw [List.getElem?_append_left hn]
  exact h

/-- The copy of an old occurrence. -/
def ι (x : (oldH run).NonseedOccurrence) : (newH run p enabled).NonseedOccurrence :=
  (⟨(x : Fin ps.length).val, by simp; omega⟩ : Fin (ps ++ [p]).length)

/-- The old occurrence of a new occurrence of rank `< |ps|`. -/
def oldOf (y : (newH run p enabled).NonseedOccurrence)
    (h : (y : Fin (ps ++ [p]).length).val < ps.length) :
    (oldH run).NonseedOccurrence :=
  (⟨(y : Fin (ps ++ [p]).length).val, h⟩ : Fin ps.length)

/-- The new event, at rank `|ps|`. -/
def ν : (newH run p enabled).NonseedOccurrence :=
  (⟨ps.length, by simp⟩ : Fin (ps ++ [p]).length)

theorem rank_ν : (newH run p enabled).rank (ν run p enabled) = ps.length := by
  simp only [SourceHistory.rank, ν]

theorem placement_old (y : (newH run p enabled).NonseedOccurrence)
    (h : (y : Fin (ps ++ [p]).length).val < ps.length) :
    (newH run p enabled).placement y = (oldH run).placement (oldOf run p enabled y h) := by
  change (ps ++ [p]).get y = ps.get ⟨(y : Fin (ps ++ [p]).length).val, h⟩
  simp only [List.get_eq_getElem]
  exact List.getElem_append_left h

theorem eq_ν (y : (newH run p enabled).NonseedOccurrence)
    (h : ¬ (y : Fin (ps ++ [p]).length).val < ps.length) : ν run p enabled = y := by
  have hy := (y : Fin (ps ++ [p]).length).isLt
  simp only [List.length_append, List.length_singleton] at hy
  exact Fin.ext (by change ps.length = _; omega)

/-! ### The records on the appended history -/

variable {run p enabled} (raw0 : RawSkeleton (oldH run)) (anc0 : AuthenticatedAncestry raw0)
  (mat0 : AuthenticatedMaterials anc0)

/-- The copied raw parent of an old occurrence. -/
def oldParent (y : (newH run p enabled).NonseedOccurrence)
    (h : (y : Fin (ps ++ [p]).length).val < ps.length) : (newH run p enabled).PositiveParent y where
  atom := atomT (hmonoP run p enabled) (y := y) (x := oldOf run p enabled y h) rfl
    (raw0.parent (oldOf run p enabled y h)).atom
  direction := (raw0.parent (oldOf run p enabled y h)).direction
  adjacent := by
    rw [placement_old run p enabled y h]
    exact (raw0.parent (oldOf run p enabled y h)).adjacent
  positive := by
    rw [placement_old run p enabled y h]
    exact (raw0.parent (oldOf run p enabled y h)).positive

/-- The raw skeleton of the appended history: old aliases and parents copied, the new
event's chosen once. -/
def rawJ : RawSkeleton (newH run p enabled) where
  sourceAlias y :=
    if h : (y : Fin (ps ++ [p]).length).val < ps.length then
      ⟨(raw0.sourceAlias (oldOf run p enabled y h)).val, by
        rw [(raw0.sourceAlias (oldOf run p enabled y h)).property, placement_old run p enabled y h]⟩
    else sourceAliasOf (newH run p enabled) y
  parent y :=
    if h : (y : Fin (ps ++ [p]).length).val < ps.length then oldParent raw0 y h
    else Classical.choice (Tile.Construction.Tower.PositiveParent.positiveParentExists _
        (newH run p enabled) y)

theorem rawJ_parent_old (y : (newH run p enabled).NonseedOccurrence)
    (h : (y : Fin (ps ++ [p]).length).val < ps.length) :
    (rawJ raw0).parent y = oldParent raw0 y h := by
  unfold rawJ
  simp only [dif_pos h]

theorem rawJ_alias_old (y : (newH run p enabled).NonseedOccurrence)
    (h : (y : Fin (ps ++ [p]).length).val < ps.length) :
    ((rawJ raw0).sourceAlias y).val = (raw0.sourceAlias (oldOf run p enabled y h)).val := by
  unfold rawJ
  simp only [dif_pos h]

variable {raw0}

/-- The copied registration of an old occurrence. -/
def oldReg (y : (newH run p enabled).NonseedOccurrence)
    (h : (y : Fin (ps ++ [p]).length).val < ps.length) : AuthRegistration (newH run p enabled) y :=
  regT (hmonoP run p enabled) (y := y) (x := oldOf run p enabled y h) rfl
    (anc0.registration (oldOf run p enabled y h)) (placement_old run p enabled y h)

theorem oldReg_source (y : (newH run p enabled).NonseedOccurrence)
    (h : (y : Fin (ps ++ [p]).length).val < ps.length) :
    (oldReg anc0 y h).source = (anc0.registration (oldOf run p enabled y h)).source := rfl

/-- The source of a copied prior lookup. -/
theorem atLE_old_source (y : (newH run p enabled).NonseedOccurrence)
    (h : (y : Fin (ps ++ [p]).length).val < ps.length) (a : (newH run p enabled).NonseedOccurrence)
    (ha : (newH run p enabled).rank a ≤ (newH run p enabled).rank y) :
    (atLE (fun c' (h' : (newH run p enabled).rank c' < (newH run p enabled).rank y) =>
        oldReg anc0 c' (lt_trans h' h)) (oldReg anc0 y h) a ha).source =
      (anc0.registration (oldOf run p enabled a (lt_of_le_of_lt ha h))).source := by
  unfold atLE
  split_ifs with hlt'
  · rfl
  · have e : a = y := rank_injective (le_antisymm ha (not_lt.mp hlt'))
    subst e
    rfl

include mat0 in
/-- **The copied records satisfy the corrected local data.** -/
theorem oldLD (y : (newH run p enabled).NonseedOccurrence)
    (h : (y : Fin (ps ++ [p]).length).val < ps.length) :
    LocalData (rawJ raw0) y
      (fun c' (h' : (newH run p enabled).rank c' < (newH run p enabled).rank y) =>
        oldReg anc0 c' (lt_trans h' h)) (oldReg anc0 y h) := by
  have hpar := rawJ_parent_old raw0 y h
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- prior root binding
    intro d hd
    obtain ⟨sel, term, role, final, lc, h1, h2, h3, h4, h5, rest⟩ :=
      anc0.selected_root (oldOf run p enabled y h) d hd
    have hs : (newH run p enabled).rank (ι run p enabled sel) < (newH run p enabled).rank y := by
      rw [h1] at h2; exact h2
    exact ⟨ι run p enabled sel, ι run p enabled term, role, final, lc, hs, h3, h1, h4, h5, rest⟩
  · -- declared parent
    rw [hpar]
    exact anc0.declared_parent (oldOf run p enabled y h)
  · -- seed parent: Initial
    intro a ha
    rw [hpar] at ha ⊢
    rcases anc0.source_edge (oldOf run p enabled y h) with hi | ⟨q, hq, -⟩
    · exact hi
    · change (raw0.parent (oldOf run p enabled y h)).atom.ref = _ at ha
      rw [hq] at ha; cases ha
  · -- birth parent: the copied source edge
    intro m hm
    rw [hpar] at hm
    change (raw0.parent (oldOf run p enabled y h)).atom.ref = _ at hm
    rcases anc0.source_edge (oldOf run p enabled y h) with hi | ⟨q, hq, hedge⟩
    · exfalso
      generalize (raw0.parent (oldOf run p enabled y h)).atom.ref = r at hi hm
      subst hm
      revert hi
      generalize (anc0.registration (oldOf run p enabled y h)).source = s
      intro hi
      cases s with
      | receiver context role =>
        cases role with
        | q6 c i =>
          obtain ⟨_, _, _, _, _, hgate, hpg, -⟩ := hi
          rw [hgate] at hpg; cases hpg
        | _ => exact hi.elim
      | _ => exact hi.elim
    · have hlt' : (newH run p enabled).rank (ι run p enabled q) < (newH run p enabled).rank y := by
        have he := (raw0.parent (oldOf run p enabled y h)).atom.earlier
        rw [hq] at he; exact he
      refine ⟨ι run p enabled q, hlt', ?_, hedge⟩
      rw [hq] at hm
      exact (Tile.Construction.Passes.Out.OutgoingSource.EntryRef.birth.inj hm)
  · -- parent decoration
    intro q hq href
    rw [hpar] at href
    change (raw0.parent (oldOf run p enabled y h)).atom.ref =
      .birth ((oldH run).rank (oldOf run p enabled q (lt_trans hq h))) at href
    exact ⟨decorationT (hmonoP run p enabled) (y := y) rfl
      (anc0.represented_parent (oldOf run p enabled y h) (oldOf run p enabled q (lt_trans hq h))
          href)⟩
  · -- prior-relative material
    intro target ht
    let m := mat0.material (oldOf run p enabled y h) target ht
    exact ⟨{
      entry := ι run p enabled m.entry
      at_or_before := m.at_or_before
      sameStage := (congrArg stage (atLE_old_source anc0 y h (ι run p enabled m.entry)
        m.at_or_before)).trans m.sameStage
      first := (congrArg IsEntry (atLE_old_source anc0 y h (ι run p enabled m.entry)
        m.at_or_before)).mpr m.first
      recipe := m.recipe
      realized := fun i =>
        { writer := fun s hs =>
            let r := (m.realized i).writer s hs
            { occurrence := ι run p enabled r.occurrence
              earlier := r.earlier
              source_eq := r.source_eq
              decoration := decorationT (hmonoP run p enabled) (y := ι run p enabled m.entry) rfl
                r.decoration }
          auxiliary := fun s hs =>
            let r := (m.realized i).auxiliary s hs
            { occurrence := ι run p enabled r.occurrence
              earlier := r.earlier
              source_eq := r.source_eq
              decoration := decorationT (hmonoP run p enabled) (y := ι run p enabled m.entry) rfl
                r.decoration } } }⟩

/-- The tower of the copied records, of height `|ps|`. -/
def oldTower : Tower (rawJ (p := p) (enabled := enabled) raw0) ps.length :=
  ⟨fun c' h' => oldReg anc0 c' h', fun c' h' => oldLD anc0 mat0 c' h'⟩

/-! ### The new event, chosen once by the local step -/

variable (hreg : Tile.Construction.Tower.BirthStep.SourceRegistration code hcode hseed)
  (hsender : Tile.Construction.Tower.BirthStep.SenderCommitB code hcode hseed)
  (hmat : Tile.Construction.Tower.BirthStep.MaterialStep code hcode hseed)

include hreg hsender hmat in
theorem newStep : ∃ reg : AuthRegistration (newH run p enabled) (ν run p enabled),
    LocalData (rawJ raw0) (ν run p enabled)
      (fun c' h' => (oldTower (p := p) (enabled := enabled) anc0 mat0).1 c'
        (rank_ν run p enabled ▸ h')) reg :=
  Tile.Construction.Tower.BirthStep.localStep_of hreg
      Tile.Construction.Tower.OwnerStable.ownerStable
    (Tile.Construction.Tower.BirthStep.crossOwnerDecoration_of_sender hsender) hmat
        (newH run p enabled) (rawJ raw0)
    ps.length (oldTower anc0 mat0) (ν run p enabled) (rank_ν run p enabled)

/-- The registration of the new event. -/
def newReg : AuthRegistration (newH run p enabled) (ν run p enabled) :=
  Classical.choose (newStep anc0 mat0 hreg hsender hmat)

/-- The registrations of the appended history: copies, and the new event's. -/
def regJ (y : (newH run p enabled).NonseedOccurrence) : AuthRegistration (newH run p enabled) y :=
  if h : (y : Fin (ps ++ [p]).length).val < ps.length then oldReg anc0 y h
  else eq_ν run p enabled y h ▸ newReg anc0 mat0 hreg hsender hmat

theorem regJ_old (y : (newH run p enabled).NonseedOccurrence)
    (h : (y : Fin (ps ++ [p]).length).val < ps.length) :
    regJ anc0 mat0 hreg hsender hmat y = oldReg anc0 y h := by
  unfold regJ
  rw [dif_pos h]

theorem regJ_iota (x : (oldH run).NonseedOccurrence) :
    (regJ anc0 mat0 hreg hsender hmat (ι run p enabled x)).source =
      (anc0.registration x).source := by
  rw [regJ_old anc0 mat0 hreg hsender hmat (ι run p enabled x) (x : Fin ps.length).isLt]
  rfl

theorem regJ_ν : regJ anc0 mat0 hreg hsender hmat (ν run p enabled) =
    newReg anc0 mat0 hreg hsender hmat := by
  unfold regJ
  rw [dif_neg (show ¬ ((ν run p enabled : Fin (ps ++ [p]).length).val < ps.length) from
    lt_irrefl _)]

/-- **Local data at every occurrence of the appended history.** -/
theorem hLD (y : (newH run p enabled).NonseedOccurrence) :
    LocalData (rawJ raw0) y (fun a _ => regJ anc0 mat0 hreg hsender hmat a)
      (regJ anc0 mat0 hreg hsender hmat y) := by
  by_cases h : (y : Fin (ps ++ [p]).length).val < ps.length
  · have e : (fun (a : (newH run p enabled).NonseedOccurrence)
          (_ : (newH run p enabled).rank a < (newH run p enabled).rank y) =>
          regJ anc0 mat0 hreg hsender hmat a) =
        fun a ha => oldReg anc0 a (lt_trans ha h) := by
      funext a ha
      exact regJ_old anc0 mat0 hreg hsender hmat a (lt_trans ha h)
    rw [e, regJ_old anc0 mat0 hreg hsender hmat y h]
    exact oldLD anc0 mat0 y h
  · obtain rfl := eq_ν run p enabled y h
    have e : (fun (a : (newH run p enabled).NonseedOccurrence)
          (_ : (newH run p enabled).rank a < (newH run p enabled).rank (ν run p enabled)) =>
          regJ anc0 mat0 hreg hsender hmat a) =
        fun c' h' => (oldTower (p := p) (enabled := enabled) anc0 mat0).1 c'
          (rank_ν run p enabled ▸ h') := by
      funext a ha
      exact regJ_old anc0 mat0 hreg hsender hmat a ha
    rw [e, regJ_ν]
    exact Classical.choose_spec (newStep anc0 mat0 hreg hsender hmat)

/-- The parent decorations: the copied old decoration, or the new event's, chosen once. -/
def repJ (y q : (newH run p enabled).NonseedOccurrence)
    (hq : ((rawJ raw0).parent y).atom.ref = .birth ((newH run p enabled).rank q)) :
    ParentDecoration (newH run p enabled) y
      (regJ anc0 mat0 hreg hsender hmat q).source.owner
      (regJ anc0 mat0 hreg hsender hmat y).source.owner :=
  have hlt' : (newH run p enabled).rank q < (newH run p enabled).rank y := by
    have he := ((rawJ raw0).parent y).atom.earlier
    rw [hq] at he
    exact he
  if h : (y : Fin (ps ++ [p]).length).val < ps.length then
    have hqo : (q : Fin (ps ++ [p]).length).val < ps.length := lt_trans hlt' h
    have href : (raw0.parent (oldOf run p enabled y h)).atom.ref =
        .birth ((oldH run).rank (oldOf run p enabled q hqo)) := by
      have := hq
      rw [rawJ_parent_old raw0 y h] at this
      exact this
    castDecoration (by rw [regJ_old anc0 mat0 hreg hsender hmat q hqo]; rfl)
      (by rw [regJ_old anc0 mat0 hreg hsender hmat y h]; rfl)
      (decorationT (hmonoP run p enabled) (y := y) rfl
        (anc0.represented_parent (oldOf run p enabled y h) (oldOf run p enabled q hqo) href))
  else Classical.choice ((hLD anc0 mat0 hreg hsender hmat y).2.2.1 q hlt' hq)

/-- The ancestry of the appended history. -/
def ancJ : AuthenticatedAncestry (rawJ (p := p) (enabled := enabled) raw0) where
  registration := regJ anc0 mat0 hreg hsender hmat
  selected_root y d hd :=
    selectedRootBinding_of_prior ((hLD anc0 mat0 hreg hsender hmat y).1 d hd) ⟨fun _ _ => rfl, rfl⟩
  declared_parent y := (hLD anc0 mat0 hreg hsender hmat y).2.1.1
  source_edge y := by
    obtain ⟨-, hseedE, hbirth⟩ := (hLD anc0 mat0 hreg hsender hmat y).2.1
    cases href : ((rawJ raw0).parent y).atom.ref with
    | seed a =>
      have hi := hseedE a href
      rw [href] at hi
      exact Or.inl hi
    | birth m =>
      obtain ⟨parent, hp, hm, hedge⟩ := hbirth m href
      exact Or.inr ⟨parent, by rw [hm], hedge⟩
  represented_parent y q hq := repJ anc0 mat0 hreg hsender hmat y q hq

/-- A registered earlier writer, at its copy. -/
def regEarlierT {e : (oldH run).NonseedOccurrence} {own own' : Position 2}
    {s : AuthSource code hcode hseed} (r : RegisteredEarlier anc0 e own s) (ho : own = own') :
    RegisteredEarlier (ancJ anc0 mat0 hreg hsender hmat) (ι run p enabled e) own' s where
  occurrence := ι run p enabled r.occurrence
  source_eq := (regJ_iota anc0 mat0 hreg hsender hmat r.occurrence).trans r.source_eq
  earlier := r.earlier
  decoration := castDecoration rfl ho
    (decorationT (hmonoP run p enabled) (y := ι run p enabled e) rfl r.decoration)

/-- An old entry material, at the copy. -/
def entryT (y : (newH run p enabled).NonseedOccurrence)
    (h : (y : Fin (ps ++ [p]).length).val < ps.length) {T : Stage code}
    (m : EntryMaterial anc0 (oldOf run p enabled y h) T) :
    EntryMaterial (ancJ anc0 mat0 hreg hsender hmat) y T where
  entry := ι run p enabled m.entry
  sameStage := (congrArg stage (regJ_iota anc0 mat0 hreg hsender hmat m.entry)).trans m.sameStage
  first := (congrArg IsEntry (regJ_iota anc0 mat0 hreg hsender hmat m.entry)).mpr m.first
  at_or_before := m.at_or_before
  recipe := m.recipe
  realized i :=
    have ho : (anc0.registration (oldOf run p enabled y h)).source.owner =
        ((ancJ anc0 mat0 hreg hsender hmat).registration y).source.owner := by
      change _ = (regJ anc0 mat0 hreg hsender hmat y).source.owner
      rw [regJ_old anc0 mat0 hreg hsender hmat y h]; rfl
    { writer := fun s hs => regEarlierT anc0 mat0 hreg hsender hmat ((m.realized i).writer s hs) ho
      auxiliary := fun s hs =>
        regEarlierT anc0 mat0 hreg hsender hmat ((m.realized i).auxiliary s hs) ho }

/-- The materials of the appended history. -/
def matMaterial (y : (newH run p enabled).NonseedOccurrence) (T : Stage code)
    (hT : stage ((ancJ anc0 mat0 hreg hsender hmat).registration y).source = some T) :
    EntryMaterial (ancJ anc0 mat0 hreg hsender hmat) y T :=
  if h : (y : Fin (ps ++ [p]).length).val < ps.length then
    entryT anc0 mat0 hreg hsender hmat y h (mat0.material (oldOf run p enabled y h) T (by
      change stage (regJ anc0 mat0 hreg hsender hmat y).source = some T at hT
      rw [regJ_old anc0 mat0 hreg hsender hmat y h] at hT
      exact hT))
  else material_to_total (ancestry := ancJ anc0 mat0 hreg hsender hmat) ⟨fun _ _ => rfl, rfl⟩
    (Classical.choice ((hLD anc0 mat0 hreg hsender hmat y).2.2.2 T hT))

def matJ : AuthenticatedMaterials (ancJ (p := p) (enabled := enabled) anc0 mat0 hreg hsender hmat)
    where
  material := matMaterial anc0 mat0 hreg hsender hmat

/-! ### The embedding -/

theorem registered_rel {e : (oldH run).NonseedOccurrence} {own own' : Position 2}
    {s : AuthSource code hcode hseed} (r : RegisteredEarlier anc0 e own s) (ho : own = own') :
    CertificateTransport.Registered id (ι run p enabled) r
      (regEarlierT anc0 mat0 hreg hsender hmat r ho) :=
  ⟨rfl, Tile.Construction.Tower.LineageTransport.source_id s,
    decoration_cast_rel rfl ho _ _ (decorationT_rel (hmonoP run p enabled) rfl r.decoration)⟩

omit hreg hsender hmat in
theorem realized_rel_same {e : (oldH run).NonseedOccurrence}
    {e' : (newH run p enabled).NonseedOccurrence} {own own' : Position 2} {T : Stage code}
    {need : Need} {r : Recipe code hcode hseed T need}
        {anc' : AuthenticatedAncestry (rawJ (p := p) (enabled := enabled) raw0)}
    (before : Realized anc0 e own r) (after : Realized anc' e' own' r)
    (hw : ∀ s (hs : r.writer = some s) s' (hs' : r.writer = some s'),
      CertificateTransport.Registered id (ι run p enabled) (before.writer s hs)
          (after.writer s' hs'))
    (ha : ∀ s (hs : s ∈ r.auxiliary), ∃ (s' : AuthSource code hcode hseed) (hs' : s' ∈ r.auxiliary),
      CertificateTransport.Registered id (ι run p enabled) (before.auxiliary s hs)
        (after.auxiliary s' hs')) :
    CertificateTransport.Realized id (ι run p enabled) before after := by
  refine ⟨?_, forall₂_source_id _, hw, ha⟩
  cases r.writer with
  | none => trivial
  | some s => exact Tile.Construction.Tower.LineageTransport.source_id s

theorem material_rel (x : (oldH run).NonseedOccurrence) (T : Stage code)
    (oldStage : stage (anc0.registration x).source = some T)
    (newStage : stage ((ancJ anc0 mat0 hreg hsender hmat).registration
      (ι run p enabled x)).source = some T) :
    CertificateTransport.Material id (ι run p enabled) (mat0.material x T oldStage)
      (matMaterial anc0 mat0 hreg hsender hmat (ι run p enabled x) T newStage) := by
  unfold matMaterial
  rw [dif_pos (show ((ι run p enabled x : Fin (ps ++ [p]).length).val < ps.length) from
    (x : Fin ps.length).isLt)]
  refine ⟨rfl, rfl, ?_⟩
  intro oi ni heq
  obtain rfl : ni = oi := Fin.ext heq
  refine realized_rel_same anc0 _ _ ?_ ?_
  · intro oldSource oldWriter newSource newWriter
    obtain rfl : oldSource = newSource := Option.some.inj (oldWriter.symm.trans newWriter)
    exact registered_rel anc0 mat0 hreg hsender hmat _ _
  · intro oldSource oldMember
    exact ⟨oldSource, oldMember, registered_rel anc0 mat0 hreg hsender hmat _ _⟩

variable (roots0 : DecoderRootOwnership (oldH run) anc0.registration)
  (clean : CleanAndRootOwnership code hcode hseed)

/-- **The embedding of the given certificate into the appended one.** -/
def emb : SourceEmbedding (⟨oldH run, raw0, anc0, mat0, roots0⟩ :
    SourceCertificate code hcode hseed G)
    (Tile.Construction.Tower.FrozenBirthContract.packSource clean (newH run p enabled) (rawJ raw0)
      (ancJ anc0 mat0 hreg hsender hmat) (matJ anc0 mat0 hreg hsender hmat)) where
  history := ⟨id, fun n q t h => hmonoP run p enabled n (q, t) h⟩
  occurrence := ι run p enabled
  rank_eq _ := rfl
  node_eq x := placement_old run p enabled (ι run p enabled x) (x : Fin ps.length).isLt
  alias_eq x := rawJ_alias_old raw0 (ι run p enabled x) (x : Fin ps.length).isLt
  source x := by
    change SourceTransport.Source id _ (regJ anc0 mat0 hreg hsender hmat (ι run p enabled x)).source
    rw [regJ_iota]
    exact Tile.Construction.Tower.LineageTransport.source_id _
  parent x := by
    change CertificateTransport.Atom id _ ((rawJ raw0).parent (ι run p enabled x)).atom
    rw [rawJ_parent_old raw0 (ι run p enabled x) (x : Fin ps.length).isLt]
    exact ⟨(EntryRef.reindex_id _).symm, rfl, rfl⟩
  direction x := by
    change ((rawJ raw0).parent (ι run p enabled x)).direction = _
    rw [rawJ_parent_old raw0 (ι run p enabled x) (x : Fin ps.length).isLt]
    rfl
  parent_occurrence x q hq := by
    change ((rawJ raw0).parent (ι run p enabled x)).atom.ref = _
    rw [rawJ_parent_old raw0 (ι run p enabled x) (x : Fin ps.length).isLt]
    exact hq
  parent_decoration x q oldP newP := by
    change CertificateTransport.Decoration id _
      (repJ anc0 mat0 hreg hsender hmat (ι run p enabled x) (ι run p enabled q) newP)
    unfold repJ
    rw [dif_pos (show ((ι run p enabled x : Fin (ps ++ [p]).length).val < ps.length) from
      (x : Fin ps.length).isLt)]
    exact decoration_cast_rel _ _ _ _ (decorationT_rel (hmonoP run p enabled) rfl _)
  material x T oldStage :=
    have ns : stage ((ancJ (p := p) (enabled := enabled) anc0 mat0 hreg hsender hmat).registration
        (ι run p enabled x)).source = some T :=
      (congrArg stage (regJ_iota (p := p) (enabled := enabled) anc0 mat0 hreg hsender hmat x)).trans
        oldStage
    ⟨T, ns, material_rel anc0 mat0 hreg hsender hmat x T oldStage ns⟩

end Prefix

/-- **FrozenFiniteBirth from the corrected tower** (the source analysis §2.2, the exact contract
`Tile.Construction.Tower.FrozenBirthContract.FrozenFiniteBirth`): from the three step items of the
corrected tower — `SourceRegistration`, the setting-B sender Commit `SenderCommitB`, and the
prior-relative `MaterialStep`. -/
theorem frozenFiniteBirth_of (hreg : Tile.Construction.Tower.BirthStep.SourceRegistration code hcode
    hseed)
    (hsender : Tile.Construction.Tower.BirthStep.SenderCommitB code hcode hseed)
    (hmat : Tile.Construction.Tower.BirthStep.MaterialStep code hcode hseed)
    (clean : CleanAndRootOwnership code hcode hseed) :
    Tile.Construction.Tower.FrozenBirthContract.FrozenFiniteBirth code hcode hseed clean := by
  intro G c ps run heq p enabled
  obtain ⟨H, raw0, anc0, mat0, roots0⟩ := c
  change H = _ at heq
  subst heq
  refine ⟨rawJ raw0, ancJ (p := p) (enabled := enabled) anc0 mat0 hreg hsender hmat,
    matJ (p := p) (enabled := enabled) anc0 mat0 hreg hsender hmat,
    emb (p := p) (enabled := enabled) anc0 mat0 hreg hsender hmat roots0 clean, ?_, ?_⟩
  · rfl
  · intro x
    exact regJ_iota (p := p) (enabled := enabled) anc0 mat0 hreg hsender hmat x

#print axioms oldLD
#print axioms oldTower
#print axioms emb
#print axioms frozenFiniteBirth_of

end

end Tile.Construction.Tower.FrozenBirth
