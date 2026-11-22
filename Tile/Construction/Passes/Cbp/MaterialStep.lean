/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.Ancestry
import Tile.Construction.Dispatch.Anchor
import Tile.Construction.Tower.AdvanceCommit
import Tile.Construction.Tower.FrozenBirth

/-!
# The prior-relative material step

Review the source analysis §6.3 (`MaterialStep'`) and the source analysis §4.
`Tile.Construction.Tower.BirthStep.MaterialStep` asks, for a candidate registration `reg` of the
next occurrence `c` of a corrected tower (with `EdgeData` and the prior SELECT root binding), a
`MaterialPrior` at every stage of `reg.source`.

* **Decorations** (`earlierPrior_of_seen`): every recipe writer and auxiliary is stage-local or
  outgoing (`recipe_sources`, from the recipe constructor fields), so its decoration is `.same`
  or the advanced Commit of the proved setting-B sender output
  (`Tile.Construction.Tower.Ancestry.senderCommitB`,
  `Tile.Construction.Tower.AdvanceCommit.advanceCommit`).
* **Entries** (`material_at_entry`): at a stage entry the material is built from a
  `SourceCover` of every need (an actual `Recipe` with every named source registered earlier).
* **Non-entries** (`materialPrior_mono`, `nonentry_stage`): the material of the actual raw
  parent is reused unchanged.  Along every source edge a non-entry child has the stage of its
  parent (`stage_step`): same-list edges keep the stage data, every cross-stage edge enters at an
  entry (column/index `0`).  The only static exception is an outgoing handoff, where the child's
  piece is fixed only by its run context; that it is the context's entry is `HandoffEntry`.

Remaining (named, no proof asserted here): `EntryRecipeCover` (the fibre classification of the
entry needs: actual recipes with earlier registered writers) and `HandoffEntry` (static handoff
geometry).  `materialStep_of` proves `MaterialStep` from exactly these two.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.MaterialStep

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Prefix.DecoderWitness
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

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

/-! ### Owners of stages and recipe sources -/

/-- The owner block of a stage. -/
def stageOwner : Stage code → Position 2
  | .receiver context _ => context.receiver
  | .select data => data.word.sender
  | .dispatch root _ => root.word.sender
  | .outgoing context _ => context.word.sender

/-- A source is stage-local (owner `owner`) or outgoing. -/
def LocalOrOutgoing (owner : Position 2) (s : AuthSource code hcode hseed) : Prop :=
  s.owner = owner ∨ ∃ o : Tile.Construction.Passes.Out.OutgoingSource.Occurrence, s = .outgoing o

theorem owner_of_stage {s : AuthSource code hcode hseed} {target : Stage code}
    (h : stage s = some target) : s.owner = stageOwner target := by
  cases s with
  | receiver context role =>
    cases role <;> simp only [stage, reduceCtorEq] at h <;> cases h <;> rfl
  | selectStation role choice => cases h; rfl
  | selectReturn role choice => cases h; rfl
  | dispatch role =>
    show role.owner = _
    rw [Tile.Construction.Dispatch.Anchor.owner_eq]
    simp only [stage] at h
    revert h
    generalize role.source = src
    cases src <;> intro h <;> cases h <;> rfl
  | outgoing role => cases h; rfl

theorem selector_owner {final : SelectReturnRole} {s : AuthSource code hcode hseed}
    (h : SelectorWriter final s) : s.owner = final.word.sender := by
  cases s with
  | selectStation role choice =>
      exact congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.sender h.1
  | selectReturn role choice =>
      exact congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.sender h.1
  | _ => exact (h : False).elim

theorem precedes_root {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    {phase : DispatchPhase root}
        {s : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece}
    (h : DispatchPrecedes root phase s) : s.root = root := by
  cases phase <;> cases s <;>
    first
    | exact (h : False).elim
    | exact h.1

theorem fanWriter_root {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    {s : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece} (h : FanWriter root s) :
        s.root = root := by
  cases s <;>
    first
    | exact (h : False).elim
    | exact h

/-- Every writer and every auxiliary of a recipe is stage-local or outgoing. -/
theorem recipe_sources {target : Stage code} {need : Need}
    (r : Recipe code hcode hseed target need) :
    (∀ s, r.writer = some s → LocalOrOutgoing (stageOwner target) s) ∧
    (∀ s ∈ r.auxiliary, LocalOrOutgoing (stageOwner target) s) := by
  cases r with
  | receiver context phase need writer allowed site =>
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · cases hs; exact Or.inl rfl
    · simp [Recipe.auxiliary] at hs
  | selectReceiver context data need writer allowed word side parity frame site =>
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · cases hs
      left
      show context.receiver = data.word.sender
      rw [word]
      rfl
    · simp [Recipe.auxiliary] at hs
  | incoming context phase need allowed gate writer target last gateRef sameSource frame site =>
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · cases hs; exact Or.inr ⟨writer, rfl⟩
    · simp only [Recipe.auxiliary, List.mem_singleton] at hs
      subst hs
      exact Or.inr ⟨gate, rfl⟩
  | seed context phase need allowed anchor word receiver side frame gate tile present =>
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · cases hs
    · simp [Recipe.auxiliary] at hs
  | dispatchPrevious root phase need writer previous site =>
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · cases hs
      left
      show writer.owner = root.word.sender
      rw [Tile.Construction.Dispatch.Anchor.owner_eq, precedes_root previous]
    · simp [Recipe.auxiliary] at hs
  | selectPhaseZero root phase need zero final choice writer allowed word owner side parity
      frame body last site =>
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · cases hs
      exact Or.inl ((selector_owner allowed).trans owner)
    · simp only [Recipe.auxiliary, List.mem_singleton] at hs
      subst hs
      exact Or.inl owner
  | fanOutgoing context frame need gate writer root live bay source word kind nativeFrame
      allowed site =>
    have hc : context.word.sender = root.word.sender := by rw [word]; rfl
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · cases hs
      left
      show writer.owner = context.word.sender
      rw [Tile.Construction.Dispatch.Anchor.owner_eq, fanWriter_root allowed, hc]
    · simp only [Recipe.auxiliary, List.mem_singleton] at hs
      subst hs
      left
      show gate.owner = context.word.sender
      rw [Tile.Construction.Dispatch.Anchor.owner_eq, source, hc]
      rfl
  | outgoing context frame need gate writer target last sameSource sameFrame site =>
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · cases hs; exact Or.inr ⟨writer, rfl⟩
    · simp only [Recipe.auxiliary, List.mem_singleton] at hs
      subst hs
      exact Or.inr ⟨gate, rfl⟩
  | delayFinal context frame need gate writer run deposit source target last allowed writerFrame
      site =>
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · cases hs; exact Or.inr ⟨writer, rfl⟩
    · simp only [Recipe.auxiliary, List.mem_singleton] at hs
      subst hs
      exact Or.inr ⟨gate, rfl⟩

/-! ### Stage stability along source edges -/

/-- The dispatch stage of a piece (the `stage` match of a dispatch source). -/
def dStage : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece → Stage code
  | .cbpStation root phase _ _ | .cbpExtra root phase _ _ | .cbpReturn root phase _ _ =>
      .dispatch root (.cbp phase)
  | .fupStation root pass _ | .fupPrefix root pass | .fupSegment root pass _ | .fupHead root pass =>
      .dispatch root (.fup pass)
  | .fanStation root _ | .fanReset root _ | .fanHead root _ | .fanGate root _ _ =>
      .dispatch root .fan

/-- A dispatch piece at its first column. -/
def dFirst : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece → Prop
  | .cbpStation _ _ c _ | .fupStation _ _ c | .fanStation _ c => c.val = 0
  | _ => False

theorem stage_dispatch (r : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence) :
    stage (code := code) (hcode := hcode) (hseed := hseed) (.dispatch r) =
        some (dStage r.source) := by
  rcases r with ⟨ref, parent, source, index, choice, ce⟩
  cases source <;> rfl

theorem isEntry_dispatch (r : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (hd : dFirst r.source)
    (h0 : r.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.dispatch r) := by
  rcases r with ⟨ref, parent, source, index, choice, ce⟩
  cases source <;>
    first
    | exact ⟨hd, h0⟩
    | exact (hd : False).elim

theorem dispatch_join_stage {a b : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece}
    (j : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.PieceJoin a b) :
    dStage (code := code) b = dStage a ∨ dFirst b := by
  cases j with
  | cbpNext => exact Or.inl rfl
  | cbpReset => exact Or.inl rfl
  | cbpBody => exact Or.inl rfl
  | cbpPhase root phase next exit key step output c first trace => exact Or.inr first
  | cbpFup root phase last exit key output c first => exact Or.inr first
  | fupNext => exact Or.inl rfl
  | fupReset => exact Or.inl rfl
  | fupFirstSegment => exact Or.inl rfl
  | fupSegment => exact Or.inl rfl
  | fupHead => exact Or.inl rfl
  | fupPass root pass next step c first => exact Or.inr first
  | fupFan root pass last c first => exact Or.inr first
  | fanNext => exact Or.inl rfl
  | fanReset => exact Or.inl rfl
  | fanHead => exact Or.inl rfl

theorem dispatch_pending_stage
    {parent child : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    (h : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.PendingRefinement parent child) :
    dStage (code := code) child.source = dStage parent.source := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.PendingRefinement at h
  split at h
  next root phase c before root' phase' c' after hp hc =>
    obtain ⟨hr, hph, -⟩ := h
    rw [hp, hc]
    subst hr
    have : phase' = phase := Fin.ext hph.symm
    subst this
    rfl
  · exact h.elim

theorem fanBranch_stage
    {parent child : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    (h : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.FanBranch parent child) :
    dStage (code := code) child.source = dStage parent.source := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.FanBranch at h
  split at h
  next root live root' live' bay hp hc =>
    rw [hp, hc]
    obtain ⟨hr, -⟩ := h
    subst hr
    rfl
  · exact h.elim

theorem isEntry_outStation (r : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
    {w : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side : Fin 4} {odd : Bool}
        {c : Fin w.bits.length}
    {t : Tile.Construction.Passes.Out.OutgoingSource.OutColumn side odd w.bits c}
    (hs : r.source = .outStation w side odd c t) (hc : c.val = 0) (h0 : r.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing r) := by
  rcases r with ⟨ref, parent, source, frame, fe, ne, index, choice, ce⟩
  subst hs
  exact ⟨hc, h0⟩

theorem outgoingJoin_entry
    {parent : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    {child : Tile.Construction.Passes.Out.OutgoingSource.Occurrence}
    (h : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingJoin parent child) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing child) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingJoin at h
  split at h
  next root live bay word side odd column trace hp hc =>
    obtain ⟨-, -, -, hcol, hidx, -⟩ := h
    exact isEntry_outStation child hc hcol hidx
  · exact h.elim

theorem outgoing_join_context {a b : Tile.Construction.Passes.Out.OutgoingSource.SourcePiece}
    (j : Tile.Construction.Passes.Out.OutgoingSource.PieceJoin a b) : b.context = a.context := by
  cases j <;> rfl

theorem outgoing_pending_context
    {parent child : Tile.Construction.Passes.Out.OutgoingSource.Occurrence}
    (h : Tile.Construction.Passes.Out.OutgoingSource.PendingRefinement parent child) :
    child.source.context = parent.source.context := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.PendingRefinement at h
  split at h
  next w d p c before w' d' p' c' after hp hc =>
    obtain ⟨hw, hd, hpp, -⟩ := h
    rw [hp, hc]
    subst hw hd hpp
    rfl
  · exact h.elim

theorem select_stage_congr {w w' : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {s s' : Fin 4}
    {o o' : Bool} {f f' : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame}
    {e : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex s}
        {e' : f'.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex s'}
    (hw : w = w') (hs : s = s') (ho : o = o') (hf : f = f') :
    (Stage.select (code := code) ⟨w, s, o, f, e⟩) = .select ⟨w', s', o', f', e'⟩ := by
  subst hw hs ho hf
  rfl

/-- **HandoffEntry** (OPEN, static handoff geometry): the child of an outgoing handoff edge is
the entry of its run context. -/
def HandoffEntry (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (before after : Tile.Construction.Passes.Out.OutgoingSource.Occurrence),
    Tile.Construction.Passes.Out.OutgoingSource.SourceSuccessor before after →
    before.source.handoff before.frame = some (.outgoing after.source.context after.frame) →
    before.index.val+1 = (before.source.moves before.frame.turn).length →
    after.index.val = 0 →
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after)

/-- **Stage step.** Along every source edge, a child that is not a stage entry has the stage of
its parent (outgoing handoffs by `HandoffEntry`). -/
theorem stage_step (hhand : HandoffEntry code hcode hseed) {ref : EntryRef}
    {s₀ s : AuthSource code hcode hseed} (h : AuthSourceEdge ref s₀ s) {target : Stage code}
    (hst : stage s = some target) (hne : ¬ IsEntry s) : stage s₀ = some target := by
  cases h with
  | receiver context before after edge =>
    cases edge with
    | q6 => exact hst
    | q6Column => exact hst
    | q6Chain c i j column last first => exact (hne first).elim
    | chain => exact hst
    | chainProbe i row j last zero first => exact (hne first).elim
    | probe => exact hst
    | probeReset row reset i j same last first => exact (hne first).elim
    | reset => exact hst
    | resetProbe reset row i j next last first => exact (hne first).elim
    | probeApex => cases hst
    | apex => cases hst
    | claim => cases hst
    | claimRet i first => exact (hne first).elim
    | ret => exact hst
    | retCd i j last first => exact (hne first).elim
    | cd => exact hst
  | receiverSelect context index after last word side parity frame column first =>
    exact (hne ⟨column, first⟩).elim
  | selectStation before after oldChoice newChoice edge choice =>
    refine Eq.trans ?_ hst
    rcases edge with ⟨word, side, odd, frame, -⟩ | ⟨⟨word, side, odd, frame, -⟩, -⟩ |
      ⟨word, side, odd, frame, -⟩
    all_goals exact congrArg some (select_stage_congr word side odd frame)
  | selectReset before after choice edge =>
    refine Eq.trans ?_ hst
    obtain ⟨word, side, odd, frame, -⟩ := edge
    exact congrArg some (select_stage_congr word side odd frame)
  | selectReturn before after choice edge =>
    refine Eq.trans ?_ hst
    obtain ⟨word, side, odd, frame, -⟩ := edge
    exact congrArg some (select_stage_congr word side odd frame)
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    exact (hne (isEntry_dispatch after (by rw [piece]; exact columnZero) first)).elim
  | dispatch before after edge =>
    rw [stage_dispatch] at hst ⊢
    refine Eq.trans ?_ hst
    rcases edge.graph with ⟨source, -, -⟩ | ⟨-, refine, -⟩ | ⟨join, -, first, -⟩ | ⟨branch⟩
    · rw [source]
    · rw [dispatch_pending_stage refine]
    · rcases dispatch_join_stage (code := code) join with hj | hj
      · rw [hj]
      · exact (hne (isEntry_dispatch after hj first)).elim
    · rw [fanBranch_stage branch]
  | dispatchOutgoing before after edge => exact (hne (outgoingJoin_entry edge.graph)).elim
  | outgoing before after edge =>
    refine Eq.trans ?_ hst
    show some (Stage.outgoing before.source.context before.frame) =
      some (Stage.outgoing after.source.context after.frame)
    rcases hg : edge.graph with ⟨source, frame, -, -⟩ | ⟨frame, -, refine, -⟩ |
      ⟨join, frame, -, -, -⟩ | ⟨target, last, first, -⟩
    · rw [source, frame]
    · rw [outgoing_pending_context refine, frame]
    · rw [outgoing_join_context join, frame]
    · exact (hne (hhand before after edge target last first)).elim
  | outgoingReceiver before context column index target last gate firstColumn first =>
    exact (hne ⟨firstColumn, first⟩).elim

/-- An `Initial` source is a stage entry. -/
theorem initial_isEntry {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) : IsEntry s := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 column index =>
      obtain ⟨-, -, -, -, -, -, -, -, hc, hi⟩ := h
      exact ⟨hc, hi⟩
    | _ => exact (h : False).elim
  | _ => exact (h : False).elim

/-! ### Materials -/

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- `s` is the source of an earlier registration. -/
def SeenBefore {c : history.NonseedOccurrence} (prev : Prior history c)
    (s : AuthSource code hcode hseed) : Prop :=
  ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c), (prev a ha).source = s

/-- An actual recipe of a need whose writer and auxiliaries are earlier registered sources. -/
structure SourceCover {c : history.NonseedOccurrence} (prev : Prior history c)
    (target : Stage code) (need : Need) where
  recipe : Recipe code hcode hseed target need
  writer : ∀ s, recipe.writer = some s → SeenBefore prev s
  auxiliary : ∀ s ∈ recipe.auxiliary, SeenBefore prev s

theorem atLE_self {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) : atLE prev reg c le_rfl = reg := by
  unfold atLE
  rw [dif_neg (Nat.lt_irrefl _)]

/-- The decoration of an earlier registered stage-local or outgoing source at the entry `c`. -/
theorem earlierPrior_of_seen {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n) (owner : Position 2)
    (s : AuthSource code hcode hseed)
    (hseen : SeenBefore (prevOf T c hc) s) (howner : LocalOrOutgoing owner s) :
    Nonempty (EarlierPrior (prevOf T c hc) c le_rfl owner s) := by
  obtain ⟨a, ha, hsource⟩ := hseen
  rcases howner with hlocal | ⟨o, rfl⟩
  · exact ⟨⟨a, ha, hsource, ParentDecoration.same hlocal⟩⟩
  · obtain ⟨dc⟩ := Tile.Construction.Tower.Ancestry.senderCommitB (code := code) (hcode := hcode)
      (hseed := hseed) finish history raw n T a (hc ▸ ha) o hsource
    exact ⟨⟨a, ha, hsource,
      ParentDecoration.represented (Tile.Construction.Tower.AdvanceCommit.advanceCommit ha dc)⟩⟩

/-- **Entry material.** At a stage entry, a source cover of every need gives the material. -/
theorem material_at_entry {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (reg : AuthRegistration history c) {target : Stage code}
    (hstage : stage reg.source = some target) (hentry : IsEntry reg.source)
    (cover : ∀ i : Fin (needs hcode hseed target).length,
      Nonempty (SourceCover (prevOf T c hc) target ((needs hcode hseed target).get i))) :
    Nonempty (MaterialPrior (prevOf T c hc) reg target) := by
  let cv (i : Fin (needs hcode hseed target).length) := Classical.choice (cover i)
  have own := owner_of_stage hstage
  exact ⟨{
    entry := c
    at_or_before := le_rfl
    sameStage := by rw [atLE_self]; exact hstage
    first := by rw [atLE_self]; exact hentry
    recipe := fun i => (cv i).recipe
    realized := fun i => {
      writer := fun s hs => Classical.choice (earlierPrior_of_seen T c hc
        reg.source.owner s ((cv i).writer s hs) (by
          rw [own]
          exact (recipe_sources (cv i).recipe).1 s hs))
      auxiliary := fun s hs => Classical.choice (earlierPrior_of_seen T c hc
        reg.source.owner s ((cv i).auxiliary s hs) (by
          rw [own]
          exact (recipe_sources (cv i).recipe).2 s hs)) } }⟩

/-- Moving a decorated earlier source to a larger prior with the same earlier registrations. -/
def earlierPrior_mono {p c entry : history.NonseedOccurrence}
    {prevP : Prior history p} {prevC : Prior history c} {owner owner' : Position 2}
    (hpc : history.rank p < history.rank c)
    (hprev : ∀ a (ha : history.rank a < history.rank p),
      prevP a ha = prevC a (lt_trans ha hpc))
    (howner : owner = owner') {he : history.rank entry ≤ history.rank p}
    {s : AuthSource code hcode hseed} (w : EarlierPrior prevP entry he owner s) :
    EarlierPrior prevC entry (le_trans he hpc.le) owner' s where
  occurrence := w.occurrence
  earlier := w.earlier
  source_eq := by
    rw [← hprev w.occurrence (lt_of_lt_of_le w.earlier he)]
    exact w.source_eq
  decoration := by rw [← howner]; exact w.decoration

/-- **Material reuse.** An earlier occurrence's material serves a later one of the same owner:
same entry, recipes and decorations. -/
def materialPrior_mono {p c : history.NonseedOccurrence}
    {prevP : Prior history p} {prevC : Prior history c}
    {regP : AuthRegistration history p} {regC : AuthRegistration history c}
    {target : Stage code} (hpc : history.rank p < history.rank c)
    (hprev : ∀ a (ha : history.rank a < history.rank p),
      prevP a ha = prevC a (lt_trans ha hpc))
    (hp : prevC p hpc = regP) (howner : regP.source.owner = regC.source.owner)
    (m : MaterialPrior prevP regP target) : MaterialPrior prevC regC target := by
  have hat : ∀ a (ha : history.rank a ≤ history.rank p),
      atLE prevC regC a (le_trans ha hpc.le) = atLE prevP regP a ha := by
    intro a ha
    have hac : history.rank a < history.rank c := lt_of_le_of_lt ha hpc
    unfold atLE
    rw [dif_pos hac]
    by_cases hap : history.rank a < history.rank p
    · rw [dif_pos hap]
      exact (hprev a hap).symm
    · have e : a = p := rank_injective (by omega)
      subst e
      rw [dif_neg (Nat.lt_irrefl _)]
      exact hp
  exact {
    entry := m.entry
    at_or_before := le_trans m.at_or_before hpc.le
    sameStage := by rw [hat]; exact m.sameStage
    first := by rw [hat]; exact m.first
    recipe := m.recipe
    realized := fun i => {
      writer := fun s hs => earlierPrior_mono hpc hprev howner ((m.realized i).writer s hs)
      auxiliary := fun s hs => earlierPrior_mono hpc hprev howner
          ((m.realized i).auxiliary s hs) } }

/-- **Non-entry stage witness.** A non-entry candidate with `EdgeData` has an earlier
registration (its raw parent) of the same stage and owner. -/
theorem nonentry_stage (hhand : HandoffEntry code hcode hseed) {raw : RawSkeleton history}
    {n : Nat} (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    {target : Stage code} (hstage : stage reg.source = some target) (hne : ¬ IsEntry reg.source) :
    ∃ (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c),
      stage (prevOf T c hc p hp).source = some target ∧
      (prevOf T c hc p hp).source.owner = reg.source.owner := by
  obtain ⟨-, hseedC, hbirthC⟩ := hedge
  cases href : (raw.parent c).atom.ref with
  | seed a => exact (hne (initial_isEntry (hseedC a href))).elim
  | birth m =>
    obtain ⟨par, hpp, -, he⟩ := hbirthC m href
    have hps := stage_step hhand he hstage hne
    exact ⟨par, hpp, hps, (owner_of_stage hps).trans (owner_of_stage hstage).symm⟩

/-- **EntryRecipeCover** (OPEN, the fibre classification of entry needs, the source analysis §4.2):
at a stage entry, every need has an actual recipe whose writer and auxiliaries are earlier
registered sources. -/
def EntryRecipeCover (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (source : (simulator code hcode hseed).State)
    (history : SourceHistory code hcode hseed source) (raw : RawSkeleton history)
    (n : Nat) (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (reg : AuthRegistration history c),
    EdgeData (raw := raw) (prevOf T c hc) reg →
    (∀ d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence,
        reg.source = .dispatch d →
      SelectedRootBindingPrior (prevOf T c hc) d.source.root) →
    IsEntry reg.source →
    ∀ target, stage reg.source = some target →
    ∀ i : Fin (needs hcode hseed target).length,
      Nonempty (SourceCover (prevOf T c hc) target ((needs hcode hseed target).get i))

/-- **`MaterialStep` from the two remaining static/fibre items.** -/
theorem materialStep_of (hcover : EntryRecipeCover code hcode hseed)
    (hhand : HandoffEntry code hcode hseed) : MaterialStep code hcode hseed := by
  intro source history raw n T c hc reg hedge hselected target hstage
  by_cases hentry : IsEntry reg.source
  · exact material_at_entry T c hc reg hstage hentry
      (hcover source history raw n T c hc reg hedge hselected hentry target hstage)
  · obtain ⟨p, hp, hpstage, howner⟩ := nonentry_stage hhand T c hc reg hedge hstage hentry
    have hpN : history.rank p < n := hc ▸ hp
    obtain ⟨m⟩ := (T.2 p hpN).2.2.2 target hpstage
    exact ⟨materialPrior_mono hp (fun _ _ => rfl) rfl howner m⟩

/-! ### Assembly: `joint_sender_material` and the `relative_extension` export -/

/-- **`BirthAuthentication`** from `SourceRegistration` and the two remaining material items
(the setting-B sender Commit is proved: `Tile.Construction.Tower.Ancestry.senderCommitB`). -/
theorem birthAuthentication_of (hreg : SourceRegistration code hcode hseed)
    (hcover : EntryRecipeCover code hcode hseed) (hhand : HandoffEntry code hcode hseed) :
    BirthAuthentication code hcode hseed :=
  Tile.Construction.Tower.OwnerStable.birthAuthentication_of_open hreg
      Tile.Construction.Tower.Ancestry.senderCommitB
    (materialStep_of hcover hhand)

/-- **`FrozenFiniteBirth`** (RX's `relative_extension` contract) from the same three items. -/
theorem frozenFiniteBirth_of' (hreg : SourceRegistration code hcode hseed)
    (hcover : EntryRecipeCover code hcode hseed) (hhand : HandoffEntry code hcode hseed)
    (clean : CleanAndRootOwnership code hcode hseed) :
    Tile.Construction.Tower.FrozenBirthContract.FrozenFiniteBirth code hcode hseed clean :=
  Tile.Construction.Tower.FrozenBirth.frozenFiniteBirth_of hreg
      Tile.Construction.Tower.Ancestry.senderCommitB
    (materialStep_of hcover hhand) clean

end

#print axioms birthAuthentication_of
#print axioms frozenFiniteBirth_of'
#print axioms owner_of_stage
#print axioms recipe_sources
#print axioms stage_step
#print axioms initial_isEntry
#print axioms earlierPrior_of_seen
#print axioms material_at_entry
#print axioms materialPrior_mono
#print axioms nonentry_stage
#print axioms materialStep_of

end Tile.Construction.Passes.Cbp.MaterialStep
