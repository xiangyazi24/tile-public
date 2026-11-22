/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.BirthChain
import Tile.Construction.Dispatch.Anchor
import Tile.Construction.Tower.AdvanceCommit

/-!
# Birth step: the local step of `Tile.Construction.Tower.BirthChain` from named OPEN items

`docs/r5-sender-fibre-proof.md` §2.2 (Theorem E, clauses E0–B9); `docs/r5-transport-proof.md`
§4.1, §4.4 (consumer change: the tower carries `EdgeData` and the prior root binding
unconditionally; `SelectRootStep` is gone).  All statements are in the tower setting of
`Tile.Construction.Tower.BirthChain`: a tower `T` of height `n` on one history, and an occurrence
`c` of rank `n`; `prevOf T c hc` are the registrations below `c`.

Named OPEN items (hypotheses of `localStep_of`), each with the paper items it carries:

* `SourceRegistration` — E0–B4, B6, B7, and B5 at a `selectDispatch` edge: the registration of
  `c` with its `EdgeData` (declared parent, seed `Initial` entry or source edge from the parent's
  registered source) and, at a `dispatch` source, the prior `SelectedRootBindingPrior` (S2's
  construction, transport proof §4.4).  Carries F (F-phys, F-adm), Lemma M, PC, SeedGate,
  Q6FirstMove, SeedFrame, Fresh/ReplaceSource, ChoiceTransfer, P⁺-R (SelectCompletes,
  ActualSelectOutput, WrittenPrefixChain, RootIdentity).
* `OwnerStable` — B8, static: every source edge keeps the owner except
  `outgoingReceiver`.  Carries HandoffSender.  Proved in `Tile.Construction.Tower.OwnerStable`.
* `CrossOwnerDecoration` — B8 at `outgoingReceiver`.  Proved here from `SenderCommitB`
  (`crossOwnerDecoration_of_sender`): the sender's Commit at the TDN.12 gate, moved to the
  receiver's HEAD by `Tile.Construction.Tower.AdvanceCommit.advanceCommit` (WitnessPersist, review
  the source analysis §6.4).
* `SenderCommitB` — the setting-B output (i) of the joint sender induction on the corrected
  tower (review the source analysis §3): every outgoing occurrence of the tower has a decorated
  Commit of its owner in its finite past.
* `MaterialStep` — B9, prior-relative (review the source analysis §6.3): a `MaterialPrior` against
  the tower below `c`.  Carries Lemma MC (the cover lemmas), StageStable, PathAnc,
  CrossOwnerCarry, SeedEntryCut.

Proved here: B5 along a `dispatch` edge (the root is the parent's,
`Tile.Construction.Dispatch.Anchor.root_of_successor`, and the parent's prior binding moves up by
`selectedRootBindingPrior_mono`, `dispatch_root`); B8 from `OwnerStable`
(`ParentDecoration.same`) and `CrossOwnerDecoration`; and the assembly `localStep_of`.
With `Tile.Construction.Tower.BirthChain.birthAuthentication_of_localStep` this reduces
`BirthAuthentication` to `PositiveParentExists` and the four items above.
-/
set_option autoImplicit false

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

namespace Tile.Construction.Tower.BirthStep

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness
open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Tower.BirthChain

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

export Tile.Construction.Tower.BirthChain (EdgeData)

/-- The registrations below an occurrence of rank `n`. -/
def prevOf {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n) : Prior history c :=
  fun c' h' => T.1 c' (hc ▸ h')

/-! ### Named OPEN items -/

/-- **OPEN** (E0–B4, B6, B7, and B5 at `selectDispatch`): F, M, PC, SeedGate, Q6FirstMove,
SeedFrame, Fresh/ReplaceSource, ChoiceTransfer, and P⁺-R (SelectCompletes, ActualSelectOutput,
WrittenPrefixChain, RootIdentity; S2's construction, `docs/r5-transport-proof.md` §4.4). -/
def SourceRegistration (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (source : (simulator code hcode hseed).State)
    (history : SourceHistory code hcode hseed source) (raw : RawSkeleton history)
    (n : Nat) (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n),
    ∃ reg : AuthRegistration history c, EdgeData (raw := raw) (prevOf T c hc) reg ∧
      ∀ d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence,
          reg.source = .dispatch d →
        SelectedRootBindingPrior (prevOf T c hc) d.source.root

/-- **OPEN, static** (B8, OwnerStable with HandoffSender): every source edge keeps the
owner, except an `outgoingReceiver` handoff. -/
def OwnerStable (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
      (s s' : AuthSource code hcode hseed),
    AuthSourceEdge ref s s' →
    s.owner = s'.owner ∨
    ∃ (before : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
        (context : ReceiverContext code)
      (column : Fin context.original.bits.length) (index : Fin (context.q6Moves column).length),
      s = .outgoing before ∧ s' = .receiver context (.q6 column index)

/-- **OPEN, transport** (B8 at `outgoingReceiver`): P⁺1 and WitnessPersist. -/
def CrossOwnerDecoration (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (source : (simulator code hcode hseed).State)
    (history : SourceHistory code hcode hseed source) (raw : RawSkeleton history)
    (n : Nat) (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (reg : AuthRegistration history c) (parent : history.NonseedOccurrence)
    (hp : history.rank parent < history.rank c)
    (before : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
        (context : ReceiverContext code)
    (column : Fin context.original.bits.length) (index : Fin (context.q6Moves column).length),
    (raw.parent c).atom.ref = .birth (history.rank parent) →
    (prevOf T c hc parent hp).source = .outgoing before →
    reg.source = .receiver context (.q6 column index) →
    AuthSourceEdge (code := code) (hcode := hcode) (hseed := hseed) (.birth (history.rank c))
      (.outgoing before) (.receiver context (.q6 column index)) →
    Nonempty (ParentDecoration history c before.owner context.receiver)

/-- **OPEN** (B9, prior-relative; review the source analysis §6.3): Lemma MC and its cover lemmas,
StageStable, PathAnc, CrossOwnerCarry, SeedEntryCut.  The material is named in the tower
below `c` (`MaterialPrior`), not in a total ancestry that is still being constructed. -/
def MaterialStep (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (source : (simulator code hcode hseed).State)
    (history : SourceHistory code hcode hseed source) (raw : RawSkeleton history)
    (n : Nat) (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (reg : AuthRegistration history c),
    EdgeData (raw := raw) (prevOf T c hc) reg →
    (∀ d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence,
        reg.source = .dispatch d →
      SelectedRootBindingPrior (prevOf T c hc) d.source.root) →
    ∀ target, stage reg.source = some target → Nonempty (MaterialPrior (prevOf T c hc) reg target)

/-- **Setting-B sender Commit** (review the source analysis §3, output (i) of the joint sender
induction on the corrected tower): every outgoing occurrence registered in a tower has, in its own
finite past, a decorated Commit of its owner block. -/
def SenderCommitB (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (source : (simulator code hcode hseed).State)
    (history : SourceHistory code hcode hseed source) (raw : RawSkeleton history)
    (n : Nat) (T : Tower raw n) (p : history.NonseedOccurrence) (hp : history.rank p < n)
    (o : Tile.Construction.Passes.Out.OutgoingSource.Occurrence),
    (T.1 p hp).source = .outgoing o → Nonempty (DecoratedCommit history p o.owner)

/-! ### Proved clauses -/

/-- **B8 at `outgoingReceiver`** from the setting-B sender Commit: the gate's Commit of the
sender block, advanced from the gate to the receiver's HEAD (`advanceCommit`). -/
theorem crossOwnerDecoration_of_sender (hsender : SenderCommitB code hcode hseed) :
    CrossOwnerDecoration code hcode hseed := by
  intro source history raw n T c hc reg parent hp before context column index hpar hbefore
    hreg hedge
  obtain ⟨dc⟩ := hsender source history raw n T parent (hc ▸ hp) before hbefore
  exact ⟨.represented (Tile.Construction.Tower.AdvanceCommit.advanceCommit hp dc)⟩

/-- **B5 along a `dispatch` edge**: the parent's prior binding, moved up. -/
theorem dispatch_root {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
    {c : history.NonseedOccurrence} (hc : history.rank c = n)
    (parent : history.NonseedOccurrence) (hp : history.rank parent < history.rank c)
    (before after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (hbefore : (prevOf T c hc parent hp).source = .dispatch before)
    (hedge : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceSuccessor before after) :
    SelectedRootBindingPrior (prevOf T c hc) after.source.root := by
  have hdata := T.2 parent (hc ▸ hp)
  have hb : (T.1 parent (hc ▸ hp)).source = .dispatch before := hbefore
  have hbind := hdata.1 before hb
  rw [← Tile.Construction.Dispatch.Anchor.root_of_successor hedge]
  exact selectedRootBindingPrior_mono hp (fun _ _ => rfl) hbind

/-- **The local step from the named items.** -/
theorem localStep_of (hreg : SourceRegistration code hcode hseed)
    (hown : OwnerStable code hcode hseed) (hcross : CrossOwnerDecoration code hcode hseed)
    (hmat : MaterialStep code hcode hseed)
    {source : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed source) (raw : RawSkeleton history) :
    LocalStep raw := by
  intro n T c hc
  obtain ⟨reg, hedge, hsel⟩ := hreg source history raw n T c hc
  refine ⟨reg, hsel, hedge, ?_, hmat source history raw n T c hc reg hedge hsel⟩
  -- represented_parent (prior-relative)
  intro parent' hp' hpar'
  obtain ⟨parent, hp, hm, hedgeP⟩ := hedge.2.2 _ hpar'
  have heq : parent = parent' := rank_injective hm
  subst heq
  show Nonempty (ParentDecoration history c (prevOf T c hc parent hp).source.owner
    reg.source.owner)
  rcases hown _ _ _ hedgeP with howner | ⟨before, context, column, index, hs, hs'⟩
  · exact ⟨.same howner⟩
  · have hd := hcross source history raw n T c hc reg parent hp before context column index
      hpar' hs hs' (by rw [hs, hs'] at hedgeP; exact hedgeP)
    have e1 : (prevOf T c hc parent hp).source.owner = before.owner := by rw [hs]; rfl
    have e2 : reg.source.owner = context.receiver := by rw [hs']; rfl
    rw [e1, e2]
    exact hd

/-- **`BirthAuthentication` from the named items.** -/
theorem birthAuthentication_of_items (hPP : PositiveParentExists code hcode hseed)
    (hreg : SourceRegistration code hcode hseed)
    (hown : OwnerStable code hcode hseed) (hcross : CrossOwnerDecoration code hcode hseed)
    (hmat : MaterialStep code hcode hseed) : BirthAuthentication code hcode hseed :=
  birthAuthentication_of_localStep hPP fun _ history =>
    localStep_of hreg hown hcross hmat history (rawOf hPP history)

#print axioms birthAuthentication_of_items
#print axioms crossOwnerDecoration_of_sender
#print axioms dispatch_root
#print axioms localStep_of

end Tile.Construction.Tower.BirthStep
