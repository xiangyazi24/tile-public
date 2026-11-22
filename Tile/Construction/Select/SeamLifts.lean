/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.Outputs
import Tile.Construction.Intake.DeliveredContext
import Tile.Construction.Select.Output
import Tile.Construction.Tower.PredSeams
import Tile.Construction.Intake.DeliveryGeometry

/-!
# Seam lifts for `SourceRegistration`: the binding assembly at the four seams and the seed

Review the source analysis §§3, 5.1, 7.1, 8 (checked here), §5.2 (closed by
`Tile.Construction.Tower.Outputs`). `Tile.Construction.Tower.BirthStep.SourceRegistration` asks, at
an occurrence `c` on top of a corrected tower, for a registration `reg` with `EdgeData prev reg` and
the prior SELECT root binding at a dispatch (`Admitted raw c prev`, the exact body).  This module
proves the **assembly** of that registration from explicit source-reification data, separately for
each birth family seam:

* `admit_birth`: a birth-parent source value with its node equality, choice/HEAD bindings,
  declared parent, source edge from the parent's tower registration, and (at a dispatch) the prior
  root binding gives `Admitted`;
* `s1_lift` (last CD → even SELECT LU), `s2_lift` (terminal SELECT return → first dispatch CBP),
  `s3_lift` (FAN bay gate → OUT LU), `s4_lift` (TDN.12 gate → new odd Q6 HEAD), `seed_lift`
  (seed parent): the five seam instances;
* `root_of_terminal_output`: the dispatch root of a terminal SELECT return is constructed from
  the actual exit output (W5 `select_exit_output`), canonical and with every metadata equation of
  the `selectDispatch` edge;
* **`s2_root_binding`**: on a corrected tower, at a parent terminal SELECT return, the root AND its
  `SelectedRootBindingPrior` (via `Tile.Construction.Tower.Outputs.selectReturnPriorB`): S2's source
  side is closed; only the physical first-dispatch reification (the attaching tile is the first CBP
  header at `(root.phaseFrame 0).place (-1,1,1)`) remains for `s2_lift`;
* `contextOnWord`: the receiver context of a delivered word keeping the handed `WordVersion`
  (anchor, job, version) with its first-frame and target equations (S4);
* `seedInput_shape`: the R5 shape of the seed input (seed parent).

What is NOT here (physical reification, the source analysis §9): the classifications of the
attaching tile at each seam and the per-family interior lifts; those are the remaining content of
`SourceRegistration`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.SeamLifts

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef WordVersion NativeFrame)

abbrev OutOccurrence := Tile.Construction.Passes.Out.OutgoingSource.Occurrence
abbrev DispatchOccurrence := Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence
abbrev Root := Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-! ## 1. The binding assembly (the source analysis §3) -/

section Assembly
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Exactly the required current-occurrence conclusion of `SourceRegistration`. -/
def Admitted (raw : RawSkeleton history) (c : history.NonseedOccurrence)
    (prev : Prior history c) : Prop :=
  ∃ reg : AuthRegistration history c,
    EdgeData (raw := raw) prev reg ∧
    ∀ d : DispatchOccurrence, reg.source = .dispatch d →
      SelectedRootBindingPrior prev d.source.root

/-- A birth-parent source witness, with its bindings, gives `EdgeData`.  No total ancestry. -/
theorem admit_birth (raw : RawSkeleton history)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (prev : Prior history c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (s : AuthSource code hcode hseed)
    (node : s.move = ((history.placement c).position, (history.placement c).tile))
    (choice : s.ChoiceBound history c) (root : s.RootBound history c)
    (declared : s.DeclaredParent (.birth (history.rank p)))
    (edge : AuthSourceEdge (.birth (history.rank c)) (prev p hp).source s)
    (selected : ∀ d : DispatchOccurrence, s = .dispatch d →
      SelectedRootBindingPrior prev d.source.root) : Admitted raw c prev := by
  let reg : AuthRegistration history c := ⟨s, node, choice, root⟩
  refine ⟨reg, ?_, selected⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.DeclaredParent (raw.parent c).atom.ref
    rw [hpar]
    exact declared
  · intro a ha
    rw [hpar] at ha
    cases ha
  · intro m hm
    have hpm : history.rank p = m := by
      rw [hpar] at hm
      exact EntryRef.birth.inj hm
    exact ⟨p, hp, hpm, edge⟩

/-- An initial SELECT LU has no retained choice binding. -/
theorem select_none_bound (r : SelectStationRole)
    (h : r.choiceReached = false) (c : history.NonseedOccurrence) :
    (AuthSource.selectStation r none : AuthSource code hcode hseed).ChoiceBound history c := h

/-- At a newly registered dispatch occurrence with no choice, the only nontrivial reference
field is its own birth ref. -/
theorem dispatch_none_bound (d : DispatchOccurrence)
    (c : history.NonseedOccurrence)
    (href : d.ref = .birth (history.rank c)) (hnone : d.choice = none) :
    (AuthSource.dispatch d : AuthSource code hcode hseed).ChoiceBound history c := by
  refine ⟨href, ?_, ?_⟩
  · cases hs : d.source <;>
      simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.ChoiceBinding, hs,
          hnone]
  · intro ref h
    rw [hnone] at h
    cases h

/-- The corresponding fact for a new outgoing occurrence. -/
theorem outgoing_none_bound (d : OutOccurrence)
    (c : history.NonseedOccurrence)
    (href : d.ref = .birth (history.rank c)) (hnone : d.choice = none) :
    (AuthSource.outgoing d : AuthSource code hcode hseed).ChoiceBound history c := by
  refine ⟨href, ?_, ?_⟩
  · cases hs : d.source <;>
      simp [Tile.Construction.Passes.Out.OutgoingSource.Occurrence.ChoiceBinding, hs, hnone]
  · intro ref h
    rw [hnone] at h
    cases h

/-- **S1**: the full binding lift after the initial SELECT role has been reified from the
classified header tile. -/
theorem s1_lift (raw : RawSkeleton history)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (prev : Prior history c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (r : ReceiverContext code) (i : Fin (r.cdMoves hcode hseed).length)
    (hprev : (prev p hp).source = .receiver r (.cd i))
    (last : i.val + 1 = (r.cdMoves hcode hseed).length)
    (a : SelectStationRole)
    (word : a.word = r.selectWord) (side : a.side = r.selectSide)
    (parity : a.odd = false) (frame : a.frame = r.selectFrame hcode hseed)
    (column : a.column.val = 0) (first : a.slot.val = 0)
    (plain : a.choiceReached = false)
    (node : (a.position, a.tile) =
      ((history.placement c).position, (history.placement c).tile)) :
    Admitted raw c prev := by
  apply admit_birth raw c p hp prev hpar (.selectStation a none) node
    (select_none_bound a plain c) trivial trivial
  · rw [hprev]
    exact AuthSourceEdge.receiverSelect r i a last word side parity frame column first
  · intro d h
    cases h

/-- **S2**: the root and its prior TAKE/terminal witnesses are one chosen existential package. -/
theorem s2_lift (raw : RawSkeleton history)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (prev : Prior history c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (before : SelectReturnRole) (oldChoice : EntryRef)
    (hprev : (prev p hp).source = .selectReturn before oldChoice)
    (root : Root) (a : DispatchOccurrence)
    (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : a.source = .cbpStation root phase column trace)
    (body : before.extra = false) (last : before.index.val + 1 = before.moves.length)
    (word : root.word.bits = before.exit.output)
    (sender : root.word.sender = before.word.sender)
    (job : root.word.job = before.word.job)
    (version : root.word.version = before.word.version + 1)
    (anchor : root.word.anchor = root.selected)
    (side : root.side = before.side) (parity : root.parity = before.odd)
    (frame : root.frame = before.frame)
    (phaseZero : phase.val = 0) (columnZero : column.val = 0)
    (first : a.index.val = 0) (pending : a.choice = none)
    (self : a.ref = .birth (history.rank c))
    (parent : a.parent = .birth (history.rank p))
    (node : (a.position, a.tile) =
      ((history.placement c).position, (history.placement c).tile))
    (selected : SelectedRootBindingPrior prev root) : Admitted raw c prev := by
  apply admit_birth raw c p hp prev hpar (.dispatch a) node
    (dispatch_none_bound a c self pending) trivial parent
  · rw [hprev]
    exact AuthSourceEdge.selectDispatch before oldChoice a root phase column trace piece
      body last word sender job version anchor side parity frame phaseZero columnZero
      first pending
  · intro d hd
    have he : a = d := AuthSource.dispatch.inj hd
    subst d
    change SelectedRootBindingPrior prev a.source.root
    rw [piece]
    exact selected

/-- **S3**: once the actual OUT source has been reified, its seam fields and fresh ref give a
registration (`OutgoingJoin` is the exact relation, including its full-tile launcher equation). -/
theorem s3_lift (raw : RawSkeleton history)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (prev : Prior history c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (before : DispatchOccurrence) (a : OutOccurrence)
    (hprev : (prev p hp).source = .dispatch before)
    (href : before.ref = .birth (history.rank p))
    (graph : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingJoin before a)
    (self : a.ref = .birth (history.rank c))
    (parent : a.parent = before.ref) (pending : a.choice = none)
    (position : before.position = a.predecessorPosition)
    (adjacent : Tile.ATAM.nbr a.position a.inputFace = before.position)
    (port : ∃ g : String, a.tile a.inputFace = some g ∧
      before.tile a.inputFace.opposite = some g)
    (node : (a.position, a.tile) =
      ((history.placement c).position, (history.placement c).tile)) :
    Admitted raw c prev := by
  have edge : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingSuccessor before a :=
    ⟨graph, parent, position, adjacent, port⟩
  apply admit_birth raw c p hp prev hpar (.outgoing a) node
    (outgoing_none_bound a c self pending) trivial (parent.trans href)
  · rw [hprev]
    exact AuthSourceEdge.dispatchOutgoing before a edge
  · intro d h
    cases h

/-- The self-HEAD witnesses required by `RootBound`. -/
theorem head_root_bound (r : ReceiverContext code)
    (column : Fin r.original.bits.length) (index : Fin (r.q6Moves column).length)
    (c : history.NonseedOccurrence)
    (self : r.head = .birth (history.rank c))
    (position : (history.placement c).position = r.headPosition)
    (tile : (history.placement c).tile = AuthSource.receiverHeadTile r) :
    (AuthSource.receiver r (.q6 column index) : AuthSource code hcode hseed).RootBound
      history c := by
  refine ⟨⟨c, self, le_rfl, position, tile⟩, ?_⟩
  intro _ _
  exact self

/-- **S4**: a context constructed with the actual word and a fresh HEAD ref. -/
theorem s4_lift (raw : RawSkeleton history)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (prev : Prior history c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (before : OutOccurrence)
    (hprev : (prev p hp).source = .outgoing before)
    (r : ReceiverContext code)
    (column : Fin r.original.bits.length) (index : Fin (r.q6Moves column).length)
    (target : before.source.handoff before.frame = some (.q6 r.original true r.firstFrame))
    (last : before.index.val + 1 = (before.source.moves before.frame.turn).length)
    (gate : r.gate = before.ref) (firstColumn : column.val = 0) (first : index.val = 0)
    (self : r.head = .birth (history.rank c))
    (firstMove : (ReceiverRole.q6 column index : ReceiverRole hcode hseed r).move =
      (r.headPosition, AuthSource.receiverHeadTile r))
    (position : (history.placement c).position = r.headPosition)
    (tile : (history.placement c).tile = AuthSource.receiverHeadTile r) : Admitted raw c prev := by
  have node : (AuthSource.receiver r (.q6 column index) : AuthSource code hcode hseed).move =
      ((history.placement c).position, (history.placement c).tile) :=
    firstMove.trans (Prod.ext position.symm tile.symm)
  apply admit_birth raw c p hp prev hpar (.receiver r (.q6 column index)) node trivial
    (head_root_bound r column index c self position tile) trivial
  · rw [hprev]
    exact AuthSourceEdge.outgoingReceiver before r column index target last gate firstColumn first
  · intro d h
    cases h

/-- **Seed admission**, separate from every birth-parent seam. -/
theorem seed_lift (raw : RawSkeleton history) (c : history.NonseedOccurrence)
    (prev : Prior history c) (anchor : SeedQ6Anchor code hcode hseed)
    (r : ReceiverContext code)
    (column : Fin r.original.bits.length) (index : Fin (r.q6Moves column).length)
    (word : r.original = seedQ6Word code hcode hseed anchor.branch)
    (receiver : r.receiver = seedQ6Receiver code hseed anchor.branch)
    (side : r.side = Tile.Construction.Model.ServiceInstallLayout.opp
        (Tile.Construction.Seed.MacroSeedLane.sideIdx anchor.branch))
    (frame : r.firstFrame = seedQ6FirstFrame code hseed anchor.branch)
    (gate : r.gate = .seed (seedQ6GatePosition code hseed anchor.branch))
    (parent : (raw.parent c).atom.ref = r.gate)
    (self : r.head = .birth (history.rank c))
    (firstColumn : column.val = 0) (first : index.val = 0)
    (firstMove : (ReceiverRole.q6 column index : ReceiverRole hcode hseed r).move =
      (r.headPosition, AuthSource.receiverHeadTile r))
    (position : (history.placement c).position = r.headPosition)
    (tile : (history.placement c).tile = AuthSource.receiverHeadTile r) : Admitted raw c prev := by
  let s : AuthSource code hcode hseed := .receiver r (.q6 column index)
  have node : s.move = ((history.placement c).position, (history.placement c).tile) :=
    firstMove.trans (Prod.ext position.symm tile.symm)
  let reg : AuthRegistration history c :=
    ⟨s, node, trivial, head_root_bound r column index c self position tile⟩
  have initial : s.Initial (raw.parent c).atom.ref (.birth (history.rank c)) :=
    ⟨anchor, word, receiver, side, frame, gate, parent, self, firstColumn, first⟩
  refine ⟨reg, ?_, ?_⟩
  · refine ⟨trivial, ?_, ?_⟩
    · intro _ _
      exact initial
    · intro m hm
      rw [parent, gate] at hm
      cases hm
  · intro d hd
    cases hd

end Assembly

/-! ## 2. The dispatch root of a terminal SELECT return (the source analysis §5.1) -/

section RootOf
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

/-- **The root of a terminal return**, constructed from the actual exit output: canonical
(`RenderedEq` form), LIVE `(p, s)`, with every metadata equation of the `selectDispatch` edge. -/
theorem root_of_terminal_output
    (final : SelectReturnRole) (selected : EntryRef)
    (even : final.odd = false) (dig : Bool × Bool) (p : Nat) (s : Fin 4)
    (hp : 1 ≤ p ∧ p ≤ code.tiles.length)
    (input : final.word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
      (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length) p s) :
    ∃ root : Root,
      root.selected = selected ∧ root.word.bits = final.exit.output ∧
      root.word.sender = final.word.sender ∧ root.word.job = final.word.job ∧
      root.word.version = final.word.version + 1 ∧ root.word.anchor = root.selected ∧
      root.side = final.side ∧ root.parity = final.odd ∧ root.frame = final.frame ∧
      Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode root ∧ root.live = (p, s) := by
  let cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
    (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
    (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)
  have hfr : Tile.Construction.Select.Select.Framed cc :=
    Tile.Construction.Seed.Input.seed_framed code hcode code.tiles.length
  have hwf : cc.WF := Tile.Construction.Select.CarriedWordSelection.codeContent_wf code hcode dig _
      _
  obtain ⟨j, hj, hout⟩ := Tile.Construction.Select.Output.select_exit_output code hcode
    final.exit even dig (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
      (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length) p s hp hfr input
  have hlen : (cc.tab p s).length = cc.n := hwf p s hp.1 hp.2
  have hjn : j < cc.n := by
    change j < (cc.tab p s).length at hj
    rw [hlen] at hj
    exact hj
  let root : Root :=
    { selected := selected
      word := ⟨final.word.sender, selected, final.word.job,
        final.word.version + 1, final.exit.output⟩
      side := final.side
      parity := final.odd
      frame := final.frame
      frame_eq := final.frame_eq
      content := cc
      live := (p, s)
      chosen := ⟨j, hjn⟩
      firstLive := hp.1
      lastLive := hp.2
      framed := hfr
      wellFormed := hwf
      word_eq := hout }
  have hcanon := Tile.Construction.Select.Output.canonicalRoot_of_output code hcode root
    final.exit even dig p s hp input rfl
  exact ⟨root, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcanon.1, hcanon.2⟩

end RootOf

/-! ## 3. S2 on a corrected tower: the root with its prior binding -/

section S2
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) (n : ℕ)
  (T : Tower raw n)

/-- **S2, source side, closed**: at an occurrence `c` of rank `n` whose parent `p` is registered
in the tower as a terminal SELECT return `final` (body, last index), there is a dispatch root with
the `selectDispatch` metadata equations, canonical, **and** `SelectedRootBindingPrior` against the
tower (TAKE with self-choice from `Tile.Construction.Tower.Outputs.selectReturnPriorB`).  With
`s2_lift`, the dispatch registration of `c` then needs only the physical first-dispatch
reification. -/
theorem s2_root_binding (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (final : SelectReturnRole) (lastChoice : EntryRef)
    (hprev : (Tile.Construction.Tower.BirthStep.prevOf T c hc p hp).source = .selectReturn final
        lastChoice)
    (body : final.extra = false) (last : final.index.val + 1 = final.moves.length) :
    ∃ root : Root,
      root.word.bits = final.exit.output ∧ root.word.sender = final.word.sender ∧
      root.word.job = final.word.job ∧ root.word.version = final.word.version + 1 ∧
      root.word.anchor = root.selected ∧ root.side = final.side ∧ root.parity = final.odd ∧
      root.frame = final.frame ∧ Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode root ∧
      SelectedRootBindingPrior (Tile.Construction.Tower.BirthStep.prevOf T c hc) root := by
  have hp' : history.rank p < n := hc ▸ hp
  have hs : (T.1 p hp').source = .selectReturn final lastChoice := hprev
  obtain ⟨hodd, ⟨dig, a, s, ha, hbits⟩, take, role, ht, hlt, hreg, htake, hw, hpre, hside, ho,
    hf⟩ := Tile.Construction.Tower.Outputs.selectReturnPriorB raw n T p hp' final lastChoice hs
  obtain ⟨root, hsel, hwb, hsender, hjob, hver, hanchor, hsd, hpar, hfr, hcanon, -⟩ :=
    root_of_terminal_output (hcode := hcode) final (.birth (history.rank take)) hodd dig a s ha
      hbits
  refine ⟨root, hwb, hsender, hjob, hver, hanchor, hsd, hpar, hfr, hcanon, ?_⟩
  refine ⟨take, p, role, final, lastChoice, lt_trans hlt hp, hp, hsel, ?_, hprev, htake, hw,
    hpre, hwb, body, last, ?_, hside.trans hsd.symm, ho.trans hpar.symm, hf.trans hfr.symm,
    hsd.symm, hpar.symm, hfr.symm⟩
  · rw [hsel]
    exact hreg
  · rw [hw, hsender]

end S2

/-! ## 4. The receiver context of a delivered word, keeping the handed version (the source analysis
§7.1) -/

section Context
variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

/-- Parse the completed bits while retaining the actual handed `WordVersion`. -/
def contextOnWord (b : Position 2) (exit : Fin 4)
    (word : WordVersion) (gate head : EntryRef)
    (winner : Fin 4) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label))
    (sender : word.sender = b)
    (bits : word.bits =
      Tile.Construction.Intake.DeliverySource.completedWord code hcode code.tiles.length winner dig
          u) :
    ReceiverContext code :=
  { receiver := Tile.Construction.Model.ServiceInstallLayout.destination (b, exit)
    side := Tile.Construction.Model.ServiceInstallLayout.opp exit
    original := word
    gate := gate
    head := head
    fields := Tile.Construction.Intake.DeliveredContext.deliveredInput hcode winner dig u
    word_eq := bits.trans
      (Tile.Construction.Intake.DeliveredContext.deliveredInput_word hcode winner dig u).symm
    sender_eq := by
      have h : Tile.Construction.Model.ServiceInstallLayout.incoming
          (Tile.Construction.Model.ServiceInstallLayout.destination (b, exit))
          (Tile.Construction.Model.ServiceInstallLayout.opp exit) = (b, exit) :=
        Tile.Construction.Model.ServiceInstallLayout.incoming_destination (b, exit)
      change word.sender = (Tile.Construction.Model.ServiceInstallLayout.incoming
        (Tile.Construction.Model.ServiceInstallLayout.destination (b, exit))
            (Tile.Construction.Model.ServiceInstallLayout.opp exit)).1
      rw [h]
      exact sender
    shape := Tile.Construction.Intake.DeliveredContext.deliveredInput_shape hcode winner dig u
    probe_eq := Tile.Construction.Intake.DeliveredContext.deliveredInput_ds hcode winner dig u }

theorem contextOnWord_original (b : Position 2) (exit : Fin 4)
    (word : WordVersion) (gate head : EntryRef)
    (winner : Fin 4) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label))
    (sender : word.sender = b)
    (bits : word.bits =
      Tile.Construction.Intake.DeliverySource.completedWord code hcode code.tiles.length winner dig
          u) :
    (contextOnWord hcode b exit word gate head winner dig u sender bits).original = word := rfl

theorem contextOnWord_frame (b : Position 2) (exit : Fin 4)
    (word : WordVersion) (gate head : EntryRef)
    (winner : Fin 4) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label))
    (sender : word.sender = b)
    (bits : word.bits =
      Tile.Construction.Intake.DeliverySource.completedWord code hcode code.tiles.length winner dig
          u) :
    (contextOnWord hcode b exit word gate head winner dig u sender bits).firstFrame =
      ⟨Tile.Construction.Intake.Lane.laneCell code.tiles.length (b, exit) 0, exit⟩ :=
  Tile.Construction.Intake.DeliveryGeometry.firstFrame_of_edge _ b exit rfl rfl

/-- Exact `outgoingReceiver.target` equation for the newly built context. -/
theorem contextOnWord_target {hseed : code.seed.length = 1}
    (root : Root) (bay : Fin 3) (before : OutOccurrence)
    (word : WordVersion) (frame : NativeFrame) (head : EntryRef)
    (hO : Tile.Construction.Passes.Out.OutgoingEnvelope.O_at code hcode hseed root bay before)
    (target : before.source.handoff before.frame = some (.q6 word true frame))
    (winner : Fin 4) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label))
    (sender : word.sender = root.word.sender)
    (bits : word.bits =
      Tile.Construction.Intake.DeliverySource.completedWord code hcode code.tiles.length winner dig
          u) :
    let exit := Tile.Construction.Model.ServiceInstallLayout.exitSide
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex root.side) bay
    let r := contextOnWord hcode root.word.sender exit word before.ref head winner dig u sender
      bits
    before.source.handoff before.frame = some (.q6 r.original true r.firstFrame) := by
  dsimp only
  have hf := Tile.Construction.Intake.DeliveryGeometry.q6_frame hO target
  have hr := contextOnWord_frame hcode root.word.sender
    (Tile.Construction.Model.ServiceInstallLayout.exitSide
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex root.side) bay)
    word before.ref head winner dig u sender bits
  rw [contextOnWord_original, hr, ← hf]
  exact target

end Context

/-! ## 5. The seed input has the R5 shape (the source analysis §8) -/

section SeedShape
variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe)

theorem seedInput_shape (n r : Nat) (d : Fin 4) (hn : code.tiles.length = n) :
    Tile.Construction.Model.PayloadScale.R5Shape n
      (Tile.Construction.Seed.Input.seedInput code hcode n r d hn).counter0
      (Tile.Construction.Seed.Input.seedInput code hcode n r d hn).fields
      (Tile.Construction.Seed.Input.seedInput code hcode n r d hn).body
      (Tile.Construction.Seed.Input.seedInput code hcode n r d hn).ds := by
  let I := Tile.Construction.Seed.Input.seedInput code hcode n r d hn
  have hc0 : I.counter0.length = (Tile.Construction.Model.Scale.widths n).1 := by
    change (Tile.Construction.Seed.Input.seedC0 n).length = _
    apply Tile.Construction.Passes.Cbp.RawOffered.seedCB_width n
    have h := Tile.Construction.Seed.Input.seedCB_cons n
    rw [h]
    exact List.mem_cons_self
  have hfw : ∀ f ∈ I.fields, f.2.length = (Tile.Construction.Model.Scale.widths n).1 := by
    intro f hf
    change f ∈ (seedCB n).tail.map (fun x => (false, x)) at hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    exact Tile.Construction.Passes.Cbp.RawOffered.seedCB_width n (List.mem_of_mem_tail hx)
  have hds : I.ds.length = (Tile.Construction.Model.Scale.widths n).2 := by
    change (seedProbe n).length = _
    rw [Tile.Construction.Seed.MacroSeedWord.seedProbe,
        Tile.Construction.Model.Params.paddedBitsLE_length]
  have hfc := I.fields_length
  have hfull := I.full_length
  rw [Tile.Construction.Model.PayloadScale.deliveredWord_length _ _ _ _ _ _ _ _ hfw,
    hc0, hfc, hds, Tile.Construction.Model.PayloadScale.r5C_add_two] at hfull
  unfold Tile.Construction.Model.Scale.wordLengthR5 Tile.Construction.Model.Scale.wordLength
      at hfull
  change Tile.Construction.Model.PayloadScale.R5Shape n I.counter0 I.fields I.body I.ds
  refine ⟨hc0, hfc, hfw, ?_, hds⟩
  omega

end SeedShape

end

#print axioms admit_birth
#print axioms s1_lift
#print axioms s2_lift
#print axioms s3_lift
#print axioms s4_lift
#print axioms seed_lift
#print axioms root_of_terminal_output
#print axioms s2_root_binding
#print axioms contextOnWord_target
#print axioms seedInput_shape

end Tile.Construction.Select.SeamLifts
