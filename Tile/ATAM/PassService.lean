/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.PassProgramAuthorized
public import Tile.ATAM.AmbientReplay
public import Tile.ATAM.SpatialBlock
public import Tile.Blocks.StatewiseClean
public import Tile.ATAM.PointwiseInvariant

@[expose] public section


/-!
# Pass services and the product world of local controllers (the source analysis §2–§4, §6.2)

`DeclaredPass` classifies every legal step from an active phase and says where
it may land; it does **not** say that a step exists, which moves are the
enabled ones inside the footprint, or which future cells must be protected.
the source analysis §1.1 records that `DeclaredPass` has no `reserve`, `active_frontier` or
`completion` field.  This module adds them in a separate service contract and
assembles the product world the R5 global service invariant is stated over.

## Contents

* `PassService A` (§2.1): the exact enabled frontier of an active phase inside
  `A.mayWrite` (`frontier_exact`), a guarded reserve, a structural work
  obligation (`owesMove`) that forces a nonempty frontier, and demand-specific
  completion to a declared outcome by an explicit placement run.
* `Cursor`, `Family`, `JobMode`, `JobMode.Good`, `Activation` (§2.1): one
  strand is a `PassProgram` cursor (control, ledger, phase); a job is waiting,
  running with backed arguments and a cursor, or retired with a persistent
  receipt.
* `Slot`, `BlockRecord`, `Model`, `World`, `CurrentSpatial`, `WorldAt`, `Inv`
  (§2.2): the product world: one job per slot per macroblock, the observed
  record of every block, and the authenticated publications.
* `unique_spatial_owner` (§4.1): at temperature one an attachment lies in
  exactly one spatial writer, under the current-view containment facts.
* `Serves`, `DispatchExact`, `DispatchUnique` (§4.2) and the reverse direction
  of `DispatchExact` (`canAttach_of_serves`), which is generic.
* `WorldAttachClosed` (§4.3): the statement of `worldAt_attach` as a property
  of a model; `inv_of_finiteProduces` and `inv_of_producible` lift it along
  finite and (given a limit clause) all productions.
* `invariant_of_producible` (§6.2): the generic finite-plus-limit adapter.

## Generic service lemmas

* `PassService.canAttach_of_mem_frontier` / `mem_frontier_of_canAttach`: the
  listed moves are exactly the enabled moves inside the footprint (existence
  and uniqueness of the active step in the footprint);
* `PassService.exists_move_of_owes`: a phase that owes a move has an enabled
  move inside its footprint;
* `PassService.step_not_reserve`: an active step never fills a reserve cell
  outside the footprint;
* `PassService.completion_finiteProduces`: completion is a finite production
  that stays in the footprint;
* `Cursor.step`: a live cursor of a sound program survives every legal step
  from its active phase (phase transition plus ledger frame);
* `Activation.good_running`, `JobMode.good_retired_of_ready`: the activation
  and retirement rules of §4.3;
* `PassProgram.single`, `single_reach`, `single_sound`: the one-pass program
  (every outcome is a result), the form used by the two-block toy.

## Deviations from the proposal text (only what typechecking forced)

* Namespace `Tile.ATAM.R5Service` instead of
  `Tile.Section4.Round3.R5ServiceProposal`, since the file lives in
  `Tile/ATAM`; the four `namespace ... end` blocks of the proposal are merged.
* `Serves`/`DispatchExact`/`DispatchUnique` take the model's `TargetTile` as
  in the proposal; `DispatchUnique` is stated in the proposal's unrestricted
  form and `DispatchUniqueAt` adds the practical `WorldAt`-restricted form
  (§4.2 text).
* `worldAt_attach` is given as the property `WorldAttachClosed`, since the
  proposal gives only its signature (its proof is model-specific).
-/

set_option autoImplicit false

namespace Tile.ATAM.R5Service

open Tile.ATAM Tile.Geometry
open Tile.Construction.Probe.CrossBlock

variable {Label : Type} [DecidableEq Label]

/-- Simulator cells. -/
abbrev Cell := Position 3
/-- Target macroblock indices. -/
abbrev Macro := Position 2
/-- The four sides of a macroblock. -/
abbrev Side := Fin 4
/-- A directed macroblock edge: source block and outgoing side. -/
abbrev Edge := Macro × Side
/-- Simulator tile types. -/
abbrev Tile3 (Label : Type) := TileType 3 (GluePort Label)

/-! ## 1. Cursors and the pass-service contract (§2.1) -/

/-- **A cursor** of a pass program: the current control node, the accumulated
ledger at that node, and the phase of the node's pass. -/
structure Cursor {U : System 3 Label} (P : PassProgram U) where
  /-- Current control node. -/
  control : P.Control
  /-- Accumulated ledger at that node. -/
  ledger : Ledger 3
  /-- Phase of the running pass. -/
  phase : (P.pass control).Phase

/-- A cursor holds at a state: `PassProgram.InPass` (reached control with its
ledger, pass classifier, ledger frame outside the pass's writes). -/
def Cursor.Holds {U : System 3 Label} {P : PassProgram U}
    (c : Cursor P) (st : U.State) : Prop :=
  P.InPass c.control c.ledger c.phase st

/-- **The service contract of a declared pass.**  `frontier q` is the exact
set of enabled moves inside `A.mayWrite` at an active phase `q`; `reserve` is
the protected future material; `owesMove` is a structural work obligation
(not true for every waiting phase) that forces a nonempty frontier;
`completion` is demand-specific: from any active phase, every *feasible*
outcome is reached by an explicit placement run inside the footprint. -/
structure PassService {U : System 3 Label}
    (A : DeclaredPass U) where
  /-- Advertised moves of each phase. -/
  frontier : A.Phase → Finset (Cell × Tile3 Label)
  /-- Every advertised move lies in the checked scope `mayWrite`. -/
  frontier_inside : ∀ q m, m ∈ frontier q → m.1 ∈ A.mayWrite
  /-- Inside `mayWrite`, the enabled moves of an active phase are exactly the
  advertised ones. -/
  frontier_exact : ∀ q st,
    A.done q = none → U.Producible st → A.At q st →
    ∀ p ∈ A.mayWrite, ∀ t,
      U.CanAttach st p t ↔ (p, t) ∈ frontier q
  /-- Protected future cells. -/
  reserve : Set Cell
  /-- Reserve cells are guarded by the pass. -/
  reserve_guarded : ∀ p ∈ reserve, p ∈ A.guard
  /-- Structural work obligation; not true for every waiting phase. -/
  owesMove : A.Phase → Prop
  /-- A phase that owes a move advertises one. -/
  owesMove_nonempty : ∀ q, owesMove q → (frontier q).Nonempty
  /-- Must mean an independently specified permitted outcome,
  e.g. the desired eligible SELECT entry, not "a run exists". -/
  feasible : A.Phase → A.Outcome → Prop
  /-- Demand-specific completion by an explicit run inside the footprint. -/
  completion : ∀ q st o,
    A.done q = none → U.Producible st → A.At q st → feasible q o →
    ∃ (l : List U.Placement) (fin : U.State) (q' : A.Phase),
      U.PlacementRun st l fin ∧
      (∀ m ∈ l, m.position ∈ A.mayWrite) ∧
      A.At q' fin ∧ A.done q' = some o

/-- **A family of strands** for one slot: a program per argument, its
soundness, a service contract per control node, the post-commit controls, the
argument backing, the waiting predicate, and the persistent retirement
receipts (monotone; produced from every ready leaf). -/
structure Family (U : System 3 Label) where
  /-- Arguments (word, side, choice, ...). -/
  Args : Type
  /-- The program run on each argument. -/
  program : Args → PassProgram U
  /-- Its composition obligations. -/
  sound : ∀ a, (program a).Sound
  /-- The service contract of every control node. -/
  service : (a : Args) → (c : (program a).Control) →
    PassService ((program a).pass c)
  /-- Post-commit controls (publication requires commitment). -/
  post : (a : Args) → (program a).Control → Prop
  /-- Physical backing of the arguments. -/
  argsBacked : Args → U.State → Prop
  /-- The waiting predicate. -/
  idle : U.State → Prop
  /-- Persistent receipt of a retired strand. -/
  finished : (a : Args) → (program a).Result → U.State → Prop
  /-- Receipts persist under growth. -/
  finished_mono : ∀ a r {x y : U.State},
    Configuration.IsSubconfiguration x.1 y.1 →
    finished a r x → finished a r y
  /-- A ready leaf produces the receipt. -/
  retire : ∀ a r st, U.Producible st →
    (program a).Ready r st → finished a r st

/-- The three modes of a job. -/
inductive JobMode {U : System 3 Label} (F : Family U) where
  | waiting
  | running (a : F.Args) (cursor : Cursor (F.program a))
  | retired (a : F.Args) (result : (F.program a).Result)

/-- **The coherence of one job with the physical state.**  A running job has
backed arguments, a holding cursor at an active phase, commit authorization
at post-commit controls, and its reserve outside the running footprint is in
the ledger's vacant set. -/
def JobMode.Good {U : System 3 Label} (F : Family U)
    (Committed : U.State → Prop) : JobMode F → U.State → Prop
  | .waiting, st => F.idle st
  | .running a c, st =>
      F.argsBacked a st ∧ c.Holds st ∧
      ((F.program a).pass c.control).done c.phase = none ∧
      (F.post a c.control → Committed st) ∧
      (∀ p ∈ (F.service a c.control).reserve,
        p ∉ ((F.program a).pass c.control).mayWrite → p ∈ c.ledger.vacant)
  | .retired a r, st => F.finished a r st

/-- The payload needed to start a newly activated strand. -/
structure Activation {U : System 3 Label} (F : Family U)
    (Committed : U.State → Prop) (st : U.State) where
  /-- The arguments. -/
  args : F.Args
  /-- Their physical backing. -/
  backed : F.argsBacked args st
  /-- The actual entry cut of the first pass. -/
  entry : ((F.program args).pass (F.program args).first).entry.Holds st
  /-- The initial ledger holds. -/
  ledger : (F.program args).init.Holds st.1
  /-- Initial authorization. -/
  authorized : F.post args (F.program args).first → Committed st

/-! ## 2. The product world (§2.2) -/

/-- Service slots of one macroblock. -/
inductive Slot (auxCount : ℕ) where
  | intake (side : Side)
  | centre
  | selected
  | dispatch
  | outgoing (chain : Fin 3)
  | aux (kind : Fin auxCount)
  deriving DecidableEq

/-- The observed record of one macroblock. -/
structure BlockRecord (Payload TargetTile : Type) where
  /-- Seed block. -/
  seed : Bool
  /-- Authenticated input per side. -/
  input : Side → Option Payload
  /-- Race winner. -/
  winner : Option Side
  /-- SELECT decision (winning side, table entry). -/
  decision : Option (Side × ℕ)
  /-- Decoded target tile. -/
  decoded : Option TargetTile

/-! ### Spatial owners (the source analysis §1–§2)

The spatial owner of a cell (the region whose `Block.Sound`/`JointInv`
content contains it) is a macroblock or a static **handoff interface** of a
delivery edge.  The logical actor that places a tile there is a job of a
macroblock (`Model.Acts`); at a handoff cell the delivered word chooses the
actor, never the owner.  For R5 the handoff of edge `e` owns the Q6SER read
guards `(2,0,0)`, `(2,2,0)` of every column of the delivery along `e`
(`Tile.Construction.Model.ServiceSeam.seam_static_guards`: the only cells both writers can place,
each written exactly once, by the TDN sender or the Q6SER receiver according
to the bit). -/

/-- Static spatial regions of the service invariant. -/
inductive SpatialOwner where
  /-- An ordinary macroblock region. -/
  | block (b : Macro)
  /-- The handoff interface of a delivery edge. -/
  | handoff (e : Edge)
  deriving DecidableEq

/-- The region family of macroblock blocks and handoff blocks. -/
def regionOf (blk : Macro → Block 3 Label) (hand : Edge → Block 3 Label) :
    SpatialOwner → Block 3 Label
  | .block b => blk b
  | .handoff e => hand e

/-- The empty block: owns and reads nothing; its only content is empty. -/
def emptyBlock : Block 3 Label where
  own := ∅
  input := ∅
  exits := ∅
  port := fun _ => ∅
  reach := {fun _ => none}

/-- The empty block is sound. -/
theorem emptyBlock_sound (U : System 3 Label) : (emptyBlock (Label := Label)).Sound U where
  supp y hy _ _ := by
    rw [Set.mem_singleton_iff.mp hy]
  grow _ _ _ hp := hp.elim
  contain _ _ _ _ _ _ hq := hq.elim
  arrive _ _ _ hs := hs.elim
  port_own _ _ _ hs := hs.elim

omit [DecidableEq Label] in
/-- **Macroblocks with empty handoffs**: a compatible macroblock family stays
compatible with every handoff block empty (models without a handoff seam). -/
theorem compatible_regionOf_empty {blk : Macro → Block 3 Label} (h : Compatible blk) :
    Compatible (regionOf blk (fun _ => emptyBlock)) where
  disjoint o o' hne p hp hp' := by
    cases o with
    | handoff e => exact hp.elim
    | block b =>
      cases o' with
      | handoff e => exact hp'.elim
      | block c => exact h.disjoint b c (fun hbc => hne (by rw [hbc])) p hp hp'
  exits_ok o p f hx := by
    cases o with
    | handoff e => exact hx.elim
    | block c =>
      obtain ⟨b, hb, hi⟩ := h.exits_ok c p f hx
      exact ⟨.block b, hb, hi⟩
  port_ok o o' s hs hs' := by
    cases o with
    | handoff e => exact hs.elim
    | block b =>
      cases o' with
      | handoff e => exact hs'.elim
      | block c => exact h.port_ok b c s hs hs'
  arrivals o o' ya yb p t hyb hag hout hin := by
    cases o with
    | handoff e => exact hout.2.1.elim
    | block b =>
      cases o' with
      | handoff e => exact hin.elim
      | block c => exact h.arrivals b c ya yb p t hyb hag hout hin

/-- **Construction data** of a concrete machine: its logical blocks, one
family per slot, and the physical meaning of claims, inputs, SELECT
evidence and publications.  None of these predicates asserts a simulation
conclusion. -/
structure Model (U : System 3 Label) (TargetTile : Type) where
  /-- Number of auxiliary slots. -/
  auxCount : ℕ
  /-- Delivered words. -/
  Payload : Type
  /-- Ordinary macroblock regions (handoff cells removed from `own`). -/
  blk : Macro → Block 3 Label
  /-- Static handoff-interface regions, one per delivery edge. -/
  handoffBlk : Edge → Block 3 Label
  /-- Compatibility of the full static partition. -/
  compatible : Compatible (regionOf blk handoffBlk)
  /-- One strand family per slot. -/
  family : (b : Macro) → Slot auxCount → Family U
  /-- A job in a given mode may act on a handoff cell of an edge (the relation
  may read the job's arguments, hence the delivered word). -/
  handoffActor : (b : Macro) → (s : Slot auxCount) → JobMode (family b s) → Cell → Edge → Prop
  /-- Every declared handoff action lands in that edge's interface. -/
  handoffActor_mem : ∀ b s (j : JobMode (family b s)) p e,
    handoffActor b s j p e → p ∈ (handoffBlk e).own
  /-- Centre (claim) cell. -/
  centre : Macro → Cell
  /-- Claim tile of each side. -/
  claimTile : Macro → Side → Tile3 Label
  /-- Seed blocks. -/
  seedBlock : Macro → Prop
  /-- Enumerated seed inputs. -/
  seedInput : Macro → Side → Payload → Prop
  /-- Complete keyed input receipt. -/
  inputAt : Macro → Side → Payload → U.State → Prop
  /-- Physical SELECT take/readout evidence. -/
  selectEvidence : Macro → Side → Payload → ℕ → TargetTile →
    U.State → Prop
  /-- Destination block of an edge. -/
  destination : Edge → Macro
  /-- Receiving side of an edge. -/
  receivingSide : Edge → Side
  /-- Delivery corridor cells of an edge. -/
  deliveryCells : Edge → Finset Cell
  /-- Complete keyed publication receipt. -/
  publishedAt : Edge → Payload → U.State → Prop
  /-- Syntactic product-state grammar, including sleeping/loser jobs,
  winner-only activation, SELECT outcomes and spawn/join wiring. -/
  protocol : (b : Macro) → BlockRecord Payload TargetTile →
    ((s : Slot auxCount) → JobMode (family b s)) → Prop

namespace Model

variable {U : System 3 Label} {TargetTile : Type}

/-- The static region of a spatial owner. -/
abbrev region (M : Model U TargetTile) : SpatialOwner → Block 3 Label :=
  regionOf M.blk M.handoffBlk

/-- **The job `(b, s)` in mode `j` is authorized to place at `p`**, whose
spatial owner is `o`: an ordinary cell of its own macroblock, or a handoff cell
selected by the model's actor relation. -/
def Acts (M : Model U TargetTile) (b : Macro) (s : Slot M.auxCount)
    (j : JobMode (M.family b s)) (p : Cell) : SpatialOwner → Prop
  | .block c => c = b ∧ p ∈ (M.blk b).own
  | .handoff e => M.handoffActor b s j p e

/-- An authorized cell lies in its owner's region. -/
theorem acts_mem {M : Model U TargetTile} {b : Macro} {s : Slot M.auxCount}
    {j : JobMode (M.family b s)} {p : Cell} {o : SpatialOwner} (h : M.Acts b s j p o) :
    p ∈ (M.region o).own := by
  cases o with
  | block c =>
      obtain ⟨rfl, hp⟩ := h
      exact hp
  | handoff e => exact M.handoffActor_mem b s j p e h

/-- An ordinary cell of the job's own macroblock is authorized. -/
theorem acts_macro_of_mem_own {M : Model U TargetTile} {b : Macro} {s : Slot M.auxCount}
    {j : JobMode (M.family b s)} {p : Cell} (hp : p ∈ (M.blk b).own) :
    M.Acts b s j p (.block b) :=
  ⟨rfl, hp⟩

end Model

/-- A world: records, jobs and publications. -/
structure World {U : System 3 Label} {TargetTile : Type}
    (M : Model U TargetTile) where
  /-- Observed records. -/
  obs : Macro → BlockRecord M.Payload TargetTile
  /-- One job per slot per block. -/
  jobs : (b : Macro) → (s : Slot M.auxCount) → JobMode (M.family b s)
  /-- Authenticated publications. -/
  publications : Edge → Option M.Payload

/-- Current-view counterpart of the spatial facts used by `owner_of_bond`,
for any owner index. -/
structure CurrentSpatial (U : System 3 Label) {ι : Type*}
    (blk : ι → Block 3 Label)
    (X : RawAssembly 3 (GluePort Label)) : Prop where
  /-- The joint invariant. -/
  joint : JointInv blk X
  /-- Exposures of owned tiles into foreign vacant cells are declared exits. -/
  contain : ∀ b p f (a t : Tile3 Label),
    Position.translate f.step p ∈ (blk b).own →
    X (Position.translate f.step p) = some a →
    X p = none → p ∉ (blk b).own → t ∈ U.tileSet →
    0 < bondStrength U.glue.interactionLaw t a f →
    (p, f) ∈ (blk b).exits
  /-- Owned tiles are port tiles. -/
  port : ∀ b p t, p ∈ (blk b).own → X p = some t →
    t ∈ (blk b).port p

/-- **Current spatial facts with empty handoffs**: the facts of a macroblock
family lift to the region family with every handoff block empty. -/
theorem currentSpatial_regionOf_empty {U : System 3 Label} {blk : Macro → Block 3 Label}
    {X : RawAssembly 3 (GluePort Label)} (h : CurrentSpatial U blk X) :
    CurrentSpatial U (regionOf blk (fun _ => emptyBlock)) X where
  joint := by
    refine ⟨fun q a hq => ?_, fun o => ?_⟩
    · obtain ⟨c, hc⟩ := h.joint.1 q a hq
      exact ⟨.block c, hc⟩
    · cases o with
      | block c => exact h.joint.2 c
      | handoff e =>
          refine ⟨fun _ => none, rfl, fun q hq => ?_⟩
          rcases hq with hq | hq <;> exact hq.elim
  contain o p f a t hown := by
    cases o with
    | block c => exact h.contain c p f a t hown
    | handoff e => exact hown.elim
  port o p t hown := by
    cases o with
    | block c => exact h.port c p t hown
    | handoff e => exact hown.elim

/-- **The world is realized at a state.** -/
structure WorldAt {U : System 3 Label} {TargetTile : Type} {scale : ℕ+}
    (R : Blocks.Representation 3 2 scale (Tile3 Label) TargetTile)
    (slice : Blocks.SliceEmbedding 2 3)
    (M : Model U TargetTile) (w : World M) (st : U.State) : Prop where
  spatial : CurrentSpatial U M.region st.1
  protocol : ∀ b, M.protocol b (w.obs b) (w.jobs b)
  jobs : ∀ b s,
    JobMode.Good (M.family b s)
      (fun x => R.represented slice x.1 b ≠ none) (w.jobs b s) st

  seed_exact : ∀ b, (w.obs b).seed = true ↔ M.seedBlock b
  decode_exact : ∀ b, (w.obs b).decoded = R.represented slice st.1 b
  claim_exact : ∀ b s,
    (w.obs b).winner = some s ↔ st.1 (M.centre b) = some (M.claimTile b s)
  centre_types : ∀ b t, st.1 (M.centre b) = some t →
    M.seedBlock b ∨ ∃ s, t = M.claimTile b s

  input_exact : ∀ b s v,
    (w.obs b).input s = some v ↔ M.inputAt b s v st
  input_provenance : ∀ b s v, (w.obs b).input s = some v →
    M.seedInput b s v ∨ ∃ e,
      M.destination e = b ∧ M.receivingSide e = s ∧
      w.publications e = some v

  publication_exact : ∀ e v,
    w.publications e = some v ↔ M.publishedAt e v st
  publication_authorized : ∀ e v, w.publications e = some v →
    R.represented slice st.1 e.1 ≠ none

  nonseed_commit : ∀ b t,
    (w.obs b).decoded = some t → ¬ M.seedBlock b →
    ∃ s v r,
      (w.obs b).winner = some s ∧ (w.obs b).input s = some v ∧
      (w.obs b).decision = some (s, r) ∧
      M.selectEvidence b s v r t st

/-- **The global service invariant**: a realized world, and occupied-cell
sponsorship (the local form of clean mapping).  Cleanliness is recorded as a
local sponsorship invariant, not as a conclusion assumed for all producible
assemblies. -/
def Inv {U : System 3 Label} {TL : Type} [DecidableEq TL] {scale : ℕ+}
    (R : Blocks.Representation 3 2 scale (Tile3 Label)
      (TileType 2 (GluePort TL)))
    (slice : Blocks.SliceEmbedding 2 3)
    (M : Model U (TileType 2 (GluePort TL))) (st : U.State) : Prop :=
  (∃ w : World M, WorldAt R slice M w st) ∧
    System.StatewiseHolds U
      (Tile.Blocks.DynamicalObligations.BlockNearRepresented
        R slice U) st

/-! ## 3. Service lemmas -/

namespace PassService

variable {U : System 3 Label} {A : DeclaredPass U} (Sv : PassService A)

/-- An advertised move of an active phase is enabled. -/
theorem canAttach_of_mem_frontier {q : A.Phase} {st : U.State}
    (hdone : A.done q = none) (hprod : U.Producible st) (hat : A.At q st)
    {p : Cell} {t : Tile3 Label} (hm : (p, t) ∈ Sv.frontier q) :
    U.CanAttach st p t :=
  (Sv.frontier_exact q st hdone hprod hat p (Sv.frontier_inside q _ hm) t).2 hm

/-- **Uniqueness in the footprint**: an enabled move inside `mayWrite` of an
active phase is an advertised one. -/
theorem mem_frontier_of_canAttach {q : A.Phase} {st : U.State}
    (hdone : A.done q = none) (hprod : U.Producible st) (hat : A.At q st)
    {p : Cell} {t : Tile3 Label} (hp : p ∈ A.mayWrite) (h : U.CanAttach st p t) :
    (p, t) ∈ Sv.frontier q :=
  (Sv.frontier_exact q st hdone hprod hat p hp t).1 h

/-- **Existence of the active step**: a phase that owes a move has an enabled
move inside its footprint. -/
theorem exists_move_of_owes {q : A.Phase} {st : U.State}
    (hdone : A.done q = none) (hprod : U.Producible st) (hat : A.At q st)
    (howes : Sv.owesMove q) :
    ∃ p t, p ∈ A.mayWrite ∧ U.CanAttach st p t := by
  obtain ⟨⟨p, t⟩, hm⟩ := Sv.owesMove_nonempty q howes
  exact ⟨p, t, Sv.frontier_inside q _ hm, Sv.canAttach_of_mem_frontier hdone hprod hat hm⟩

/-- **Reserve protection**: an enabled move of an active phase at an admitted
state never lands on a reserve cell outside the footprint. -/
theorem step_not_reserve {q : A.Phase} {st : U.State}
    (hdone : A.done q = none) (hprod : A.Admitted st) (hat : A.At q st)
    {p : Cell} {t : Tile3 Label} (h : U.CanAttach st p t)
    (hres : p ∈ Sv.reserve) : p ∈ A.mayWrite := by
  rcases A.step_guard q st p t hdone hprod hat h with hp | hp
  · exact hp
  · exact absurd (Sv.reserve_guarded p hres) hp

/-- **Completion is a finite production inside the footprint.** -/
theorem completion_finiteProduces {q : A.Phase} {st : U.State} {o : A.Outcome}
    (hdone : A.done q = none) (hprod : U.Producible st) (hat : A.At q st)
    (hfeas : Sv.feasible q o) :
    ∃ fin q', U.FiniteProduces st fin ∧ A.At q' fin ∧ A.done q' = some o := by
  obtain ⟨l, fin, q', hrun, -, hat', hdone'⟩ := Sv.completion q st o hdone hprod hat hfeas
  exact ⟨fin, q', System.PlacementRun.toFiniteProduces U hrun, hat', hdone'⟩

end PassService

/-! ## 4. Cursors, activation and retirement -/

/-- **A live cursor survives one legal step from an admitted state** of a sound
program (source admission is external evidence, `DeclaredPass.Admitted`): the running
pass classifies the step (`phase_of_step`) and the ledger frame is preserved
(`frame_step` with `Sound.guard`). -/
theorem Cursor.step {U : System 3 Label} {P : PassProgram U} (hs : P.Sound)
    (c : Cursor P) {st st' : U.State} (hprod : (P.pass c.control).Admitted st)
    (hc : c.Holds st) (hdone : (P.pass c.control).done c.phase = none)
    (hstep : U.OneStep st st') :
    ∃ q', (⟨c.control, c.ledger, q'⟩ : Cursor P).Holds st' := by
  obtain ⟨hreach, hat, hF⟩ := hc
  obtain ⟨q', hat'⟩ := (P.pass c.control).phase_of_step c.phase st st' hdone hprod hat hstep
  exact ⟨q', hreach, hat',
    (P.pass c.control).frame_step hdone hprod hat (hs.guard _ _ hreach) hF hstep⟩

/-- **Activation starts a running job** at the first control, the initial
ledger and the start phase, provided the start phase is active and the
reserve outside the first footprint is in the initial vacant set. -/
theorem Activation.good_running {U : System 3 Label} {F : Family U}
    {Committed : U.State → Prop} {st : U.State} (act : Activation F Committed st)
    (hprod : U.Producible st)
    (hstart : ((F.program act.args).pass (F.program act.args).first).done
      ((F.program act.args).pass (F.program act.args).first).start = none)
    (hres : ∀ p ∈ (F.service act.args (F.program act.args).first).reserve,
      p ∉ ((F.program act.args).pass (F.program act.args).first).mayWrite →
      p ∈ (F.program act.args).init.vacant) :
    JobMode.Good F Committed
      (.running act.args ⟨(F.program act.args).first, (F.program act.args).init,
        ((F.program act.args).pass (F.program act.args).first).start⟩) st :=
  ⟨act.backed, ⟨PassProgram.Reach.first,
      ((F.program act.args).pass (F.program act.args).first).start_at st hprod act.entry,
      act.ledger.frame _⟩, hstart, act.authorized, hres⟩

/-- **Retirement**: a ready leaf gives a good retired job. -/
theorem JobMode.good_retired_of_ready {U : System 3 Label} {F : Family U}
    {Committed : U.State → Prop} {st : U.State} (a : F.Args) (r : (F.program a).Result)
    (hprod : U.Producible st) (hready : (F.program a).Ready r st) :
    JobMode.Good F Committed (.retired a r) st :=
  F.retire a r st hprod hready

/-- Retired jobs stay good under growth. -/
theorem JobMode.good_retired_mono {U : System 3 Label} {F : Family U}
    {Committed : U.State → Prop} {x y : U.State} (a : F.Args) (r : (F.program a).Result)
    (hsub : Configuration.IsSubconfiguration x.1 y.1)
    (h : JobMode.Good F Committed (.retired a r) x) :
    JobMode.Good F Committed (.retired a r) y :=
  F.finished_mono a r hsub h

/-! ## 5. The one-pass program -/

/-- **The one-pass program**: a single control node whose every outcome is a
final result. -/
def PassProgram.single {U : System 3 Label} (A : DeclaredPass U) (init : Ledger 3) :
    PassProgram U where
  Control := Unit
  Result := A.Outcome
  pass _ := A
  first := ()
  init := init
  next _ o := Sum.inr o
  rank _ := 0
  rank_next _ _ _ h := by cases h

/-- A program whose every seam is final reaches only its first control, with
the initial ledger. -/
theorem PassProgram.reach_init_of_final {U : System 3 Label} (P : PassProgram U)
    (hfinal : ∀ c o c', P.next c o ≠ Sum.inl c') {c : P.Control} {L : Ledger 3}
    (h : P.Reach c L) : L = P.init := by
  induction h with
  | first => rfl
  | step o _ hnext _ => exact absurd hnext (hfinal _ _ _)

/-- The only reachable control of a one-pass program carries the initial
ledger. -/
theorem PassProgram.single_reach {U : System 3 Label} {A : DeclaredPass U}
    {init : Ledger 3} {c : Unit} {L : Ledger 3}
    (h : (PassProgram.single A init).Reach c L) : L = init :=
  PassProgram.reach_init_of_final _ (fun _ _ _ => Sum.inr_ne_inl) h

/-- **Soundness of a one-pass program**: the initial ledger covers the entry
need, and its vacant cells outside the footprint are guarded. -/
theorem PassProgram.single_sound {U : System 3 Label} {A : DeclaredPass U}
    {init : Ledger 3} (hcov : init.Covers A.entry.need)
    (hguard : ∀ p ∈ init.vacant, p ∉ A.mayWrite → p ∈ A.guard) :
    (PassProgram.single A init).Sound where
  covers c L h := by
    rw [PassProgram.single_reach h]
    exact hcov
  guard c L h := by
    rw [PassProgram.single_reach h]
    exact hguard
  port c o c' h := absurd h Sum.inr_ne_inl

/-! ## 6. Owner existence from a physical bond (§4.1) -/

/-- **Unique spatial writer of an attachment.**  At temperature one an
attachment has a positively bonding occupied neighbor; the joint invariant
names the neighbor's writer; if that writer does not own the target cell the
bond crosses a declared exit (`contain`), and `exits_ok` names the receiving
writer.  Disjointness gives uniqueness. -/
theorem unique_spatial_owner {ι : Type*}
    (U : System 3 Label) (hτ : U.temperature = 1)
    (blk : ι → Block 3 Label) (hfam : Compatible blk)
    (st : U.State) (hsp : CurrentSpatial U blk st.1)
    (p : Cell) (t : Tile3 Label) (hcan : U.CanAttach st p t) :
    ∃! b, p ∈ (blk b).own := by
  have hen : EnabledAt 1 U.glue.interactionLaw st.1 p t := by
    simpa only [hτ] using hcan.2
  obtain ⟨hvac, f, a, hqa, hbond⟩ :=
    (PrivateBondTable.enabledAt_one_iff_exists_positive_neighbor
      _ _ p t).1 hen
  have hex : ∃ b, p ∈ (blk b).own := by
    obtain ⟨c, hqc⟩ := hsp.joint.1 _ a hqa
    by_cases hpc : p ∈ (blk c).own
    · exact ⟨c, hpc⟩
    · obtain ⟨b, hpb, _⟩ := hfam.exits_ok c p f
        (hsp.contain c p f a t hqc hqa hvac hpc hcan.1 hbond)
      exact ⟨b, hpb⟩
  obtain ⟨b, hb⟩ := hex
  refine ⟨b, hb, ?_⟩
  intro c hc
  by_contra hcb
  exact hfam.disjoint c b hcb p hc hb

/-! ## 7. Service coverage (§4.2) -/

section Dispatch

variable {U : System 3 Label} {TargetTile : Type}

/-- Job `(b, s)` serves the move `(p, t)`: it is running, it is authorized at
`p` with spatial owner `o` (`Model.Acts`: an ordinary cell of `b`, or a handoff
cell chosen by the delivered word; the logical actor and the spatial owner may
differ, the source analysis §4), and the move is advertised by its current phase. -/
def Serves (M : Model U TargetTile) (w : World M)
    (b : Macro) (s : Slot M.auxCount) (p : Cell) (t : Tile3 Label) : Prop :=
  ∃ (a : (M.family b s).Args)
    (c : Cursor ((M.family b s).program a))
    (o : SpatialOwner),
    w.jobs b s = JobMode.running a c ∧
    M.Acts b s (JobMode.running a c) p o ∧
    (p, t) ∈ ((M.family b s).service a c.control).frontier c.phase

/-- A running job on an ordinary cell of its own macroblock serves an
advertised move (the migration form of the former ownership conjunct). -/
theorem serves_of_own {M : Model U TargetTile} {w : World M} {b : Macro}
    {s : Slot M.auxCount} {p : Cell} {t : Tile3 Label} (a : (M.family b s).Args)
    (c : Cursor ((M.family b s).program a)) (hjob : w.jobs b s = JobMode.running a c)
    (hp : p ∈ (M.blk b).own)
    (hm : (p, t) ∈ ((M.family b s).service a c.control).frontier c.phase) :
    Serves M w b s p t :=
  ⟨a, c, .block b, hjob, Model.acts_macro_of_mem_own hp, hm⟩

/-- Align a served move's hidden spatial owner with a known owner, using
static disjointness. This preserves the logical actor at handoff cells. -/
theorem Serves.with_owner {M : Model U TargetTile} {w : World M} {b : Macro}
    {s : Slot M.auxCount} {p : Cell} {t : Tile3 Label}
    (h : Serves M w b s p t) {o : SpatialOwner} (ho : p ∈ (M.region o).own) :
    ∃ (a : (M.family b s).Args) (c : Cursor ((M.family b s).program a)),
      w.jobs b s = JobMode.running a c ∧
      M.Acts b s (JobMode.running a c) p o ∧
      (p, t) ∈ ((M.family b s).service a c.control).frontier c.phase := by
  obtain ⟨a, c, o', hjob, hacts, hfront⟩ := h
  have hoo : o' = o := by
    by_contra hne
    exact M.compatible.disjoint o' o hne p (Model.acts_mem hacts) ho
  cases hoo
  exact ⟨a, c, hjob, hacts, hfront⟩

/-- **A served ordinary cell names its block**: if the served cell is an
ordinary cell of `c`, the serving job is a job of `c` (full static
disjointness; a handoff actor never serves an ordinary cell). -/
theorem Serves.eq_of_own {M : Model U TargetTile} {w : World M} {b : Macro}
    {s : Slot M.auxCount} {p : Cell} {t : Tile3 Label} (h : Serves M w b s p t) {c : Macro}
    (hc : p ∈ (M.blk c).own) : b = c := by
  obtain ⟨_, _, o, _, hacts, _⟩ := h
  cases o with
  | block c' =>
      obtain ⟨-, hp⟩ := hacts
      by_contra hne
      exact M.compatible.disjoint (.block b) (.block c) (fun h => hne (SpatialOwner.block.inj h))
        p hp hc
  | handoff e =>
      exact absurd hc (M.compatible.disjoint (.handoff e) (.block c) (fun h => by cases h) p
        (M.handoffActor_mem _ _ _ _ _ hacts))

/-- New global classifier target; its forward direction is not supplied
by the existing PassProgram or CrossBlock theorems. -/
def DispatchExact {scale : ℕ+}
    (R : Blocks.Representation 3 2 scale (Tile3 Label) TargetTile)
    (slice : Blocks.SliceEmbedding 2 3)
    (M : Model U TargetTile) : Prop :=
  ∀ st, U.Producible st → ∀ w, WorldAt R slice M w st →
    ∀ p t, U.CanAttach st p t ↔ ∃ b s, Serves M w b s p t

/-- The unrestricted uniqueness target (a stronger optional form). -/
def DispatchUnique (M : Model U TargetTile) : Prop :=
  ∀ w b s b' s' p t,
    Serves M w b s p t → Serves M w b' s' p t →
    b = b' ∧ s = s'

/-- The practical uniqueness target, restricted to realized worlds. -/
def DispatchUniqueAt {scale : ℕ+}
    (R : Blocks.Representation 3 2 scale (Tile3 Label) TargetTile)
    (slice : Blocks.SliceEmbedding 2 3)
    (M : Model U TargetTile) : Prop :=
  ∀ st w, U.Producible st → WorldAt R slice M w st → ∀ b s b' s' p t,
    Serves M w b s p t → Serves M w b' s' p t →
    b = b' ∧ s = s'

/-- **The reverse direction of `DispatchExact`** is generic: a served move is
enabled, by the stored running cursor, `frontier_inside` and
`frontier_exact`. -/
theorem canAttach_of_serves {scale : ℕ+}
    {R : Blocks.Representation 3 2 scale (Tile3 Label) TargetTile}
    {slice : Blocks.SliceEmbedding 2 3} {M : Model U TargetTile} {w : World M}
    {st : U.State} (hprod : U.Producible st) (hw : WorldAt R slice M w st)
    {b : Macro} {s : Slot M.auxCount} {p : Cell} {t : Tile3 Label}
    (h : Serves M w b s p t) : U.CanAttach st p t := by
  obtain ⟨a, c, -, hjob, -, hm⟩ := h
  have hgood := hw.jobs b s
  rw [hjob] at hgood
  obtain ⟨-, ⟨-, hat, -⟩, hdone, -, -⟩ := hgood
  exact ((M.family b s).service a c.control).canAttach_of_mem_frontier hdone hprod hat hm

/-- `DispatchExact` reduces to its forward direction. -/
theorem dispatchExact_of_forward {scale : ℕ+}
    {R : Blocks.Representation 3 2 scale (Tile3 Label) TargetTile}
    {slice : Blocks.SliceEmbedding 2 3} {M : Model U TargetTile}
    (hfwd : ∀ st, U.Producible st → ∀ w, WorldAt R slice M w st →
      ∀ p t, U.CanAttach st p t → ∃ b s, Serves M w b s p t) :
    DispatchExact R slice M := by
  intro st hprod w hw p t
  refine ⟨hfwd st hprod w hw p t, ?_⟩
  rintro ⟨b, s, h⟩
  exact canAttach_of_serves hprod hw h

end Dispatch

/-! ## 8. One physical step and all productions (§4.3, §6.2) -/

/-- **The finite-plus-limit invariant adapter** (§6.2): an invariant holding at
the seed, closed under producible steps, and closed under omega limits of
sequences on which it holds, holds on every producible state. -/
theorem invariant_of_producible
    (U : System 3 Label) (I : U.State → Prop)
    (hseed : I U.seedState)
    (hstep : ∀ {x y : U.State}, U.Producible x →
      I x → U.OneStep x y → I y)
    (hlimit : ∀ run : U.OmegaSequence U.seedState,
      (∀ n, I (run.state n)) → I (run.limitState U))
    {st : U.State} (hst : U.Producible st) : I st := by
  have hfinite : ∀ {x : U.State},
      U.FiniteProduces U.seedState x → I x := by
    intro x hx
    change Relation.ReflTransGen U.OneStep U.seedState x at hx
    induction hx with
    | refl => exact hseed
    | @tail a b ha hab ih =>
        exact hstep (System.FiniteProduces.toProduces U ha) ih hab
  rcases hst with hfin | ⟨run, hres⟩
  · exact hfinite hfin
  · subst hres
    exact hlimit run (fun n =>
      hfinite (System.omega_stage_finiteProduces U run n))

section Attach

variable {U : System 3 Label} {TL : Type} [DecidableEq TL] {scale : ℕ+}

/-- **`worldAt_attach` as a property of a model** (§4.3): from a producible
state satisfying the global invariant, every attachment yields a state
satisfying it again. -/
def WorldAttachClosed
    (R : Blocks.Representation 3 2 scale (Tile3 Label) (TileType 2 (GluePort TL)))
    (slice : Blocks.SliceEmbedding 2 3)
    (M : Model U (TileType 2 (GluePort TL))) : Prop :=
  ∀ st, U.Producible st → Inv R slice M st →
    ∀ p t (hcan : U.CanAttach st p t), Inv R slice M (U.attachState st p t hcan)

/-- A closed invariant holds on every finite production from the seed. -/
theorem inv_of_finiteProduces
    {R : Blocks.Representation 3 2 scale (Tile3 Label) (TileType 2 (GluePort TL))}
    {slice : Blocks.SliceEmbedding 2 3} {M : Model U (TileType 2 (GluePort TL))}
    (hseed : Inv R slice M U.seedState) (hclosed : WorldAttachClosed R slice M)
    {st : U.State} (hst : U.FiniteProduces U.seedState st) : Inv R slice M st := by
  change Relation.ReflTransGen U.OneStep U.seedState st at hst
  induction hst with
  | refl => exact hseed
  | @tail a b ha hab ih =>
      obtain ⟨p, t, hcan, rfl⟩ := (U.oneStep_iff_exists_canAttach a b).1 hab
      exact hclosed a (System.FiniteProduces.toProduces U ha) ih p t hcan

/-- A closed invariant with a limit clause holds on every producible state. -/
theorem inv_of_producible
    {R : Blocks.Representation 3 2 scale (Tile3 Label) (TileType 2 (GluePort TL))}
    {slice : Blocks.SliceEmbedding 2 3} {M : Model U (TileType 2 (GluePort TL))}
    (hseed : Inv R slice M U.seedState) (hclosed : WorldAttachClosed R slice M)
    (hlimit : ∀ run : U.OmegaSequence U.seedState,
      (∀ n, Inv R slice M (run.state n)) → Inv R slice M (run.limitState U))
    {st : U.State} (hst : U.Producible st) : Inv R slice M st := by
  refine invariant_of_producible U (Inv R slice M) hseed ?_ hlimit hst
  intro x y hx hI hxy
  obtain ⟨p, t, hcan, rfl⟩ := (U.oneStep_iff_exists_canAttach x y).1 hxy
  exact hclosed x hx hI p t hcan

end Attach

end Tile.ATAM.R5Service

#print axioms Tile.ATAM.R5Service.PassService.canAttach_of_mem_frontier
#print axioms Tile.ATAM.R5Service.PassService.mem_frontier_of_canAttach
#print axioms Tile.ATAM.R5Service.PassService.exists_move_of_owes
#print axioms Tile.ATAM.R5Service.PassService.step_not_reserve
#print axioms Tile.ATAM.R5Service.PassService.completion_finiteProduces
#print axioms Tile.ATAM.R5Service.Cursor.step
#print axioms Tile.ATAM.R5Service.Activation.good_running
#print axioms Tile.ATAM.R5Service.JobMode.good_retired_of_ready
#print axioms Tile.ATAM.R5Service.PassProgram.single_sound
#print axioms Tile.ATAM.R5Service.unique_spatial_owner
#print axioms Tile.ATAM.R5Service.emptyBlock_sound
#print axioms Tile.ATAM.R5Service.compatible_regionOf_empty
#print axioms Tile.ATAM.R5Service.currentSpatial_regionOf_empty
#print axioms Tile.ATAM.R5Service.Model.acts_mem
#print axioms Tile.ATAM.R5Service.serves_of_own
#print axioms Tile.ATAM.R5Service.Serves.with_owner
#print axioms Tile.ATAM.R5Service.Serves.eq_of_own
#print axioms Tile.ATAM.R5Service.canAttach_of_serves
#print axioms Tile.ATAM.R5Service.dispatchExact_of_forward
#print axioms Tile.ATAM.R5Service.invariant_of_producible
#print axioms Tile.ATAM.R5Service.inv_of_finiteProduces
#print axioms Tile.ATAM.R5Service.inv_of_producible
