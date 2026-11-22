/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.EnvFromProvenance
public import Tile.Blocks.RepresentedPlace
public import Tile.Simulation.AnchorMacrostep
public import Tile.Simulation.CanonicalCoverage
public import Tile.Simulation.CanonicalRelabelTarget
public import Tile.Construction.Model.Repr
public import Tile.Construction.Native.RetentionHome
public import Tile.Simulation.ProgramData
public import Tile.Construction.Select.Sites
public import Tile.Construction.Head.EvenTemplates

@[expose] public section


/-!
# The R5 witness skeleton: what is still owed for `t1u1_of_witnesses`

`Tile.Section4.Rebuild.t1u1_of_witnesses` turns a family of per-code
`CodeWitness`es on one fixed platform into
`PointwiseUniversalAt platform 1 Tile.Construction.Encoding.GridLayout.slice
FiniteSeedTemperatureOneATAM`. The hostile audit the source analysis found that no constructor of
`CodeWitness` for the real R5/U4 platform exists.  This file states precisely what such a
constructor still owes, after every generic reducer already in the repository
has been applied, and proves that those residuals suffice.

## What is plugged in (proved here, not owed)

* **A0 `programmed`**: the per-code simulator is *defined* as the platform
  programmed with the code's emitted seed list through the existing
  initializer `ProgramData.system` on one fixed numbering
  `PlatformTileIndex platform` (the source analysis §2), so `ProgramsAt` is
  `ProgramData.system_programsAt` (three `rfl`s) and the tile-set equality of
  `TilePlatform.ProgramsAt` is met by construction, not by a stock inclusion
  (audit §2, F2).  Seed validity is the existing `ProgramData.SeedValid`,
  which `ProgramSeedCertificate.checkB_sound` produces from a kernel-checked
  parent certificate.
* **A0 scale/anchor**: the scale is R5's `Tile.Construction.Model.Repr.blockScale n` (P14) and the
  checkpoint anchor is the decoder's centre cell (the race centre, P15/P6).
* **A1 `rangeIn`**: the representation is the §7 decoder with the positional
  entry table of the physical SELECT row (`Tile.Construction.Select.Sites`: a flag carries no
  tile-id bits, the candidate is the flag's ordinal), so `RangeIn` over *all*
  block contents is `CommitLayout.toRepresentation_rangeIn` with
  `Tile.Construction.Select.Sites.cand_mem`; the only input left is that the seed table
  names inventory tiles (`R5CodeData.seed_names`).
* **A4 `clean`**: `DynamicalObligations.mapsCleanly_of_producible` reduces
  cleanliness to statewise sponsorship at the seed and at every attachment.
* **A5 `build`**: `R5RequestStages.anchorBuildOneBlock` (`R5RequestStages`,
  the source analysis) reduces the one-block build to concrete request stages at *finite*
  stages under a *local* checkpoint on the request blocks: `recover` a
  `Refinement` (supporting key with exact word and plan), rank-decreasing
  preparation to a `PreclaimReady` packet, the claim, and rank-decreasing
  commit to the requested decode, every move inside a fixed region and off the
  other vacant anchors.  `LocalRequest.anchorBuildOneBlock` (`R5RequestLift`)
  lifts this to every producible source, omega limits included, by stabilizing
  the request region at one finite stage and replaying the run
  (`PlacementRun.replay`); the anchor gate is `R5CodeData.anchorGate`, and
  `finish_of_demandFrame` (the source analysis §7) restores the global checkpoint.  Only
  one supporting side is needed, so the per-side `SupportedSidedBuildStages`
  is not used (it would strengthen the goal to every side).  The earlier
  abstract `RequestStages` below is kept as a valid adapter but is no longer
  the field: its `Refinement` quantified over all producible states while
  the I2 worlds exist only at finite stages (the source analysis §6), and its abstract
  predicates admitted circular packaging (the source analysis §5.5).
* **A6 `erasure`**: `R5OccurrenceRetention.anchorCoreExists_of_homeInterfacesOcc`
  reduces the retained core to the three support-home interfaces at the
  *occurrence-aware* home `r5HomeOcc` (the position-only route through
  `Tile.Construction.Native.RetentionHome.HomeInterfaces` at the legacy even home was refuted at the
  real native data, `R5HomeGuardRefute.native_not_home_interfaces`; the
  geometric route of `RetentionR5` was separately refuted by TDN re-entry and
  is not used).
* **A7 `commit`**: `C3DecodedCommitStep.paperOneStepCommitSound_of_decodedCommitCanAttachR`
  reduces commit soundness to target legality of a newly decoded tile, and
  `Tile.Construction.Native.CommitLegal.commitLegal_positional` reduces that, through the proved
  first-decode classifier, to the root-pinned seed branch, the take-last
  chronology and authentication at the SELECT take.
* **A8 `live`**: `openFrontierIsLive_of_demandWorld` (this file, the source analysis §4,
  the source analysis §6–§7, the source analysis §4.4–§4.6) reduces liveness to one field
  `demand_world`: a fixed envelope `E(y)` and, at every *finitely* produced
  state, one realized service world in which every raw target demand has a
  running job owing a move with its advertised frontier inside `E(y)`
  (`OwedFrontierWithin`).  The move is `owesMove_nonempty` plus
  `canAttach_of_mem_frontier`; the omega case stabilizes the demand cells and
  the envelope's attachment views at one finite stage before choosing the move
  (`finite_eventually_eq_limitRaw`, `enabledAt_iff_of_sameAttachmentView`), so
  unlocalized finite non-deadlock is never lifted to the limit.  The phase
  decomposition `DemandProgress` (publication, reception, selection, each step
  guarded by the raw demand) produces the field from a finite world producer
  (`demandWorld_of_progress`).  Neither `DispatchExact` nor dispatch
  uniqueness is consumed.
* **A4 step at finite predecessors**: `mapsCleanly_of_finiteStep` needs the
  one-step sponsorship only after finitely produced states (the source analysis §4.3).

## What is owed (the fields of `R5CodeData` and `R5Residuals`)

The data: the size parameter `n`, the emitted seed list with its validity on
the fixed numbering, and the frozen decoder tables.  The propositions: A1 seed naming, A2 seed
image, A3 seed checkpoint, A4 seed/step sponsorship, A5 request refinement stages,
A6 home interfaces, A7 decode-change legality, A8 realized world and demand
invariant.  Each docstring names the BOARD row (P1–P15, I1, I2) that owns it.
The service world (`R5Service.Model`, `WorldAt`) forces the label type of the
platform to live in `Type`, as `PassService` and the real section of
`Tile.Construction.Native.RetentionHome` already do.

## The platform is a parameter

The one fixed R5 tile set is **not constructible in Lean yet**: the family
stocks live on unrelated label types (`Fin 290`, `Fin 1088`, `Fin 7888`, tree
stocks, `CL`, `CL4`, …), the side label maps `κ` of `P7FourSide` are a
generator fact not in Lean, and the frozen U4 recipe (v6/v7d) has deletions,
replacements and shared tiles that no Lean union performs.  So `platform` is a
parameter here, together with one fixed numbering `index` of its tiles.  The
intended definition (`Finset.univ.biUnion` of the installed family stocks over
a finite installed-case index, on one global glue dictionary, with no
unbounded quantity in the index or in a glue; the source analysis §1) and the family stocks
it must equal a union of are recorded in `.tilecc/rebuild/R5-WITNESS-DESIGN.md`.
Nothing in this file depends on any property of `platform` beyond its label
type having decidable equality; all platform facts enter through the per-code
fields.

## Non-vacuity

No field restates a conclusion: `t1u1_of_r5Residuals` is derived, not
assumed; the phase predicates of `DemandProgress` are parameters to be defined
from physical receipts, cursors and words, never as "a successful run exists";
the A5 `Refinement` and `PreclaimReady` are defined concretely in
`R5RequestStages` (support, exact word, authenticated input, claim
enabledness), only the plan phases being controller data.
`R5Residuals.refinement_at_seed` is the A5 gate at one real checkpoint (the
seed) for any legal target request there.
The truth of `demand_world` on the real platform depends on the delivery discipline
of the paper (p. 31): an input superside is created only when the binding set
is nonempty, so a launched block never `HALT`s in SELECT
(`Tile.Construction.Select.Word.select_word_halt` is unreachable after a real launch)
and the winner's RET-to-readout chain always owes its next move
(`selection_step`); branches without demand may legitimately stop.  The truth
of `r5_blockNearRepresented_step`, `demand_world` and `stages` depends on the global
service invariant (I2); the truth of `home_interfaces` on the R5 transit
census (I2).  These are recorded as risks, not discharged.
-/

set_option autoImplicit false

namespace Tile.Construction.Model.Witness

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Native.CommitDecoder

universe u

variable {L : Type} [DecidableEq L]

/-! ## A0/A1: the per-code data -/

/-- **The per-code construction data (A0 and the A1 input).**

The seed is an emitted placement list (`ProgramData.seed`; the other two
fields of `ProgramData` are unused here, `decodeSeed_eq_of_seed_eq`) decoded
through the fixed numbering `index`, valid in the sense of
`ProgramData.SeedValid` (P13).  The scale is R5's `Tile.Construction.Model.Repr.blockScale n` (P14).
The representation is the §7 decoder (`Tile.Construction.Native.CommitLegal.positionalLayout`) on
the frozen R5 tables: centre cell, seed table, side gate, the SELECT commit cells of
`Tile.Construction.Select.Sites` (`4n²` flag sites per side, `station_coe`), take/pass classifiers,
and the positional entry table `Tile.Construction.Select.Sites.cand` (the candidate of a flag is its
ordinal in its segment; the SELECT row carries no tile-id bits).  The anchor of the
checkpoint normal form is the centre cell (P6/P15; `Tile.Construction.Model.Repr.centerOff n` in
R5). The propositions here are A1's seed-naming input, the pinning of the stations
and the P15 fact that no commit cell is the centre
(`station_ne_center_of_center_coe` discharges it for `center = centerOff n`). -/
structure R5CodeData (platform : TilePlatform 3 L) (index : PlatformTileIndex platform)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) where
  /-- P14: the size parameter of the code. -/
  n : ℕ
  /-- P14: the block scale, a field so that the field types below do not unfold
  `Tile.Construction.Model.Repr.blockScale` (structure elaboration timed out on it). -/
  scale : ℕ+
  /-- P14: the block side is R5's `Tile.Construction.Model.Repr.blockScale n`. -/
  scale_eq : scale = Tile.Construction.Model.Repr.blockScale n
  /-- P13: the code's macroseed as an emitted placement list (SEEDC root at the
  race centre, the delivered DRP residues, anchors, scaffold and frame; R5.md
  §6.1).  Per the source analysis: the seed position `p₀` is arbitrary, every signed
  seed-centred cell `r` is placed at `Blocks.origin (blockScale n)
  (slice.embed p₀) + frameShift n + r` (never reduced modulo the block, so
  neighbour bands stay in neighbour blocks); the binding table `B(i,d,j)` is
  compiled from actual positive target bonds with the exporter's side
  convention made explicit (`comp.py` k = S,E,N,W names the receiving side and
  turns opposite to `Tile.Construction.Model.Scale.rot`); only the *productive* seed sides (a side
  with some binding partner) get a live branch, chosen by a four-bit branch
  mask with the hub's child-face subset rebuilt, so no unmatched side
  advertises a port whose chain could claim an anchor and stall undecoded.
  `macroseed.py` takes four bit words and is not this compiler. -/
  program : ProgramData
  /-- P13: the emitted seed is well formed, an assembly, and stable at
  temperature one on the platform (`ProgramSeedCertificate.checkB_sound`). -/
  seedValid : program.SeedValid index 1
  /-- P15/P6: the centre cell as a block offset (`Tile.Construction.Model.Repr.centerOff n` in
  R5). -/
  center : Blocks.Offset 3 scale
  /-- P15/P13: the seed table: which centre tile carries which target seed tile. -/
  seedOf : TileType 3 (GluePort L) → Option (TileType 2 (GluePort code.Label))
  /-- P15/P6: the side gate of a centre tile (`Tile.Construction.Model.Repr.raceSide` on the race
  stock). -/
  sideOf : TileType 3 (GluePort L) → Option (Fin 4)
  /-- P15/P9: the number of SELECT entries on each side. -/
  entryCount : Fin 4 → ℕ
  /-- P15/P9: every flag of the word is an entry: `4n²` sites per side. -/
  entryCount_eq : ∀ d, entryCount d = Tile.Construction.Select.Sites.siteCount n
  /-- P15/P9: the SELECT station cell of entry `k` on side `d`. -/
  station : Fin 4 → ℕ → Blocks.Offset 3 scale
  /-- P15/P9: the stations are the `R1_SA` commit cells of `Tile.Construction.Select.Sites`
  (coordinatewise, so that no field type mentions `Tile.Construction.Model.Repr.blockScale n`). -/
  station_coe : ∀ d k (i : Fin 3),
    ((station d k i : Fin scale) : ℕ) = ((Tile.Construction.Select.Sites.station n d k i : Fin _) :
        ℕ)
  /-- P15/P9: the take classifier of a station tile. -/
  IsTake : Fin 4 → ℕ → TileType 3 (GluePort L) → Prop
  /-- P15/P9: the pass classifier of a station tile. -/
  IsPass : Fin 4 → ℕ → TileType 3 (GluePort L) → Prop
  /-- P15/P9: take and pass are exclusive. -/
  take_not_pass : ∀ d k τ, IsTake d k τ → ¬ IsPass d k τ
  /-- P15: no in-range commit cell is the centre (different `z`;
  `station_ne_center_of_center_coe`). -/
  station_ne_center : ∀ d k, k < entryCount d → station d k ≠ center
  /-- **A1 (P15/P13)**: the seed table names tiles of the code's inventory. -/
  seed_names : ∀ τ t, seedOf τ = some t → t ∈ (code.system hcode).tileSet

namespace R5CodeData

variable {platform : TilePlatform 3 L} {index : PlatformTileIndex platform}
  {code : CanonicalTargetCode 2} {hcode : code.Valid}
/-- A0: the per-code simulator: the platform programmed with the code's seed
(`ProgramData.system`). -/
def simulator (D : R5CodeData platform index code hcode) : System 3 L :=
    D.program.system index 1 Nat.one_pos D.seedValid

/-- The §7 decoder on the frozen tables, with the positional entry table. -/
def layout (D : R5CodeData platform index code hcode) :
    CommitLayout (Blocks.Offset 3 D.scale) (TileType 3 (GluePort L)) (Fin 4)
      (TileType 2 (GluePort code.Label)) :=
  Tile.Construction.Native.CommitLegal.positionalLayout D.center D.seedOf D.sideOf D.entryCount
      D.station D.IsTake
    D.IsPass D.take_not_pass (Tile.Construction.Select.Sites.cand code D.n)

/-- A0: the representation is the §7 decoder read as a `Blocks.Representation`. -/
noncomputable def representation (D : R5CodeData platform index code hcode) :
    Blocks.Representation 3 2 D.scale (TileType 3 (GluePort L))
      (TileType 2 (GluePort code.Label)) :=
  D.layout.toRepresentation

/-- A0: the checkpoint anchor is the decoder's centre cell. -/
abbrev anchor (D : R5CodeData platform index code hcode) : Blocks.Offset 3 D.scale := D.center

/-- **A0 `programmed`**, by `ProgramData.system_programsAt`. -/
theorem programmed (D : R5CodeData platform index code hcode) : platform.ProgramsAt 1 D.simulator :=
  ProgramData.system_programsAt D.program index 1 Nat.one_pos D.seedValid

theorem temperatureOne (D : R5CodeData platform index code hcode) : D.simulator.TemperatureOne :=
    rfl

/-- **A1 `rangeIn`**, over arbitrary block contents, from the seed-naming input
and the range of the positional entry table. -/
theorem rangeIn (D : R5CodeData platform index code hcode) :
    D.representation.RangeIn (code.system hcode).tileSet :=
  CommitLayout.toRepresentation_rangeIn D.layout _ D.seed_names
    (fun d k _ _ h => Tile.Construction.Select.Sites.cand_mem hcode D.n d k h)

/-- Distinct in-range stations of one side are distinct cells
(`Tile.Construction.Select.Sites.station_ne_station` through `station_coe`). -/
theorem station_ne_station (D : R5CodeData platform index code hcode) (d : Fin 4) {j k : ℕ}
    (hjk : j < k) (hk : k < D.entryCount d) : D.station d j ≠ D.station d k := by
  intro h
  rw [D.entryCount_eq] at hk
  apply Tile.Construction.Select.Sites.station_ne_station D.n d hjk hk
  funext i
  apply Fin.ext
  rw [← D.station_coe d j i, ← D.station_coe d k i, h]

/-- **P15 separation of the R5 layout.** -/
theorem separated (D : R5CodeData platform index code hcode) :
    Tile.Construction.Native.CommitLegal.Separated D.layout :=
  ⟨D.station_ne_center, fun d _ _ hjk hk => D.station_ne_station d hjk hk⟩

end R5CodeData


/-! ## A5: request refinement stages and the frame lemma (the source analysis §6–§7) -/


/-! ## A8: the demand invariant on a realized service world, closed at omega
(the source analysis §2, §4; the source analysis §3, §6, §7) -/

section Demand

variable {SL TL : Type} [DecidableEq SL] [DecidableEq TL] {scale : ℕ+} {U : System 3 SL}

/-- **The raw target demand** at `y`: `t` is an inventory tile of the target
and is enabled on the represented image, without packaging the image as a
target state (the source analysis §6). -/
def RawDemand (R : Blocks.Representation 3 2 scale (R5Service.Tile3 SL) (TileType 2 (GluePort TL)))
    (slice : Blocks.SliceEmbedding 2 3) (T : System 2 TL)
    (X : RawAssembly 3 (GluePort SL)) (y : Position 2) (t : TileType 2 (GluePort TL)) : Prop :=
  t ∈ T.tileSet ∧ EnabledAt T.temperature T.glue.interactionLaw (R.represented slice X) y t

/-- The physical cells that decide the target attachment test at `y`: the
macroblocks over `y` and its target neighbours. -/
def demandCells (scale : ℕ+) (slice : Blocks.SliceEmbedding 2 3) (y : Position 2) :
    Finset (Position 3) :=
  (attachmentRegion y).biUnion fun z => Blocks.cells scale (slice.embed z)

/-- The attachment views of every candidate move cell of an envelope. -/
def moveHalo (W : Finset (Position 3)) : Finset (Position 3) :=
  W.biUnion fun p => attachmentRegion p

omit [DecidableEq SL] in
/-- A raw demand reads only `demandCells`. -/
theorem rawDemand_iff_of_eqOn
    (R : Blocks.Representation 3 2 scale (R5Service.Tile3 SL) (TileType 2 (GluePort TL)))
    (slice : Blocks.SliceEmbedding 2 3) (T : System 2 TL)
    (y : Position 2) (t : TileType 2 (GluePort TL)) {X Y : RawAssembly 3 (GluePort SL)}
    (h : ∀ p ∈ demandCells scale slice y, X p = Y p) :
    RawDemand R slice T X y t ↔ RawDemand R slice T Y y t := by
  have hview : SameAttachmentView (R.represented slice X) (R.represented slice Y) y := by
    intro z hz
    show R.decode (Blocks.extract scale X (slice.embed z)) =
      R.decode (Blocks.extract scale Y (slice.embed z))
    exact congrArg R.decode (Blocks.extract_eq_of_eq_on_cells scale X Y (slice.embed z)
      fun p hp => h p (Finset.mem_biUnion.mpr ⟨z, hz, hp⟩))
  unfold RawDemand
  exact and_congr Iff.rfl (enabledAt_iff_of_sameAttachmentView hview t)

/-- **An owed job whose advertised frontier lies in an envelope** (the source analysis §4.4):
a running job whose current phase owes a move and every advertised move of that
phase lies in `W`.  Weaker than `OwedWithin` (only the current frontier, not the
whole pass footprint, is bounded) and sufficient for the move. -/
def OwedFrontierWithin (M : R5Service.Model U (TileType 2 (GluePort TL)))
    (W : Finset (Position 3)) (w : R5Service.World M) : Prop :=
  ∃ (b : R5Service.Macro) (s : R5Service.Slot M.auxCount) (a : (M.family b s).Args)
    (c : R5Service.Cursor ((M.family b s).program a)),
    w.jobs b s = R5Service.JobMode.running a c ∧
      ((M.family b s).service a c.control).owesMove c.phase ∧
        ∀ m ∈ ((M.family b s).service a c.control).frontier c.phase, m.1 ∈ W

/-- **The demand invariant, at finite stages, with a fixed witness envelope.**
Three demand phases in the `FrontierPhase` order (publication at a
represented source, rank 2; reception, probe and centre competition at `y`,
rank 1; winner return, SELECT and readout at `y`, rank 0), each defined from
real receipts, controller views, input validity and winner evidence, never as
"an enabled move exists".  `covered` assigns every raw target demand to a
phase; each step lemma, at the same finitely produced state, finds a running
job that owes a move **with its write scope inside the fixed envelope
`envelope y`** (chosen from the code and `y` before the stage and the
witness, the source analysis §3: it bounds the supporting neighbours' unfinished
producer/dispatch/outgoing services, the receiving block's intake, race and
winner services and every admitted responsibility transfer, over all possible
winning sides; "each service has a finite `mayWrite`" is not this bound), or
hands the demand to a strictly later phase, or shows the block already
decodes.  There is no publication-to-publication escape.  This is not "every
unfinished chain has an enabled next tile": branches without demand may stop.
Sponsorship (A4) is not progress (a clean foreign TDN cell may sit on a
required route), and `DispatchExact` is not demand coverage (it classifies
existing attachments); neither is used.  The `owesMove` relation must come
from protected fresh future writes (the source analysis §2, §7: every occupied cell has a
provenance, seed, own prefix and other writers stay off the fresh future
cells of an owed job), never from testing that the head happens to be free;
an accidental obstruction violates the invariant rather than turning the
service into a waiting phase. -/
structure DemandProgress
    (R : Blocks.Representation 3 2 scale (R5Service.Tile3 SL) (TileType 2 (GluePort TL)))
    (slice : Blocks.SliceEmbedding 2 3)
    (M : R5Service.Model U (TileType 2 (GluePort TL))) (T : System 2 TL) where
  /-- The fixed finite witness envelope `W(code, y)`. -/
  envelope : Position 2 → Finset (Position 3)
  /-- A represented parent has a useful output toward `y` still assigned to
  its producer, dispatch or outgoing program. -/
  publication : R5Service.World M → R5Service.Macro → Prop
  /-- A valid nonempty incoming side at `y` (real delivery or seed receipt),
  not yet superseded by a centre winner. -/
  reception : R5Service.World M → R5Service.Macro → Prop
  /-- A genuine centre winner at `y` with an authenticated nonempty input,
  whose return/SELECT/readout is still assigned. -/
  selection : R5Service.World M → R5Service.Macro → Prop
  /-- Every raw target demand at a finite stage is in some phase. -/
  covered : ∀ (st : U.State), U.FiniteProduces U.seedState st →
    ∀ (w : R5Service.World M), R5Service.WorldAt R slice M w st →
      ∀ (y : Position 2) (t : TileType 2 (GluePort TL)), RawDemand R slice T st.1 y t →
        publication w y ∨ reception w y ∨ selection w y
  /-- Rank 2: an owed job in the envelope, or the delivery is already
  superseded by child progress, or the block decodes.  Obstruction (re-entry,
  halted sibling branches) is resolved here, not inferred from `Family.post`. -/
  publication_step : ∀ (st : U.State), U.FiniteProduces U.seedState st →
    ∀ (w : R5Service.World M), R5Service.WorldAt R slice M w st →
      ∀ (y : Position 2) (t : TileType 2 (GluePort TL)), RawDemand R slice T st.1 y t →
        publication w y →
        OwedFrontierWithin M (envelope y) w ∨ reception w y ∨ selection w y ∨
          (w.obs y).decoded ≠ none
  /-- Rank 1: an owed job in the envelope, or a blocked loser identifies the
  actual winner. -/
  reception_step : ∀ (st : U.State), U.FiniteProduces U.seedState st →
    ∀ (w : R5Service.World M), R5Service.WorldAt R slice M w st →
      ∀ (y : Position 2) (t : TileType 2 (GluePort TL)), RawDemand R slice T st.1 y t →
        reception w y →
        OwedFrontierWithin M (envelope y) w ∨ selection w y ∨ (w.obs y).decoded ≠ none
  /-- Rank 0: the winner's RET-to-readout chain owes its next move inside the
  envelope, or a completed valid SELECT/readout has decoded.  The
  concentrated post-claim non-deadlock obligation. -/
  selection_step : ∀ (st : U.State), U.FiniteProduces U.seedState st →
    ∀ (w : R5Service.World M), R5Service.WorldAt R slice M w st →
      ∀ (y : Position 2) (t : TileType 2 (GluePort TL)), RawDemand R slice T st.1 y t →
        selection w y →
        OwedFrontierWithin M (envelope y) w ∨ (w.obs y).decoded ≠ none

variable (R : Blocks.Representation 3 2 scale (R5Service.Tile3 SL) (TileType 2 (GluePort TL)))
  (slice : Blocks.SliceEmbedding 2 3)
  (M : R5Service.Model U (TileType 2 (GluePort TL))) (T : System 2 TL)

/-- **The omega step** (the source analysis §3, §6): stabilize the demand cells and the
envelope's attachment views at one finite stage *before* choosing the move,
transfer the limit demand down, take the finite-stage move inside the
envelope, and transfer its complete attachment view back up.  No monotonicity
of `CanAttach`, no fairness, no limit world.  Only the envelope is used. -/
theorem omega_move_of_finiteDemandMoves (E : Position 2 → Finset (Position 3))
    (hfinite : ∀ st : U.State, U.FiniteProduces U.seedState st →
      ∀ (y : Position 2) (t : TileType 2 (GluePort TL)), RawDemand R slice T st.1 y t →
        ∃ (p : Position 3) (tile : R5Service.Tile3 SL), p ∈ E y ∧ U.CanAttach st p tile)
    (run : U.OmegaSequence U.seedState) (y : Position 2) (t : TileType 2 (GluePort TL))
    (hdemand : RawDemand R slice T (run.limitRaw U) y t) :
    ∃ (p : Position 3) (tile : R5Service.Tile3 SL), U.CanAttach (run.limitState U) p tile := by
  obtain ⟨N, hN⟩ :=
    System.OmegaSequence.finite_eventually_eq_limitRaw U run
      (demandCells scale slice y ∪ moveHalo (E y))
  have hread : ∀ p ∈ demandCells scale slice y, (run.state N).1 p = run.limitRaw U p :=
    fun p hp => hN N le_rfl p (Finset.mem_union.mpr (Or.inl hp))
  have hdN : RawDemand R slice T (run.state N).1 y t :=
    (rawDemand_iff_of_eqOn R slice T y t hread).mpr hdemand
  obtain ⟨p, tile, hp, hcan⟩ :=
    hfinite (run.state N) (System.omega_stage_finiteProduces U run N) y t hdN
  have hview : SameAttachmentView (run.state N).1 (run.limitRaw U) p :=
    fun q hq => hN N le_rfl q
      (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨p, hp, hq⟩)))
  exact ⟨p, tile, And.intro hcan.1 ((enabledAt_iff_of_sameAttachmentView hview tile).mp hcan.2)⟩

end Demand

/-! ## A4 with the step at finite predecessors only (the source analysis §4.3) -/

section FiniteStep

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **The statewise principle with the step at finitely produced predecessors.**
Finite induction; the omega case picks the stage where the occupied cell
appeared and transports it by monotonicity.  No step out of a limit is used. -/
theorem statewise_of_finiteStep (S : System d Label)
    {P : S.State → Geometry.Position d → TileType d (GluePort Label) → Prop}
    (hmono : System.StatewiseMonotone S P)
    (hseed : System.StatewiseHolds S P S.seedState)
    (hstep : ∀ (before : S.State), S.FiniteProduces S.seedState before →
      ∀ (p : Geometry.Position d) (tile : TileType d (GluePort Label))
        (hattach : S.CanAttach before p tile),
      System.StatewiseHolds S P before → P (S.attachState before p tile hattach) p tile)
    {assembly : S.State} (h : S.Producible assembly) :
    System.StatewiseHolds S P assembly := by
  have hfinite : ∀ {a : S.State}, S.FiniteProduces S.seedState a → System.StatewiseHolds S P a := by
    intro a ha
    change Relation.ReflTransGen S.OneStep S.seedState a at ha
    induction ha with
    | refl => exact hseed
    | @tail b c hb hone ih =>
        rcases (S.oneStep_iff_exists_canAttach b c).mp hone with ⟨position, tile, hattach, rfl⟩
        have hsub : Configuration.IsSubconfiguration b.1
            (S.attachState b position tile hattach).1 := by
          rw [S.attachState_val b position tile hattach]
          exact Configuration.isSubconfiguration_place hattach.2.1
        intro q value hvalue
        by_cases hq : q = position
        · subst hq
          rw [S.attachState_val b q tile hattach, Configuration.place_same] at hvalue
          rw [← Option.some.inj hvalue]
          exact hstep b hb q tile hattach ih
        · rw [S.attachState_val b position tile hattach,
            Configuration.place_of_ne _ _ hq] at hvalue
          exact hmono b _ hsub q value (ih q value hvalue)
  rcases h with hfin | ⟨run, hres⟩
  · exact hfinite hfin
  · subst hres
    intro q value hvalue
    rcases (run.limitRaw_eq_some_iff S q value).mp hvalue with ⟨stage, hstage⟩
    exact hmono _ _ (fun r w hw => run.stage_le_limitRaw S stage r w hw) q value
      (hfinite (System.omega_stage_finiteProduces S run stage) q value hstage)

variable {simulatorDim targetDim : ℕ} {scale : ℕ+} {TargetLabel : Type*}

/-- **A4 cleanliness from the seed and a finite-predecessor step**
(`DynamicalObligations.mapsCleanly_of_producible` with the step weakened to
finitely produced `before`, via `statewise_of_finiteStep` and
`blockNearRepresented_mono`). -/
theorem mapsCleanly_of_finiteStep
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort Label)) (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim Label)
    (hseed : System.StatewiseHolds S (Tile.Blocks.DynamicalObligations.BlockNearRepresented R slice
        S)
      S.seedState)
    (hstep : ∀ (before : S.State), S.FiniteProduces S.seedState before →
      ∀ (p : Geometry.Position simulatorDim)
        (tile : TileType simulatorDim (GluePort Label))
        (hattach : S.CanAttach before p tile),
      System.StatewiseHolds S (Tile.Blocks.DynamicalObligations.BlockNearRepresented R slice S)
          before →
        Tile.Blocks.DynamicalObligations.BlockNearRepresented R slice S
          (S.attachState before p tile hattach) p tile)
    {assembly : S.State} (hproducible : S.Producible assembly) :
    R.MapsCleanly slice assembly.1 :=
  Tile.Blocks.DynamicalObligations.mapsCleanly_of_statewise R slice S
    (statewise_of_finiteStep S (Tile.Blocks.DynamicalObligations.blockNearRepresented_mono R slice
        S)
      hseed hstep hproducible)

end FiniteStep

/-! ## A2–A8: the residual obligations -/

namespace R5Residuals

variable {platform : TilePlatform 3 L} {index : PlatformTileIndex platform}
  {code : CanonicalTargetCode 2} {hcode : code.Valid}
end R5Residuals

end Tile.Construction.Model.Witness

namespace Tile.Construction.Model.Witness
#print axioms R5CodeData.separated
end Tile.Construction.Model.Witness
