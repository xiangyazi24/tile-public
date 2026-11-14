/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Checker.ExactSuccessor
import Tile.ATAM.FiniteRun

/-!
# The two proof interfaces, and only two

`UNDERSTANDING.md` ("One exact successor schema, two wrappers") allows exactly
two wrappers over the successor kernel of `Tile/Checker/ExactSuccessor.lean`,
and this module supplies both.

**This layer is a certified reimplementation, not a transcription**; Section 4
of the source specifies no exact universal tile set. Labelled per
`UNDERSTANDING.md:1111`. No theorem here claims that a concrete Section 4
primitive has been certified: this is the generic foundation, and no gadget is
instantiated.

## `ExactPatchRefinementCertificate` — universal

Covers every explicitly declared initial state and every finite local run from
it. Its fields combine finite data and local checks with a named semantic
bridge: declared starts are nonempty and mode-admissible, exactly covered by
the table, and the table is closed under the finite candidate kernel. No field
is a statement about arbitrary runs — that would be assuming the conclusion.

Universal safety over runs is **derived**, by induction on `PlacementRun`.
Confinement, port safety, event labels and total conflict classification are
then corollaries of the derived results, not separate certificate types and not
separate acceptance checks.

## `FiniteTraceWitness` — existential

Rechecks one supplied placement list, step by step, against the *same* kernel
candidate set, and derives a genuine `PlacementRun` reaching a declared goal.

## The separation between them is deliberate and must not be bridged

Nothing in this module turns a successful trace into universal safety, and
nothing turns a certificate into a reachability claim. A closed finite table is
not liveness; one successful schedule is not safety under all schedules. There
is intentionally no theorem relating the two structures.
-/

namespace Tile
namespace Gadgets

open Tile.ATAM
open Tile.Checker

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## 0. Check outcomes

`exhausted` is the resource limit. Only `accept` may ever be consumed by a
theorem: there is deliberately no lemma of the form `outcome ≠ reject → …`,
because that shape would let a search that ran out of budget license a positive
conclusion. -/

/-- The three-valued result of an executable check. -/
inductive CheckOutcome where
  | accept
  | reject
  | exhausted
  deriving DecidableEq, Repr

/-! ## 1. Exposed positive glue

`ATAM.PositiveBond` is the wrong predicate for auditing a gadget's boundary,
and using it here would make port safety vacuous rather than false.
`faceStrength` (`Tile/ATAM/Binding.lean`) returns zero unless **both** endpoint
cells are occupied, so on an outward face — whose neighbour lies outside the
owned region and is therefore unoccupied in every confined state —
`PositiveBond` never holds. A port-safety theorem stated with it would be
trivially true and would audit nothing.

What a boundary audit must look at is the glue the owner tile *exposes*,
whether or not anything has bound to it yet. `PositiveBond` remains the right
notion for occupied–occupied binding edges and is untouched. -/

/-- The owner cell of `f` is occupied and its port in direction `f.direction`
carries a glue of positive strength. This is the predicate a port audit needs:
it holds of a dangling boundary glue, which is exactly the situation that a
declared-port discipline must control. -/
def ExposedPositiveGlue (S : System d Label)
    (assembly : RawAssembly d (GluePort Label)) (f : Geometry.Face d) : Prop :=
  match assembly f.cell with
  | none => False
  | some tile =>
      match tile f.direction with
      | none => False
      | some label => 0 < S.glue.strength label

/-- The exposure predicate is decidable: the owner tile and its port are both
determined by a lookup, so nothing is searched over `Label`. -/
instance decidableExposedPositiveGlue (S : System d Label)
    (assembly : RawAssembly d (GluePort Label)) (f : Geometry.Face d) :
    Decidable (ExposedPositiveGlue S assembly f) := by
  unfold ExposedPositiveGlue
  split
  · exact isFalse not_false
  · split
    · exact isFalse not_false
    · infer_instance

/-! ## 2. The universal certificate -/

/-- A universal all-run safety and refinement certificate.

Its operational fields are finite data or local contracts over the finite
candidate set `Checker.candidates`; declared-initial admissibility and
non-emptiness, exact initial coverage, decoded-state admissibility, and
successor closure are explicit semantic bridge obligations.  There is no field
of the form "every run is safe"; that statement is the *conclusion*, derived
below. -/
structure ExactPatchRefinementCertificate
    (G : GadgetSpec d Label) (S : System d Label) where
  /-- The finite encoding of reachable local states. -/
  Encoded : Type
  /-- The listed reachable states. It may be a strict subset of all states. -/
  table : Finset Encoded
  /-- The proved concretization: how an encoded state names a real state. -/
  decode : Encoded → S.State
  /-- The states from which this certificate promises universal safety.
  This is modeling input, not a safety conclusion. -/
  DeclaredInitial : S.State → Prop
  /-- Every declared initial state satisfies the finite footprint and
  environment-mode invariant. -/
  declaredInitial_admissible : ∀ init : S.State, DeclaredInitial init →
    AdmissibleInitial S G.footprint G.env init
  /-- Exact initial coverage: every declared initial state is listed. -/
  initialCover : ∀ init : S.State,
    DeclaredInitial init → ∃ e ∈ table, decode e = init
  /-- The declared initial-state set is nonempty.  This blocks a vacuous
  certificate whose initial coverage checks no state. -/
  initial_nonempty : ∃ init : S.State, DeclaredInitial init
  /-- Every listed state really is admissible in the modeled environment. -/
  decode_admissible : ∀ e ∈ table,
    AdmissibleInitial S G.footprint G.env (decode e)
  /-- No listed state has a semantic successor leaving the owned region: no
  reachable `Escape`. Quantified over the finite candidate set. -/
  successor_owned : ∀ e ∈ table, ∀ pt ∈ candidates G S (decode e),
    pt.1 ∈ G.footprint.owned
  /-- The table is closed under semantic successors. -/
  successor_tabled : ∀ e ∈ table, ∀ pt ∈ candidates G S (decode e),
    ∃ e' ∈ table, (decode e').1 = (decode e).1.place pt.1 pt.2
  /-- The abstract event each candidate placement claims to realize. Supplied
  finite data; nothing about it is trusted. -/
  ClaimLabel : Type
  /-- The claim a candidate realizes. -/
  claim : Geometry.Position d × TileType d (GluePort Label) → ClaimLabel
  /-- Which pairs of distinct claims are *declared* to be a safe competition at
  one cell. A nondeterministic selector declares its branches compatible; a
  deterministic gadget declares nothing compatible. -/
  Compatible : ClaimLabel → ClaimLabel → Prop
  /-- **Total conflict classification.** Any two candidates enabled at the same
  cell of a listed state either realize the same claim or form a declared-safe
  competition. This permits genuine nondeterminism — different tiles may
  compete for one cell — while forbidding an unclassified race. -/
  conflict_classified : ∀ e ∈ table, ∀ pt ∈ candidates G S (decode e),
    ∀ pt' ∈ candidates G S (decode e), pt.1 = pt'.1 →
      claim pt = claim pt' ∨ Compatible (claim pt) (claim pt')
  /-- Outward faces exposing positive glue occur only at declared ports. -/
  port_declared : ∀ e ∈ table, ∀ f ∈ G.footprint.outwardFaces,
    ExposedPositiveGlue S (decode e).1 f → f ∈ G.ports
  /-- Declared ports really leave the owned region. Without this a bogus
  declaration could relabel an internal step as a port action. -/
  ports_wellFormed : G.PortsWellFormed
  /-- The abstract state a refinement talks about. -/
  Abstract : Type
  /-- The abstraction map. -/
  abstract : S.State → Abstract
  /-- The abstract invariant the primitive maintains. -/
  Invariant : Abstract → Prop
  /-- Every listed state satisfies the invariant. -/
  invariant_table : ∀ e ∈ table, Invariant (abstract (decode e))
  /-- The abstract refinement relation an admitted step must realize. -/
  Refines : Abstract → Abstract → Prop
  /-- Every semantic successor of a listed state refines it abstractly. -/
  refines_step : ∀ e ∈ table,
    ∀ pt : {x // x ∈ candidates G S (decode e)},
      Refines (abstract (decode e))
        (abstract (S.attachState (decode e) pt.1.1 pt.1.2
          (canAttach_of_mem_candidates G S pt.2)))
  /-- The cells a claim's guard must read. -/
  guard : ClaimLabel → Finset (Geometry.Position d)
  /-- **Causal past.** Every guard cell of a firing claim is already occupied
  in the state the step fires from. -/
  guard_in_past : ∀ e ∈ table, ∀ pt ∈ candidates G S (decode e),
    ∀ q ∈ guard (claim pt), q ∈ (decode e).1.support
  /-- Claims that lose a competition. -/
  Loser : ClaimLabel → Prop
  /-- The finite cells a losing branch may occupy. -/
  loserFootprint : ClaimLabel → Finset (Geometry.Position d)
  /-- The finite cells the surviving branch still needs. -/
  winnerFuture : ClaimLabel → Finset (Geometry.Position d)
  /-- **Loser/winner compatibility.** A losing branch's footprint is disjoint
  from every surviving branch's remaining future, so the stub cannot block the
  winner. -/
  loser_disjoint : ∀ e ∈ table, ∀ pt ∈ candidates G S (decode e),
    ∀ pt' ∈ candidates G S (decode e), Loser (claim pt) → ¬ Loser (claim pt') →
      Disjoint (loserFootprint (claim pt)) (winnerFuture (claim pt'))
  /-- **No positive port intrusion.** A losing placement exposes no positive
  glue on a declared interface face. Full stub confinement is supplied
  separately by the invariant and the loser/winner footprint condition. -/
  loser_no_exposed_port : ∀ e ∈ table, ∀ pt ∈ candidates G S (decode e),
    Loser (claim pt) → ∀ dir : Geometry.Direction d,
      ExposesPositive S pt.2 dir → Geometry.Face.mk pt.1 dir ∉ G.ports
  /-- Abstract states recognised as terminal. -/
  Terminal : Abstract → Prop
  /-- The observable output of an abstract state. -/
  OutputLabel : Type
  /-- The output reading. -/
  output : Abstract → OutputLabel
  /-- The output the specification demands of a terminal state. -/
  expectedOutput : OutputLabel
  /-- **Terminal-output correctness**, checked on listed terminal states. -/
  terminal_output : ∀ e ∈ table, Terminal (abstract (decode e)) →
    output (abstract (decode e)) = expectedOutput
  /-- The outcome the executable checker returned. -/
  outcome : CheckOutcome
  /-- Acceptance. Only `accept` licenses the theorems below. -/
  accepted : outcome = CheckOutcome.accept

namespace ExactPatchRefinementCertificate

variable {G : GadgetSpec d Label} {S : System d Label}
  (C : ExactPatchRefinementCertificate G S)

/-- Membership in the table, as a predicate on real states. -/
def Reachable (state : S.State) : Prop := ∃ e ∈ C.table, C.decode e = state

/-- Every declared initial state is reachable in the table's sense. -/
theorem reachable_of_declaredInitial {init : S.State}
    (h : C.DeclaredInitial init) : C.Reachable init :=
  C.initialCover init h

/-- A reachable state is admissible; in particular it is confined. -/
theorem admissible_of_reachable {state : S.State} (h : C.Reachable state) :
    AdmissibleInitial S G.footprint G.env state := by
  obtain ⟨e, hmem, rfl⟩ := h
  exact C.decode_admissible e hmem

/-- **One step preserves reachability.** The heart of the induction: a genuine
semantic attachment from a tabled state lands in a tabled state. -/
theorem reachable_attach {state : S.State} (h : C.Reachable state)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hattach : S.CanAttach state p tile) :
    C.Reachable (S.attachState state p tile hattach) := by
  obtain ⟨e, hmem, rfl⟩ := h
  have hconfined := (C.decode_admissible e hmem).confined
  have hpt : (p, tile) ∈ candidates G S (C.decode e) :=
    mem_candidates_of_canAttach G S hconfined hattach
  obtain ⟨e', hmem', heq⟩ := C.successor_tabled e hmem (p, tile) hpt
  refine ⟨e', hmem', Subtype.ext ?_⟩
  show (C.decode e').1 = (S.attachState (C.decode e) p tile hattach).1
  rw [S.attachState_val]
  exact heq

/-- **Gate 3, safety side: invariant preservation over every finite local
run.** Derived by induction on `PlacementRun`; it is not a field. -/
theorem reachable_of_run {before finish : S.State} {placements : List S.Placement}
    (h : C.Reachable before) (run : S.PlacementRun before placements finish) :
    C.Reachable finish := by
  induction run with
  | nil => exact h
  | @cons before finish placement rest enabled tail ih =>
      exact ih (C.reachable_attach h enabled)

/-- Admissibility, hence confinement, is preserved along every finite run. -/
theorem admissible_of_run {before finish : S.State}
    {placements : List S.Placement} (h : C.Reachable before)
    (run : S.PlacementRun before placements finish) :
    AdmissibleInitial S G.footprint G.env finish :=
  C.admissible_of_reachable (C.reachable_of_run h run)

/-- **Gate 3, escape side: no reachable escape.** Every semantic successor of
any reachable state stays inside the owned region, so no first departure is
ever enabled along a run. -/
theorem no_reachable_escape {state : S.State} (h : C.Reachable state)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hattach : S.CanAttach state p tile) : p ∈ G.footprint.owned := by
  obtain ⟨e, hmem, rfl⟩ := h
  have hconfined := (C.decode_admissible e hmem).confined
  exact C.successor_owned e hmem (p, tile)
    (mem_candidates_of_canAttach G S hconfined hattach)

/-- The same statement after an arbitrary finite run. -/
theorem no_escape_after_run {before finish : S.State}
    {placements : List S.Placement} (h : C.Reachable before)
    (run : S.PlacementRun before placements finish)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hattach : S.CanAttach finish p tile) : p ∈ G.footprint.owned :=
  C.no_reachable_escape (C.reachable_of_run h run) hattach

/-! ### Projections

The run-level results below combine `reachable_of_run` and
`no_reachable_escape` with the certificate's reflected local contracts. None
introduces a new certificate, a new acceptance check, or a new schema. -/

/-- **Gate 5, frame/confinement projection.** Occupied cells stay inside the
footprint along every finite run. -/
theorem confinement {before finish : S.State} {placements : List S.Placement}
    (h : C.Reachable before) (run : S.PlacementRun before placements finish) :
    ∀ q ∈ finish.1.support, q ∈ G.footprint.owned :=
  (C.admissible_of_run h run).confined

/-- **Gate 5, port-safety projection.** A positive outward face of a reachable
state is a declared port. -/
theorem port_safety {state : S.State} (h : C.Reachable state)
    {f : Geometry.Face d} (hface : f ∈ G.footprint.outwardFaces)
    (hpositive : ExposedPositiveGlue S state.1 f) : f ∈ G.ports := by
  obtain ⟨e, hmem, rfl⟩ := h
  exact C.port_declared e hmem f hface hpositive

/-- Port safety after an arbitrary finite run. -/
theorem port_safety_after_run {before finish : S.State}
    {placements : List S.Placement} (h : C.Reachable before)
    (run : S.PlacementRun before placements finish)
    {f : Geometry.Face d} (hface : f ∈ G.footprint.outwardFaces)
    (hpositive : ExposedPositiveGlue S finish.1 f) : f ∈ G.ports :=
  C.port_safety (C.reachable_of_run h run) hface hpositive

/-- **Gate 5, event/causal projection.** Every enabled step out of a reachable
state carries a non-escape label from the kernel classifier. The label is
total, so this says every edge of the reachable graph is an internal or port
action. -/
theorem event_label_not_escape {state : S.State} (h : C.Reachable state)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hattach : S.CanAttach state p tile) :
    ¬ (classify G S (p, tile)).IsEscape := by
  rw [classify_isEscape_iff]
  exact fun hout => hout (C.no_reachable_escape h hattach)

/-- **Gate 5, causal projection.** Every guard cell of a claim that fires at a
reachable state is already occupied there: a guard reads only its causal
past. -/
theorem guard_in_causal_past {state : S.State} (h : C.Reachable state)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hattach : S.CanAttach state p tile)
    {q : Geometry.Position d} (hq : q ∈ C.guard (C.claim (p, tile))) :
    q ∈ state.1.support := by
  obtain ⟨e, hmem, rfl⟩ := h
  have hconfined := (C.decode_admissible e hmem).confined
  exact C.guard_in_past e hmem (p, tile)
    (mem_candidates_of_canAttach G S hconfined hattach) q hq

/-- **Gate 5, loser projection (no intrusion).** A losing placement exposes no
positive glue on a declared face. -/
theorem loser_exposes_no_port {state : S.State} (h : C.Reachable state)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hattach : S.CanAttach state p tile) (hlose : C.Loser (C.claim (p, tile)))
    {dir : Geometry.Direction d} (hexp : ExposesPositive S tile dir) :
    Geometry.Face.mk p dir ∉ G.ports := by
  obtain ⟨e, hmem, rfl⟩ := h
  have hconfined := (C.decode_admissible e hmem).confined
  exact C.loser_no_exposed_port e hmem (p, tile)
    (mem_candidates_of_canAttach G S hconfined hattach) hlose dir hexp

/-- **Gate 5, loser projection (compatibility).** At a reachable state, a
losing branch's footprint is disjoint from a surviving branch's future. -/
theorem loser_disjoint_winner {state : S.State} (h : C.Reachable state)
    {p p' : Geometry.Position d} {tile tile' : TileType d (GluePort Label)}
    (hattach : S.CanAttach state p tile) (hattach' : S.CanAttach state p' tile')
    (hlose : C.Loser (C.claim (p, tile)))
    (hwin : ¬ C.Loser (C.claim (p', tile'))) :
    Disjoint (C.loserFootprint (C.claim (p, tile)))
      (C.winnerFuture (C.claim (p', tile'))) := by
  obtain ⟨e, hmem, rfl⟩ := h
  have hconfined := (C.decode_admissible e hmem).confined
  exact C.loser_disjoint e hmem (p, tile)
    (mem_candidates_of_canAttach G S hconfined hattach) (p', tile')
    (mem_candidates_of_canAttach G S hconfined hattach') hlose hwin

/-- **Gate 5, one-step refinement projection.** Every enabled step out of a
reachable state realizes the abstract refinement relation. -/
theorem refines_enabled_step {state : S.State} (h : C.Reachable state)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hattach : S.CanAttach state p tile) :
    C.Refines (C.abstract state) (C.abstract (S.attachState state p tile hattach)) := by
  obtain ⟨e, hmem, rfl⟩ := h
  have hconfined := (C.decode_admissible e hmem).confined
  have hpt : (p, tile) ∈ candidates G S (C.decode e) :=
    mem_candidates_of_canAttach G S hconfined hattach
  simpa using C.refines_step e hmem ⟨(p, tile), hpt⟩

/-- **Gate 5, refinement chain.** Every finite run out of a reachable state
gives a reflexive-transitive chain of abstract refinements. -/
theorem refines_of_run {before finish : S.State}
    {placements : List S.Placement} (h : C.Reachable before)
    (run : S.PlacementRun before placements finish) :
    Relation.ReflTransGen C.Refines (C.abstract before) (C.abstract finish) := by
  induction run with
  | nil => exact Relation.ReflTransGen.refl
  | @cons before finish placement rest enabled tail ih =>
      exact Relation.ReflTransGen.head (C.refines_enabled_step h enabled)
        (ih (C.reachable_attach h enabled))

/-- **Gate 5, invariant projection.** The abstract invariant holds at every
state reachable along a finite run. -/
theorem invariant_of_run {before finish : S.State}
    {placements : List S.Placement} (h : C.Reachable before)
    (run : S.PlacementRun before placements finish) :
    C.Invariant (C.abstract finish) := by
  obtain ⟨e, hmem, rfl⟩ := C.reachable_of_run h run
  exact C.invariant_table e hmem

/-- **Gate 5, terminal-output projection.** A reachable terminal state reads
the specified output. This is *not* liveness: it does not assert that any
terminal state is reached. -/
theorem terminal_output_correct {before finish : S.State}
    {placements : List S.Placement} (h : C.Reachable before)
    (run : S.PlacementRun before placements finish)
    (hterm : C.Terminal (C.abstract finish)) :
    C.output (C.abstract finish) = C.expectedOutput := by
  obtain ⟨e, hmem, heq⟩ := C.reachable_of_run h run
  subst heq
  exact C.terminal_output e hmem hterm

/-- Every action the kernel enumerates at a reachable state is non-escape. -/
theorem enumerate_not_escape {state : S.State} (h : C.Reachable state)
    {a : Action d Label} (hmem : a ∈ enumerate G S state) : ¬ a.IsEscape := by
  refine not_isEscape_of_forall_owned G S ?_ hmem
  intro p tile hattach
  exact C.no_reachable_escape h hattach

/-- **Gate 5, conflict projection.** Every same-cell competition reachable in
the modeled environment is *classified*: the two candidates realize the same
claim, or their claims are a declared-safe competition.

This is deliberately not global determinism. A Section-4 selector, and any
probe/owner competition for one cell, must remain expressible; what the
certificate rules out is an *unclassified* race. -/
theorem conflict_classification {state : S.State} (h : C.Reachable state)
    {p : Geometry.Position d} {tile tile' : TileType d (GluePort Label)}
    (hattach : S.CanAttach state p tile)
    (hattach' : S.CanAttach state p tile') :
    C.claim (p, tile) = C.claim (p, tile') ∨
      C.Compatible (C.claim (p, tile)) (C.claim (p, tile')) := by
  obtain ⟨e, hmem, rfl⟩ := h
  have hconfined := (C.decode_admissible e hmem).confined
  exact C.conflict_classified e hmem (p, tile)
    (mem_candidates_of_canAttach G S hconfined hattach) (p, tile')
    (mem_candidates_of_canAttach G S hconfined hattach') rfl

/-- Determinism is the special case in which the gadget declares no
competition safe: then every same-cell pair carries the same claim. Recorded so
that nothing is lost by generalising away from `conflict_free`. -/
theorem claim_eq_of_no_compatible {state : S.State} (h : C.Reachable state)
    (hnone : ∀ a b : C.ClaimLabel, ¬ C.Compatible a b)
    {p : Geometry.Position d} {tile tile' : TileType d (GluePort Label)}
    (hattach : S.CanAttach state p tile)
    (hattach' : S.CanAttach state p tile') :
    C.claim (p, tile) = C.claim (p, tile') := by
  rcases C.conflict_classification h hattach hattach' with heq | hcompat
  · exact heq
  · exact absurd hcompat (hnone _ _)

/-- **Non-vacuity projection.** A declared initial state really exists. -/
theorem exists_declaredInitial (C : ExactPatchRefinementCertificate G S) :
    ∃ init : S.State, C.DeclaredInitial init :=
  C.initial_nonempty

/-- Consequently an admissible initial state exists. -/
theorem exists_admissibleInitial (C : ExactPatchRefinementCertificate G S) :
    ∃ init : S.State, AdmissibleInitial S G.footprint G.env init := by
  obtain ⟨init, hinit⟩ := C.exists_declaredInitial
  exact ⟨init, C.declaredInitial_admissible init hinit⟩

/-- The environment mode is realizable, derived from the declared initial
state rather than stored as a redundant trusted field. -/
theorem realizable (C : ExactPatchRefinementCertificate G S) :
    Realizable S G.footprint G.env :=
  ⟨C.exists_admissibleInitial⟩

/-- Consequently the table is not empty: an accepted certificate cannot be the
degenerate one that checks nothing. -/
theorem table_nonempty (C : ExactPatchRefinementCertificate G S) :
    C.table.Nonempty := by
  obtain ⟨init, hinit⟩ := C.exists_declaredInitial
  obtain ⟨e, hmem, -⟩ := C.initialCover init hinit
  exact ⟨e, hmem⟩

end ExactPatchRefinementCertificate

/-! ## 2. The existential trace witness -/

/-- A placement list rechecked step by step against the kernel candidate set.

This is *not* a `PlacementRun`: it is the record of a recheck, from which a
genuine semantic run is derived by `toRun` below. That direction is the point —
the witness is checked against the same exact successor relation the universal
certificate uses. -/
inductive TraceChecked (G : GadgetSpec d Label) (S : System d Label) :
    S.State → List S.Placement → S.State → Prop
  | nil (state : S.State) : TraceChecked G S state [] state
  | cons {before finish : S.State} {placement : S.Placement}
      {rest : List S.Placement}
      (hmem : (placement.position, placement.tile) ∈ candidates G S before)
      (tail : TraceChecked G S
        (S.attachState before placement.position placement.tile
          (canAttach_of_mem_candidates G S hmem)) rest finish) :
      TraceChecked G S before (placement :: rest) finish

namespace TraceChecked

variable {G : GadgetSpec d Label} {S : System d Label}

/-- A rechecked trace is a genuine semantic placement run. -/
theorem toRun {before finish : S.State} {placements : List S.Placement}
    (h : TraceChecked G S before placements finish) :
    S.PlacementRun before placements finish := by
  induction h with
  | nil state => exact System.PlacementRun.nil state
  | @cons before finish placement rest hmem tail ih =>
      exact System.PlacementRun.cons (canAttach_of_mem_candidates G S hmem) ih

end TraceChecked

/-- An existential progress witness: one concrete placement list, from one
admissible initial state, rechecked against the kernel, reaching a declared
goal.

It supplies liveness without fairness. It says nothing whatever about other
schedules, and no theorem in this module derives universal safety from it. -/
structure FiniteTraceWitness (G : GadgetSpec d Label) (S : System d Label) where
  /-- The initial state of the trace. -/
  initial : S.State
  /-- It must be admissible in the modeled environment. -/
  admissible : AdmissibleInitial S G.footprint G.env initial
  /-- The supplied concrete placements. -/
  placements : List S.Placement
  /-- The state the trace ends in. -/
  final : S.State
  /-- The recheck against the kernel candidate set. -/
  checked : TraceChecked G S initial placements final
  /-- The declared goal. -/
  goal : S.State → Prop
  /-- The goal holds at the end of the trace. -/
  reached : goal final

namespace FiniteTraceWitness

variable {G : GadgetSpec d Label} {S : System d Label}
  (W : FiniteTraceWitness G S)

/-- **Gate 4.** An accepted trace witness produces a genuine semantic
placement run. -/
theorem run : S.PlacementRun W.initial W.placements W.final := W.checked.toRun

/-- The corresponding ordinary finite production. -/
theorem finiteProduces : S.FiniteProduces W.initial W.final :=
  System.PlacementRun.toFiniteProduces S W.run

/-- **Gate 4.** The declared goal really is reached, by a genuine run. -/
theorem goal_reached : W.goal W.final := W.reached

end FiniteTraceWitness

end Gadgets
end Tile
