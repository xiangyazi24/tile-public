/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Contract

/-!
# Reflection: genuinely finite Boolean checks, and what they cannot decide

K12. This module connects **computed** finite checks to the separately stated
declarative predicates of `Tile/Checker/ExactSuccessor.lean` and
`Tile/Gadgets/Contract.lean`, and assembles an
`ExactPatchRefinementCertificate` from an accepted check together with the
obligations a Boolean cannot discharge.

**Certified reimplementation, not a transcription** (`UNDERSTANDING.md:1111`).
No theorem here claims a concrete Section 4 primitive has been certified.

## What is computed and what is proved — the split is deliberate

An earlier draft wrapped the whole conjunction in `if T.LocalChecks then accept
else reject`. That is not a checker: it is classical truth wearing a Boolean's
clothes, and one of its clauses (initial coverage) quantifies over *every*
`S.State`, so no Boolean could ever have decided it.

The split here is explicit:

* `finiteChecks` is a real `Bool`. It `decide`s bounded quantifiers over the
  finite table, the kernel's finite `candidates` set — computable, because
  `Checker.decidableCanAttach` makes `CanAttach` decidable — the finite
  `outwardFaces`, and the finite claim data. Its reflection lemmas are proved.
* `SemanticObligations` collects exactly five semantic bridge clauses that are
  not generically decidable from the raw state representation: declared-start
  admissibility and non-emptiness, exact declared-start coverage,
  admissibility of decoded states, and closure under successors. These are
  supplied as proofs, and this file never pretends a Boolean produced them.

## Why `exhausted` is inert

`CheckOutcome` is three-valued. A budgeted search that does not finish returns
`exhausted`, and **no lemma consumes `exhausted`, and none has the shape
`outcome ≠ reject → …`**. A resource limit may reject; it may never accept an
incomplete search.
-/

namespace Tile
namespace Checker

open Tile.ATAM
open Tile.Gadgets

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## 1. The finite data a generator supplies -/

/-- The finite data a certificate generator hands the checker. The generator
may be external; nothing about it is trusted. -/
structure TableData (G : GadgetSpec d Label) (S : System d Label) where
  /-- The encoding of local states. -/
  Encoded : Type
  /-- The listed reachable states. -/
  table : Finset Encoded
  /-- The concretization. -/
  decode : Encoded → S.State
  /-- The states from which the certificate promises universal safety. -/
  DeclaredInitial : S.State → Prop
  /-- The abstract event labels. -/
  ClaimLabel : Type
  /-- Decidable equality on claims, so the conflict clause can be computed. -/
  claimDecEq : DecidableEq ClaimLabel
  /-- The claim each candidate placement realizes. -/
  claim : Geometry.Position d × TileType d (GluePort Label) → ClaimLabel
  /-- Declared-safe competitions, as a decidable relation. -/
  compatible : ClaimLabel → ClaimLabel → Bool
  /-- Abstract state space for the refinement. -/
  Abstract : Type
  /-- The abstraction map. -/
  abstract : S.State → Abstract
  /-- The abstract invariant. -/
  Invariant : Abstract → Prop
  /-- The abstract refinement relation. -/
  Refines : Abstract → Abstract → Prop
  /-- Guard cells each claim reads. -/
  guard : ClaimLabel → Finset (Geometry.Position d)
  /-- Losing claims. -/
  Loser : ClaimLabel → Prop
  /-- Cells a losing branch may occupy. -/
  loserFootprint : ClaimLabel → Finset (Geometry.Position d)
  /-- Cells the surviving branch still needs. -/
  winnerFuture : ClaimLabel → Finset (Geometry.Position d)
  /-- Abstract terminality. -/
  Terminal : Abstract → Prop
  /-- Observable outputs. -/
  OutputLabel : Type
  /-- The output reading. -/
  output : Abstract → OutputLabel
  /-- The demanded output. -/
  expectedOutput : OutputLabel
  /-- Decidability of the supplied predicates, so every local contract below is
  genuinely computed rather than assumed. -/
  invariantDec : DecidablePred Invariant
  /-- Decidability of the refinement relation. -/
  refinesDec : DecidableRel Refines
  /-- Decidability of the loser predicate. -/
  loserDec : DecidablePred Loser
  /-- Decidability of terminality. -/
  terminalDec : DecidablePred Terminal
  /-- Decidable equality of outputs. -/
  outputDecEq : DecidableEq OutputLabel

namespace TableData

variable {G : GadgetSpec d Label} {S : System d Label}

/-! ### The finite, computed clauses -/

/-- No listed state has a semantic successor leaving the owned region. -/
def noEscapeBool (T : TableData G S) : Bool :=
  decide (∀ e ∈ T.table, ∀ pt ∈ candidates G S (T.decode e),
    pt.1 ∈ G.footprint.owned)

/-- Every same-cell pair of candidates is classified: equal claims, or a
declared-safe competition. Nondeterminism is permitted; an unclassified race is
not. -/
def conflictClassifiedBool (T : TableData G S) : Bool :=
  letI := T.claimDecEq
  decide (∀ e ∈ T.table, ∀ pt ∈ candidates G S (T.decode e),
    ∀ pt' ∈ candidates G S (T.decode e), pt.1 = pt'.1 →
      T.claim pt = T.claim pt' ∨ T.compatible (T.claim pt) (T.claim pt') = true)

/-- Outward faces exposing positive glue are declared ports. -/
def portsDeclaredBool (T : TableData G S) : Bool :=
  decide (∀ e ∈ T.table, ∀ f ∈ G.footprint.outwardFaces,
    ExposedPositiveGlue S (T.decode e).1 f → f ∈ G.ports)

/-- Declared ports leave the owned region. -/
def portsWellFormedBool (_T : TableData G S) : Bool :=
  decide (G.ports ⊆ G.footprint.outwardFaces)

/-- The invariant holds at every listed state. -/
def invariantBool (T : TableData G S) : Bool :=
  letI := T.invariantDec
  decide (∀ e ∈ T.table, T.Invariant (T.abstract (T.decode e)))

/-- Every enabled step refines abstractly. -/
def refinesBool (T : TableData G S) : Bool :=
  letI := T.refinesDec
  decide (∀ e ∈ T.table, ∀ pt : {x // x ∈ candidates G S (T.decode e)},
    T.Refines (T.abstract (T.decode e))
      (T.abstract (S.attachState (T.decode e) pt.1.1 pt.1.2
        (canAttach_of_mem_candidates G S pt.2))))

/-- Guards read only the causal past. -/
def guardBool (T : TableData G S) : Bool :=
  decide (∀ e ∈ T.table, ∀ pt ∈ candidates G S (T.decode e),
    ∀ q ∈ T.guard (T.claim pt),
      (T.decode e).1 q ≠ none)

/-- Losing footprints avoid surviving futures. -/
def loserDisjointBool (T : TableData G S) : Bool :=
  letI := T.loserDec
  decide (∀ e ∈ T.table, ∀ pt ∈ candidates G S (T.decode e),
    ∀ pt' ∈ candidates G S (T.decode e), T.Loser (T.claim pt) →
      ¬ T.Loser (T.claim pt') →
        Disjoint (T.loserFootprint (T.claim pt)) (T.winnerFuture (T.claim pt')))

/-- Losing placements expose no positive glue on a declared face. -/
def loserNoPortBool (T : TableData G S) : Bool :=
  letI := T.loserDec
  decide (∀ e ∈ T.table, ∀ pt ∈ candidates G S (T.decode e),
    T.Loser (T.claim pt) → ∀ dir : Geometry.Direction d,
      ExposesPositive S pt.2 dir → Geometry.Face.mk pt.1 dir ∉ G.ports)

/-- Listed terminal states read the demanded output. -/
def terminalOutputBool (T : TableData G S) : Bool :=
  letI := T.terminalDec
  letI := T.outputDecEq
  decide (∀ e ∈ T.table, T.Terminal (T.abstract (T.decode e)) →
    T.output (T.abstract (T.decode e)) = T.expectedOutput)

/-- The conjunction of the genuinely finite clauses. A real `Bool`, and it now
covers every local acceptance check of `UNDERSTANDING.md:2051-2091` that ranges
over finite data. -/
def finiteChecks (T : TableData G S) : Bool :=
  T.noEscapeBool && T.conflictClassifiedBool && T.portsDeclaredBool &&
    T.portsWellFormedBool && T.invariantBool && T.refinesBool && T.guardBool &&
    T.loserDisjointBool && T.loserNoPortBool && T.terminalOutputBool

/-! ### Semantic bridge clauses -/

/-- The obligations not generically decidable from the raw state
representation and therefore supplied as proofs: declared-start admissibility
and non-emptiness, exact declared-start coverage, decoded-state admissibility,
and closure under semantic successors. -/
structure SemanticObligations (T : TableData G S) : Prop where
  /-- Every declared start satisfies the modeled-state invariant. -/
  declaredInitial_admissible : ∀ init : S.State, T.DeclaredInitial init →
    AdmissibleInitial S G.footprint G.env init
  /-- The declared start set is nonempty. -/
  initial_nonempty : ∃ init : S.State, T.DeclaredInitial init
  /-- Every listed state is admissible in the modeled environment. -/
  admissibleTable : ∀ e ∈ T.table,
    AdmissibleInitial S G.footprint G.env (T.decode e)
  /-- Exact coverage of the declared starts. -/
  coversInitial : ∀ init : S.State,
    T.DeclaredInitial init → ∃ e ∈ T.table, T.decode e = init
  /-- The table is closed under semantic successors. -/
  closed : ∀ e ∈ T.table, ∀ pt ∈ candidates G S (T.decode e),
    ∃ e' ∈ T.table, (T.decode e').1 = (T.decode e).1.place pt.1 pt.2

end TableData

/-! ## 2. Reflection lemmas: computed `true` implies the declarative clause -/

variable {G : GadgetSpec d Label} {S : System d Label}

theorem noEscape_of_bool {T : TableData G S} (h : T.noEscapeBool = true) :
    ∀ e ∈ T.table, ∀ pt ∈ candidates G S (T.decode e),
      pt.1 ∈ G.footprint.owned :=
  of_decide_eq_true h

theorem conflictClassified_of_bool {T : TableData G S}
    (h : T.conflictClassifiedBool = true) :
    ∀ e ∈ T.table, ∀ pt ∈ candidates G S (T.decode e),
      ∀ pt' ∈ candidates G S (T.decode e), pt.1 = pt'.1 →
        T.claim pt = T.claim pt' ∨ T.compatible (T.claim pt) (T.claim pt') = true := by
  letI := T.claimDecEq
  exact of_decide_eq_true h

theorem portsDeclared_of_bool {T : TableData G S}
    (h : T.portsDeclaredBool = true) :
    ∀ e ∈ T.table, ∀ f ∈ G.footprint.outwardFaces,
      ExposedPositiveGlue S (T.decode e).1 f → f ∈ G.ports :=
  of_decide_eq_true h

/-- Ports leave the owned region. -/
theorem portsWellFormed_of_bool {T : TableData G S}
    (h : T.portsWellFormedBool = true) : G.PortsWellFormed := by
  have hsub : G.ports ⊆ G.footprint.outwardFaces := of_decide_eq_true h
  exact hsub

theorem invariant_of_bool {T : TableData G S} (h : T.invariantBool = true) :
    ∀ e ∈ T.table, T.Invariant (T.abstract (T.decode e)) := by
  letI := T.invariantDec; exact of_decide_eq_true h

theorem refines_of_bool {T : TableData G S} (h : T.refinesBool = true) :
    ∀ e ∈ T.table, ∀ pt : {x // x ∈ candidates G S (T.decode e)},
      T.Refines (T.abstract (T.decode e))
        (T.abstract (S.attachState (T.decode e) pt.1.1 pt.1.2
          (canAttach_of_mem_candidates G S pt.2))) := by
  letI := T.refinesDec; exact of_decide_eq_true h

theorem guard_of_bool {T : TableData G S} (h : T.guardBool = true) :
    ∀ e ∈ T.table, ∀ pt ∈ candidates G S (T.decode e),
      ∀ q ∈ T.guard (T.claim pt), q ∈ (T.decode e).1.support := by
  intro e he pt hpt q hq
  have := of_decide_eq_true h e he pt hpt q hq
  simpa [Configuration.support] using this

theorem loserDisjoint_of_bool {T : TableData G S}
    (h : T.loserDisjointBool = true) :
    ∀ e ∈ T.table, ∀ pt ∈ candidates G S (T.decode e),
      ∀ pt' ∈ candidates G S (T.decode e), T.Loser (T.claim pt) →
        ¬ T.Loser (T.claim pt') →
          Disjoint (T.loserFootprint (T.claim pt)) (T.winnerFuture (T.claim pt')) := by
  letI := T.loserDec; exact of_decide_eq_true h

theorem loserNoPort_of_bool {T : TableData G S} (h : T.loserNoPortBool = true) :
    ∀ e ∈ T.table, ∀ pt ∈ candidates G S (T.decode e),
      T.Loser (T.claim pt) → ∀ dir : Geometry.Direction d,
        ExposesPositive S pt.2 dir → Geometry.Face.mk pt.1 dir ∉ G.ports := by
  letI := T.loserDec; exact of_decide_eq_true h

theorem terminalOutput_of_bool {T : TableData G S}
    (h : T.terminalOutputBool = true) :
    ∀ e ∈ T.table, T.Terminal (T.abstract (T.decode e)) →
      T.output (T.abstract (T.decode e)) = T.expectedOutput := by
  letI := T.terminalDec; letI := T.outputDecEq; exact of_decide_eq_true h

/-- Destructure the computed conjunction. -/
theorem finiteChecks_iff {T : TableData G S} : T.finiteChecks = true ↔
    T.noEscapeBool = true ∧ T.conflictClassifiedBool = true ∧
      T.portsDeclaredBool = true ∧ T.portsWellFormedBool = true ∧
      T.invariantBool = true ∧ T.refinesBool = true ∧ T.guardBool = true ∧
      T.loserDisjointBool = true ∧ T.loserNoPortBool = true ∧
      T.terminalOutputBool = true := by
  simp [TableData.finiteChecks, Bool.and_eq_true, and_assoc]

/-! ## 3. Outcomes -/

/-- The outcome of the finite check. Computed. -/
def runCheck (T : TableData G S) : CheckOutcome :=
  if T.finiteChecks then CheckOutcome.accept else CheckOutcome.reject

/-- A budgeted run. Exceeding the budget reports `exhausted`, which licenses
nothing. -/
def runCheckWithBudget (budget : ℕ) (T : TableData G S) : CheckOutcome :=
  if T.table.card ≤ budget then runCheck T else CheckOutcome.exhausted

theorem finiteChecks_of_accept {T : TableData G S}
    (h : runCheck T = CheckOutcome.accept) : T.finiteChecks = true := by
  by_cases hc : T.finiteChecks = true
  · exact hc
  · rw [runCheck, if_neg (by simpa using hc)] at h
    exact absurd h (by simp)

theorem finiteChecks_of_budget_accept {budget : ℕ} {T : TableData G S}
    (h : runCheckWithBudget budget T = CheckOutcome.accept) :
    T.finiteChecks = true := by
  by_cases hb : T.table.card ≤ budget
  · rw [runCheckWithBudget, if_pos hb] at h
    exact finiteChecks_of_accept h
  · rw [runCheckWithBudget, if_neg hb] at h
    exact absurd h (by simp)

/-- **A resource limit may reject but never accept an incomplete search.** -/
theorem exhausted_of_budget_exceeded {budget : ℕ} {T : TableData G S}
    (hb : ¬ T.table.card ≤ budget) :
    runCheckWithBudget budget T = CheckOutcome.exhausted := by
  rw [runCheckWithBudget, if_neg hb]

/-! ## 4. K12 to K13 -/

/-- **The reflection capstone.** A computed accept, together with the four
semantic bridge obligations, produces the one universal certificate.
Its safety, confinement, port, event and conflict consequences are already
proved in `Gadgets/Contract.lean` as projections of this single object. -/
def certificateOfAccept (T : TableData G S)
    (h : runCheck T = CheckOutcome.accept) (O : T.SemanticObligations) :
    ExactPatchRefinementCertificate G S :=
  let hf := finiteChecks_of_accept h
  let hc := finiteChecks_iff.mp hf
  { Encoded := T.Encoded
    table := T.table
    decode := T.decode
    DeclaredInitial := T.DeclaredInitial
    declaredInitial_admissible := O.declaredInitial_admissible
    initialCover := O.coversInitial
    initial_nonempty := O.initial_nonempty
    decode_admissible := O.admissibleTable
    successor_owned := noEscape_of_bool hc.1
    successor_tabled := O.closed
    ports_wellFormed := portsWellFormed_of_bool hc.2.2.2.1
    Abstract := T.Abstract
    abstract := T.abstract
    Invariant := T.Invariant
    invariant_table := invariant_of_bool hc.2.2.2.2.1
    Refines := T.Refines
    refines_step := refines_of_bool hc.2.2.2.2.2.1
    guard := T.guard
    guard_in_past := guard_of_bool hc.2.2.2.2.2.2.1
    Loser := T.Loser
    loserFootprint := T.loserFootprint
    winnerFuture := T.winnerFuture
    loser_disjoint := loserDisjoint_of_bool hc.2.2.2.2.2.2.2.1
    loser_no_exposed_port := loserNoPort_of_bool hc.2.2.2.2.2.2.2.2.1
    Terminal := T.Terminal
    OutputLabel := T.OutputLabel
    output := T.output
    expectedOutput := T.expectedOutput
    terminal_output := terminalOutput_of_bool hc.2.2.2.2.2.2.2.2.2
    ClaimLabel := T.ClaimLabel
    claim := T.claim
    Compatible := fun a b => T.compatible a b = true
    conflict_classified := conflictClassified_of_bool hc.2.1
    port_declared := portsDeclared_of_bool hc.2.2.1
    outcome := CheckOutcome.accept
    accepted := rfl }

/-- **End-to-end K13, safety side.** -/
theorem confinement_of_accept (T : TableData G S)
    (h : runCheck T = CheckOutcome.accept) (O : T.SemanticObligations)
    {init finish : S.State} {placements : List S.Placement}
    (hinit : T.DeclaredInitial init)
    (run : S.PlacementRun init placements finish) :
    ∀ q ∈ finish.1.support, q ∈ G.footprint.owned :=
  (certificateOfAccept T h O).confinement
    ((certificateOfAccept T h O).reachable_of_declaredInitial hinit) run

/-- **End-to-end K13, escape side.** -/
theorem no_escape_of_accept (T : TableData G S)
    (h : runCheck T = CheckOutcome.accept) (O : T.SemanticObligations)
    {init finish : S.State} {placements : List S.Placement}
    (hinit : T.DeclaredInitial init)
    (run : S.PlacementRun init placements finish)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hattach : S.CanAttach finish p tile) : p ∈ G.footprint.owned :=
  (certificateOfAccept T h O).no_escape_after_run
    ((certificateOfAccept T h O).reachable_of_declaredInitial hinit) run hattach

/-- **End-to-end K13, port side.** -/
theorem port_safety_of_accept (T : TableData G S)
    (h : runCheck T = CheckOutcome.accept) (O : T.SemanticObligations)
    {init finish : S.State} {placements : List S.Placement}
    (hinit : T.DeclaredInitial init)
    (run : S.PlacementRun init placements finish)
    {f : Geometry.Face d} (hface : f ∈ G.footprint.outwardFaces)
    (hglue : ExposedPositiveGlue S finish.1 f) : f ∈ G.ports :=
  (certificateOfAccept T h O).port_safety_after_run
    ((certificateOfAccept T h O).reachable_of_declaredInitial hinit) run hface
    hglue

end Checker
end Tile
