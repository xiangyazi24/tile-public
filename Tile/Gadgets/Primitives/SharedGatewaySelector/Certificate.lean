/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.SharedGatewaySelector.Candidates

/-!
# The selector certificate: one table, two branches

One `ExactPatchRefinementCertificate` over the fixed system of
`Alphabet.lean` and the specification of `Geometry.lean`. No second checker
schema, no second attachment semantics, and — deliberately — **no second
certificate**: a pair of certificates each assuming a winner would hide the
nondeterminism this primitive exists to exhibit.

**Certified reimplementation, not a transcription**, per the labelling rule of
`UNDERSTANDING.md`. A bounded M7 component; not the parametric supertile and
not Theorem 1.3.

## The five exact candidate sets do the work

`Candidates.lean` proves them structurally, and every clause below is read off
them rather than rescanned. The first is the one that matters:

```
candidates selSpec selSystem startState = {(gateCell, select0Tile), (gateCell, select1Tile)}
```

Two candidates, one cell. `conflict_classified` therefore has something to
classify, and `selector_race_real_and_safe` states the whole content of that in
one theorem: the two placements are genuinely enabled, their tiles differ,
their claims differ, the claims are declared compatible in both orders, and
each choice physically annihilates the other for the rest of every run.

## The invariant cannot exclude a branch

For a deterministic gadget the abstract invariant may name the losing phase and
forbid it. Here it may not: both `chose0`/`emitted0` and `chose1`/`emitted1` are
legitimate. The invariant is exactly `phase ≠ bad`, and the work of showing
that no *third* thing happens is done by the exact candidate equalities plus
the successor-closure obligation, not by the invariant.

## What `Loser` being empty does and does not say

`Loser` is the empty predicate, so `loser_disjoint` and `loser_no_exposed_port`
hold with no content. The semantic reason is specific and is proved rather than
asserted: **no losing selector is ever placed**, because both choices target one
cell that can be occupied once. `select1_not_canAttach_after_select0` and its
mirror are the substitute, and they are stronger than a debris bound — they say
the losing placement never happens at all, in any extension of the winning
state.

This closes nothing about M7 loser debris in general, and nothing about
shared-corridor non-interference. Those remain later gates.

## Terminal output is coarse on purpose, and the branch is kept elsewhere

Both completed states report `validBranchCompleted`, so a single
`expectedOutput` covers both nondeterministic outcomes.
`reachable_terminal_exact` is the theorem that keeps the branch identity: it
pins the *concrete* occupancy of the gateway and both output cells at every
terminal reachable state, so the coarse observable cannot be mistaken for a
claim that the two branches are interchangeable.
-/

namespace Tile
namespace Gadgets
namespace SharedGatewaySelector

open Tile.ATAM
open Tile.Checker


/-! ## 1. The abstraction, read off three real cells

The abstraction inspects the full `Option` value at each of the three cells the
gadget can change — the gateway and the two output cells — and returns `bad` for
every occupancy that is not one of the five intended tuples. Testing
`cell = some expectedTile` instead would let an arbitrary *wrong* tile make every
test false and be silently classified `idle`. -/

/-- The abstract state of the selector. -/
inductive Phase
  | idle
  | chose0
  | chose1
  | emitted0
  | emitted1
  | bad
  deriving DecidableEq, Repr

/-- The abstraction, as a total function of the **full occupancy** of the three
cells that matter. Exactly five tuples are good; everything else, wrong tiles
included, is `bad`. -/
def phaseOfCells (g o0 o1 : Option (TileType 3 (GluePort Glue))) : Phase :=
  if (g, o0, o1) = (none, none, none) then Phase.idle
  else if (g, o0, o1) = (some select0Tile, none, none) then Phase.chose0
  else if (g, o0, o1) = (some select0Tile, some out0Tile, none) then
    Phase.emitted0
  else if (g, o0, o1) = (some select1Tile, none, none) then Phase.chose1
  else if (g, o0, o1) = (some select1Tile, none, some out1Tile) then
    Phase.emitted1
  else Phase.bad

/-- The abstraction of a state: read the three cells and classify. -/
def phaseOf (st : selSystem.State) : Phase :=
  phaseOfCells ((st : RawAssembly 3 (GluePort Glue)) gateCell)
    ((st : RawAssembly 3 (GluePort Glue)) out0Cell)
    ((st : RawAssembly 3 (GluePort Glue)) out1Cell)

/-- **The classifier is exhaustive, for arbitrary tiles.** Not five examples: a
single `iff` over three arbitrary `Option (TileType 3 (GluePort Glue))`
arguments, naming the five accepted tuples and nothing else. Proved by case
analysis on the definition, so it is not restricted to the six inventory
tiles. -/
theorem phaseOfCells_ne_bad_iff
    (g o0 o1 : Option (TileType 3 (GluePort Glue))) :
    phaseOfCells g o0 o1 ≠ Phase.bad ↔
      (g, o0, o1) = (none, none, none) ∨
        (g, o0, o1) = (some select0Tile, none, none) ∨
          (g, o0, o1) = (some select0Tile, some out0Tile, none) ∨
            (g, o0, o1) = (some select1Tile, none, none) ∨
              (g, o0, o1) = (some select1Tile, none, some out1Tile) := by
  unfold phaseOfCells
  split_ifs with h1 h2 h3 h4 h5 <;> simp_all

/-! ### Negative audit of the abstraction -/

/-- Both branches populated at once is `bad`: the abstraction does not silently
tolerate the very failure the gadget exists to exclude. -/
theorem phaseOfCells_bothBranches_bad :
    phaseOfCells (some select0Tile) (some out0Tile) (some out1Tile) =
      Phase.bad := by decide

/-- An output without its selector is `bad`. -/
theorem phaseOfCells_outputWithoutSelector_bad :
    phaseOfCells none (some out0Tile) none = Phase.bad := by decide

/-- A wrong tile at the gateway is `bad`, not `idle`. -/
theorem phaseOfCells_wrongGateTile_bad :
    phaseOfCells (some hubTile) none none = Phase.bad := by decide

/-- The wrong branch's output under the other selector is `bad`. -/
theorem phaseOfCells_crossedBranch_bad :
    phaseOfCells (some select0Tile) none (some out1Tile) = Phase.bad := by
  decide

/-! ### The phase readings of the five listed states -/

theorem phase_start : phaseOf startState = Phase.idle := by
  unfold phaseOf
  simp only [startState_val, rawSeed_gate, rawSeed_out0, rawSeed_out1]
  decide

theorem phase_sel0 : phaseOf sel0State = Phase.chose0 := by
  unfold phaseOf
  simp only [sel0State_val, sel0Raw_gate, sel0Raw_out0, sel0Raw_out1]
  decide

theorem phase_sel1 : phaseOf sel1State = Phase.chose1 := by
  unfold phaseOf
  simp only [sel1State_val, sel1Raw_gate, sel1Raw_out0, sel1Raw_out1]
  decide

theorem phase_done0 : phaseOf done0State = Phase.emitted0 := by
  unfold phaseOf
  simp only [done0State_val, done0Raw_gate, done0Raw_out0, done0Raw_out1]
  decide

theorem phase_done1 : phaseOf done1State = Phase.emitted1 := by
  unfold phaseOf
  simp only [done1State_val, done1Raw_gate, done1Raw_out0, done1Raw_out1]
  decide

/-! ## 2. Progress, terminality, and the observable -/

/-- A progress measure, kept for the independent audit `rank_step_exact`. It
is **not** what `Refines` is built from — see below. -/
def rank : Phase → Nat
  | Phase.bad => 0
  | Phase.idle => 1
  | Phase.chose0 => 2
  | Phase.chose1 => 2
  | Phase.emitted0 => 3
  | Phase.emitted1 => 3

/-- **The selector's abstract transition relation, given as its exact edge
set.**

An earlier version of this file used the rank-based
`b ≠ bad ∧ (a = b ∨ rank a < rank b)`. That relation is *branch-blind*: since
`rank chose0 = 2 < 3 = rank emitted1`, it accepts the cross-branch edge
`chose0 → emitted1`, and likewise `chose1 → emitted0` and `idle → emitted_i`.
The concrete gadget never takes such a step — but then `track` and the exact
candidate equalities, not the refinement clause, were carrying the
branch-consistency argument, while the prose credited the clause.

Naming the four real edges instead makes `refinesBool` say exactly what it
appears to say: *every enabled step of every tabled state is one of the four
transitions of the selector automaton*. Nothing is stuttered, because
`rank_step_exact` shows every enabled step changes the phase, and
`ReflTransGen` supplies reflexivity for the empty run by itself. -/
def RefinesStep : Phase → Phase → Bool
  | Phase.idle, Phase.chose0 => true
  | Phase.idle, Phase.chose1 => true
  | Phase.chose0, Phase.emitted0 => true
  | Phase.chose1, Phase.emitted1 => true
  | _, _ => false

/-- The abstract transition relation. -/
def Refines (a b : Phase) : Prop := RefinesStep a b = true

instance : DecidableRel Refines := fun a b => by
  unfold Refines; infer_instance

/-- **Nothing enters `bad`, and no branch crosses.** The four accepted edges,
and the fact that every other pair is refused — including the cross-branch
pairs the old rank-based relation admitted. -/
theorem refines_edges :
    Refines Phase.idle Phase.chose0 ∧ Refines Phase.idle Phase.chose1 ∧
      Refines Phase.chose0 Phase.emitted0 ∧
      Refines Phase.chose1 Phase.emitted1 ∧
      ¬ Refines Phase.chose0 Phase.emitted1 ∧
      ¬ Refines Phase.chose1 Phase.emitted0 ∧
      ¬ Refines Phase.idle Phase.emitted0 ∧
      ¬ Refines Phase.chose0 Phase.bad ∧ ¬ Refines Phase.idle Phase.bad := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- Abstract terminality: a branch has emitted. -/
def Terminal (a : Phase) : Prop := a = Phase.emitted0 ∨ a = Phase.emitted1

instance : DecidablePred Terminal := fun a => by
  unfold Terminal; infer_instance

/-- The observable. Both branches report the same completion, which is what
lets a single `expectedOutput` cover a nondeterministic gadget. Branch identity
is *not* stored here; it is kept by `reachable_terminal_exact`. -/
inductive Completion
  | pending
  | validBranchCompleted
  deriving DecidableEq, Repr

/-- The output reading. -/
def output : Phase → Completion
  | Phase.emitted0 => Completion.validBranchCompleted
  | Phase.emitted1 => Completion.validBranchCompleted
  | _ => Completion.pending

/-! ## 3. Claims, the declared competition, and guards -/

/-- What a placement claims, read from the tile it places. -/
inductive Claim
  | chooseZero
  | chooseOne
  | emitZero
  | emitOne
  | other
  deriving DecidableEq, Repr

/-- The claim of a candidate placement. -/
def claimOf (pt : Geometry.Position 3 × TileType 3 (GluePort Glue)) : Claim :=
  if pt.2 = select0Tile then Claim.chooseZero
  else if pt.2 = select1Tile then Claim.chooseOne
  else if pt.2 = out0Tile then Claim.emitZero
  else if pt.2 = out1Tile then Claim.emitOne
  else Claim.other

/-- **The declared safe competition**, and the only one: the two selector
claims, in both orders. Every other pair is declared incompatible, so the
checker would reject any *other* same-cell race. -/
def compatibleBool : Claim → Claim → Bool
  | Claim.chooseZero, Claim.chooseOne => true
  | Claim.chooseOne, Claim.chooseZero => true
  | _, _ => false

/-- The causal past each claim reads. A selector claim reads the hub that
produced the gateway glue; an output claim reads the gateway cell whose
selector tile it consumes. -/
def guardOf : Claim → Finset (Geometry.Position 3)
  | Claim.chooseZero => {hubCell}
  | Claim.chooseOne => {hubCell}
  | Claim.emitZero => {gateCell}
  | Claim.emitOne => {gateCell}
  | Claim.other => ∅

/-- Cells the surviving branch still has to fill. -/
def winnerFutureOf : Claim → Finset (Geometry.Position 3)
  | Claim.chooseZero => {out0Cell}
  | Claim.chooseOne => {out1Cell}
  | _ => ∅

theorem claim_select0 : claimOf (gateCell, select0Tile) = Claim.chooseZero := by
  decide
theorem claim_select1 : claimOf (gateCell, select1Tile) = Claim.chooseOne := by
  decide
theorem claim_out0 : claimOf (out0Cell, out0Tile) = Claim.emitZero := by decide
theorem claim_out1 : claimOf (out1Cell, out1Tile) = Claim.emitOne := by decide

/-- **The two gateway claims really are different.** Without this the declared
competition would be a competition of a claim with itself. -/
theorem gateway_claims_ne :
    claimOf (gateCell, select0Tile) ≠ claimOf (gateCell, select1Tile) := by
  decide

/-- The declared competition holds in both orders. -/
theorem gateway_compatible :
    compatibleBool (claimOf (gateCell, select0Tile))
        (claimOf (gateCell, select1Tile)) = true ∧
      compatibleBool (claimOf (gateCell, select1Tile))
        (claimOf (gateCell, select0Tile)) = true := by
  constructor <;> decide

/-! ## 4. The five-state table -/

/-- The five listed states: the declared start, the two states in which a
branch has taken the gateway, and the two completed states. -/
inductive Slot
  | start
  | sel0
  | sel1
  | done0
  | done1
  deriving DecidableEq, Repr

/-- The table data. One table, both branches. -/
abbrev data : TableData selSpec selSystem where
  Encoded := Slot
  table := {Slot.start, Slot.sel0, Slot.sel1, Slot.done0, Slot.done1}
  decode := fun e => match e with
    | Slot.start => startState
    | Slot.sel0 => sel0State
    | Slot.sel1 => sel1State
    | Slot.done0 => done0State
    | Slot.done1 => done1State
  DeclaredInitial := fun st => st = startState
  ClaimLabel := Claim
  claimDecEq := inferInstance
  claim := claimOf
  compatible := compatibleBool
  Abstract := Phase
  abstract := phaseOf
  Invariant := fun a => a ≠ Phase.bad
  Refines := Refines
  guard := guardOf
  Loser := fun _ => False
  loserFootprint := fun _ => ∅
  winnerFuture := winnerFutureOf
  Terminal := Terminal
  OutputLabel := Completion
  output := output
  expectedOutput := Completion.validBranchCompleted
  invariantDec := fun _ => inferInstance
  refinesDec := inferInstance
  loserDec := fun _ => inferInstanceAs (Decidable False)
  terminalDec := fun _ => inferInstance
  outputDecEq := inferInstance

/-! ### Shallow readers

Every clause reaches the table only through these `rfl` lemmas and the five
candidate transports. Asking the elaborator to see
`candidates … (data.decode Slot.start)` and `candidates … startState` as
definitionally equal would make it unfold `candidates` on both sides. -/

@[simp] theorem data_decode_start : data.decode Slot.start = startState := rfl
@[simp] theorem data_decode_sel0 : data.decode Slot.sel0 = sel0State := rfl
@[simp] theorem data_decode_sel1 : data.decode Slot.sel1 = sel1State := rfl
@[simp] theorem data_decode_done0 : data.decode Slot.done0 = done0State := rfl
@[simp] theorem data_decode_done1 : data.decode Slot.done1 = done1State := rfl
@[simp] theorem data_claim : data.claim = claimOf := rfl
@[simp] theorem data_guard : data.guard = guardOf := rfl

theorem candidates_data_start :
    candidates selSpec selSystem (data.decode Slot.start) =
      {(gateCell, select0Tile), (gateCell, select1Tile)} := by
  rw [data_decode_start]; exact candidates_start_eq

theorem candidates_data_sel0 :
    candidates selSpec selSystem (data.decode Slot.sel0) =
      {(out0Cell, out0Tile)} := by
  rw [data_decode_sel0]; exact candidates_sel0_eq

theorem candidates_data_sel1 :
    candidates selSpec selSystem (data.decode Slot.sel1) =
      {(out1Cell, out1Tile)} := by
  rw [data_decode_sel1]; exact candidates_sel1_eq

theorem candidates_data_done0 :
    candidates selSpec selSystem (data.decode Slot.done0) = ∅ := by
  rw [data_decode_done0]; exact candidates_done0_eq

theorem candidates_data_done1 :
    candidates selSpec selSystem (data.decode Slot.done1) = ∅ := by
  rw [data_decode_done1]; exact candidates_done1_eq

/-! ## 5. The port audit, argued rather than decided

`portsDeclaredBool` quantifies over `footprint.outwardFaces`, which the kernel
cannot evaluate: the outward family is produced by mapping the `Direction`
enumeration through `Direction.equivProd`, and comparing a face in that image
against a declared face gets stuck inside `List.elem`. So the audit is carried
out as an argument.

The shape is the same at all five states. Positive glue forces the face's cell
to be occupied, which pins it to one of the two, three or four occupied cells.
Each of the six directions at such a cell then falls into exactly one of three
buckets: the cell is a core cell, so no face of it is outward
(`core_face_not_outward`); the tile carries no glue there, so the hypothesis is
absurd; or the glue crosses the boundary, and the face is a declared port. -/

private theorem occupied_of_exposed {A : RawAssembly 3 (GluePort Glue)}
    {f : Geometry.Face 3} (hg : ExposedPositiveGlue selSystem A f) :
    A f.cell ≠ none := by
  intro h
  unfold ExposedPositiveGlue at hg
  rw [h] at hg
  exact hg

theorem portsDeclared_start :
    ∀ f ∈ selSpec.footprint.outwardFaces,
      ExposedPositiveGlue selSystem rawSeed f → f ∈ selSpec.ports := by
  intro f hf hg
  have hne := occupied_of_exposed hg
  have hcell : f.cell = hubCell ∨ f.cell = entranceCell := by
    by_cases h1 : f.cell = hubCell
    · exact Or.inl h1
    · by_cases h2 : f.cell = entranceCell
      · exact Or.inr h2
      · exact absurd (rawSeed_of_ne h1 h2) hne
  rw [selSpec_ports]
  obtain ⟨c, ⟨i, s⟩⟩ := f
  rcases hcell with rfl | rfl
  · exact (core_face_not_outward hubCell_mem_core _ hf).elim
  · fin_cases i <;> cases s <;>
      first
        | exact hg.elim
        | exact (((footprint.mem_outwardFaces_iff _).mp hf).2 (by decide)).elim
        | decide

theorem portsDeclared_sel0 :
    ∀ f ∈ selSpec.footprint.outwardFaces,
      ExposedPositiveGlue selSystem sel0Raw f → f ∈ selSpec.ports := by
  intro f hf hg
  have hne := occupied_of_exposed hg
  have hcell : f.cell = gateCell ∨ f.cell = hubCell ∨ f.cell = entranceCell := by
    by_cases h0 : f.cell = gateCell
    · exact Or.inl h0
    · by_cases h1 : f.cell = hubCell
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : f.cell = entranceCell
        · exact Or.inr (Or.inr h2)
        · refine absurd ?_ hne
          rw [sel0Raw, Configuration.place_of_ne _ _ h0]
          exact rawSeed_of_ne h1 h2
  rw [selSpec_ports]
  obtain ⟨c, ⟨i, s⟩⟩ := f
  rcases hcell with rfl | rfl | rfl
  · exact (core_face_not_outward gateCell_mem_core _ hf).elim
  · exact (core_face_not_outward hubCell_mem_core _ hf).elim
  · fin_cases i <;> cases s <;>
      first
        | exact hg.elim
        | exact (((footprint.mem_outwardFaces_iff _).mp hf).2 (by decide)).elim
        | decide

theorem portsDeclared_sel1 :
    ∀ f ∈ selSpec.footprint.outwardFaces,
      ExposedPositiveGlue selSystem sel1Raw f → f ∈ selSpec.ports := by
  intro f hf hg
  have hne := occupied_of_exposed hg
  have hcell : f.cell = gateCell ∨ f.cell = hubCell ∨ f.cell = entranceCell := by
    by_cases h0 : f.cell = gateCell
    · exact Or.inl h0
    · by_cases h1 : f.cell = hubCell
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : f.cell = entranceCell
        · exact Or.inr (Or.inr h2)
        · refine absurd ?_ hne
          rw [sel1Raw, Configuration.place_of_ne _ _ h0]
          exact rawSeed_of_ne h1 h2
  rw [selSpec_ports]
  obtain ⟨c, ⟨i, s⟩⟩ := f
  rcases hcell with rfl | rfl | rfl
  · exact (core_face_not_outward gateCell_mem_core _ hf).elim
  · exact (core_face_not_outward hubCell_mem_core _ hf).elim
  · fin_cases i <;> cases s <;>
      first
        | exact hg.elim
        | exact (((footprint.mem_outwardFaces_iff _).mp hf).2 (by decide)).elim
        | decide

theorem portsDeclared_done0 :
    ∀ f ∈ selSpec.footprint.outwardFaces,
      ExposedPositiveGlue selSystem done0Raw f → f ∈ selSpec.ports := by
  intro f hf hg
  have hne := occupied_of_exposed hg
  have hcell : f.cell = out0Cell ∨ f.cell = gateCell ∨ f.cell = hubCell ∨
      f.cell = entranceCell := by
    by_cases hout : f.cell = out0Cell
    · exact Or.inl hout
    · by_cases h0 : f.cell = gateCell
      · exact Or.inr (Or.inl h0)
      · by_cases h1 : f.cell = hubCell
        · exact Or.inr (Or.inr (Or.inl h1))
        · by_cases h2 : f.cell = entranceCell
          · exact Or.inr (Or.inr (Or.inr h2))
          · refine absurd ?_ hne
            rw [done0Raw, Configuration.place_of_ne _ _ hout, sel0Raw,
              Configuration.place_of_ne _ _ h0]
            exact rawSeed_of_ne h1 h2
  rw [selSpec_ports]
  obtain ⟨c, ⟨i, s⟩⟩ := f
  rcases hcell with rfl | rfl | rfl | rfl
  · fin_cases i <;> cases s <;>
      first
        | exact hg.elim
        | exact (((footprint.mem_outwardFaces_iff _).mp hf).2 (by decide)).elim
        | decide
  · exact (core_face_not_outward gateCell_mem_core _ hf).elim
  · exact (core_face_not_outward hubCell_mem_core _ hf).elim
  · fin_cases i <;> cases s <;>
      first
        | exact hg.elim
        | exact (((footprint.mem_outwardFaces_iff _).mp hf).2 (by decide)).elim
        | decide

theorem portsDeclared_done1 :
    ∀ f ∈ selSpec.footprint.outwardFaces,
      ExposedPositiveGlue selSystem done1Raw f → f ∈ selSpec.ports := by
  intro f hf hg
  have hne := occupied_of_exposed hg
  have hcell : f.cell = out1Cell ∨ f.cell = gateCell ∨ f.cell = hubCell ∨
      f.cell = entranceCell := by
    by_cases hout : f.cell = out1Cell
    · exact Or.inl hout
    · by_cases h0 : f.cell = gateCell
      · exact Or.inr (Or.inl h0)
      · by_cases h1 : f.cell = hubCell
        · exact Or.inr (Or.inr (Or.inl h1))
        · by_cases h2 : f.cell = entranceCell
          · exact Or.inr (Or.inr (Or.inr h2))
          · refine absurd ?_ hne
            rw [done1Raw, Configuration.place_of_ne _ _ hout, sel1Raw,
              Configuration.place_of_ne _ _ h0]
            exact rawSeed_of_ne h1 h2
  rw [selSpec_ports]
  obtain ⟨c, ⟨i, s⟩⟩ := f
  rcases hcell with rfl | rfl | rfl | rfl
  · fin_cases i <;> cases s <;>
      first
        | exact hg.elim
        | exact (((footprint.mem_outwardFaces_iff _).mp hf).2 (by decide)).elim
        | decide
  · exact (core_face_not_outward gateCell_mem_core _ hf).elim
  · exact (core_face_not_outward hubCell_mem_core _ hf).elim
  · fin_cases i <;> cases s <;>
      first
        | exact hg.elim
        | exact (((footprint.mem_outwardFaces_iff _).mp hf).2 (by decide)).elim
        | decide

/-! ## 6. Admissibility of the five states -/

theorem admissible_sel0 :
    AdmissibleInitial selSystem selSpec.footprint selSpec.env sel0State := by
  rw [← attach_eq_sel0 canAttach_select0_start]
  exact admissibleStart.attach canAttach_select0_start gateCell_mem_owned

theorem admissible_sel1 :
    AdmissibleInitial selSystem selSpec.footprint selSpec.env sel1State := by
  rw [← attach_eq_sel1 canAttach_select1_start]
  exact admissibleStart.attach canAttach_select1_start gateCell_mem_owned

theorem admissible_done0 :
    AdmissibleInitial selSystem selSpec.footprint selSpec.env done0State := by
  rw [← attach_eq_done0 canAttach_out0_sel0]
  exact admissible_sel0.attach canAttach_out0_sel0 out0Cell_mem_owned

theorem admissible_done1 :
    AdmissibleInitial selSystem selSpec.footprint selSpec.env done1State := by
  rw [← attach_eq_done1 canAttach_out1_sel1]
  exact admissible_sel1.attach canAttach_out1_sel1 out1Cell_mem_owned

attribute [local irreducible] candidates

/-! ## 7. The ten finite clauses

Each is proved separately with `decide_eq_true`, which turns `_Bool = true`
into its underlying proposition without asking the kernel to run the decision
procedure over the composed scan. The five exact candidate equalities are
reused rather than rescanned. The clause order matches
`TableData.finiteChecks`. -/

theorem noEscape : data.noEscapeBool = true := by
  apply decide_eq_true
  rintro (_ | _ | _ | _ | _) - pt hpt
  · rw [candidates_data_start] at hpt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpt
    rcases hpt with rfl | rfl
    · exact gateCell_mem_owned
    · exact gateCell_mem_owned
  · rw [candidates_data_sel0, Finset.mem_singleton] at hpt
    subst hpt
    exact out0Cell_mem_owned
  · rw [candidates_data_sel1, Finset.mem_singleton] at hpt
    subst hpt
    exact out1Cell_mem_owned
  · rw [candidates_data_done0] at hpt
    simp at hpt
  · rw [candidates_data_done1] at hpt
    simp at hpt

theorem conflictClassified : data.conflictClassifiedBool = true := by
  apply decide_eq_true
  rintro (_ | _ | _ | _ | _) - pt hpt pt' hpt' -
  · rw [candidates_data_start] at hpt hpt'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpt hpt'
    rcases hpt with rfl | rfl <;> rcases hpt' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inl rfl
  · rw [candidates_data_sel0, Finset.mem_singleton] at hpt hpt'
    subst hpt
    subst hpt'
    exact Or.inl rfl
  · rw [candidates_data_sel1, Finset.mem_singleton] at hpt hpt'
    subst hpt
    subst hpt'
    exact Or.inl rfl
  · rw [candidates_data_done0] at hpt
    simp at hpt
  · rw [candidates_data_done1] at hpt
    simp at hpt

theorem portsDeclared : data.portsDeclaredBool = true := by
  simp only [TableData.portsDeclaredBool, decide_eq_true_eq]
  rintro (_ | _ | _ | _ | _) - f hf hg
  · exact portsDeclared_start f hf hg
  · exact portsDeclared_sel0 f hf hg
  · exact portsDeclared_sel1 f hf hg
  · exact portsDeclared_done0 f hf hg
  · exact portsDeclared_done1 f hf hg

theorem portsWellFormed : data.portsWellFormedBool = true :=
  decide_eq_true selSpec_portsWellFormed

theorem invariant : data.invariantBool = true := by
  apply decide_eq_true
  rintro (_ | _ | _ | _ | _) -
  · change phaseOf startState ≠ Phase.bad
    rw [phase_start]; decide
  · change phaseOf sel0State ≠ Phase.bad
    rw [phase_sel0]; decide
  · change phaseOf sel1State ≠ Phase.bad
    rw [phase_sel1]; decide
  · change phaseOf done0State ≠ Phase.bad
    rw [phase_done0]; decide
  · change phaseOf done1State ≠ Phase.bad
    rw [phase_done1]; decide

theorem refines : data.refinesBool = true := by
  simp only [TableData.refinesBool, decide_eq_true_eq]
  rintro (_ | _ | _ | _ | _) - ⟨q, hq⟩
  · have hq2 := hq
    rw [candidates_data_start] at hq2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq2
    rcases hq2 with rfl | rfl
    · have hstep : selSystem.attachState startState gateCell select0Tile
          (canAttach_of_mem_candidates selSpec selSystem hq) = sel0State :=
        attach_eq_sel0 _
      change Refines (phaseOf startState)
        (phaseOf (selSystem.attachState startState gateCell select0Tile
          (canAttach_of_mem_candidates selSpec selSystem hq)))
      rw [hstep, phase_start, phase_sel0]
      decide
    · have hstep : selSystem.attachState startState gateCell select1Tile
          (canAttach_of_mem_candidates selSpec selSystem hq) = sel1State :=
        attach_eq_sel1 _
      change Refines (phaseOf startState)
        (phaseOf (selSystem.attachState startState gateCell select1Tile
          (canAttach_of_mem_candidates selSpec selSystem hq)))
      rw [hstep, phase_start, phase_sel1]
      decide
  · have hq2 := hq
    rw [candidates_data_sel0, Finset.mem_singleton] at hq2
    subst hq2
    have hstep : selSystem.attachState sel0State out0Cell out0Tile
        (canAttach_of_mem_candidates selSpec selSystem hq) = done0State :=
      attach_eq_done0 _
    change Refines (phaseOf sel0State)
      (phaseOf (selSystem.attachState sel0State out0Cell out0Tile
        (canAttach_of_mem_candidates selSpec selSystem hq)))
    rw [hstep, phase_sel0, phase_done0]
    decide
  · have hq2 := hq
    rw [candidates_data_sel1, Finset.mem_singleton] at hq2
    subst hq2
    have hstep : selSystem.attachState sel1State out1Cell out1Tile
        (canAttach_of_mem_candidates selSpec selSystem hq) = done1State :=
      attach_eq_done1 _
    change Refines (phaseOf sel1State)
      (phaseOf (selSystem.attachState sel1State out1Cell out1Tile
        (canAttach_of_mem_candidates selSpec selSystem hq)))
    rw [hstep, phase_sel1, phase_done1]
    decide
  · have hq2 := hq
    rw [candidates_data_done0] at hq2
    simp at hq2
  · have hq2 := hq
    rw [candidates_data_done1] at hq2
    simp at hq2

theorem guard : data.guardBool = true := by
  apply decide_eq_true
  rintro (_ | _ | _ | _ | _) - pt hpt q hq
  · rw [candidates_data_start] at hpt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpt
    rcases hpt with rfl | rfl <;>
      · replace hq : q ∈ ({hubCell} : Finset (Geometry.Position 3)) := hq
        rw [Finset.mem_singleton] at hq
        subst hq
        change rawSeed hubCell ≠ none
        simp
  · rw [candidates_data_sel0, Finset.mem_singleton] at hpt
    subst hpt
    replace hq : q ∈ ({gateCell} : Finset (Geometry.Position 3)) := hq
    rw [Finset.mem_singleton] at hq
    subst hq
    change sel0Raw gateCell ≠ none
    simp
  · rw [candidates_data_sel1, Finset.mem_singleton] at hpt
    subst hpt
    replace hq : q ∈ ({gateCell} : Finset (Geometry.Position 3)) := hq
    rw [Finset.mem_singleton] at hq
    subst hq
    change sel1Raw gateCell ≠ none
    simp
  · rw [candidates_data_done0] at hpt
    simp at hpt
  · rw [candidates_data_done1] at hpt
    simp at hpt

theorem loserDisjoint : data.loserDisjointBool = true := by
  apply decide_eq_true
  rintro (_ | _ | _ | _ | _) - pt hpt pt' hpt' hL - <;> exact (hL : False).elim

theorem loserNoPort : data.loserNoPortBool = true := by
  apply decide_eq_true
  rintro (_ | _ | _ | _ | _) - pt hpt hL dir - <;> exact (hL : False).elim

theorem terminalOutput : data.terminalOutputBool = true := by
  apply decide_eq_true
  rintro (_ | _ | _ | _ | _) - hterm
  · change Terminal (phaseOf startState) at hterm
    rw [phase_start] at hterm
    rcases hterm with h | h <;> exact absurd h (by decide)
  · change Terminal (phaseOf sel0State) at hterm
    rw [phase_sel0] at hterm
    rcases hterm with h | h <;> exact absurd h (by decide)
  · change Terminal (phaseOf sel1State) at hterm
    rw [phase_sel1] at hterm
    rcases hterm with h | h <;> exact absurd h (by decide)
  · change output (phaseOf done0State) = Completion.validBranchCompleted
    rw [phase_done0]
    rfl
  · change output (phaseOf done1State) = Completion.validBranchCompleted
    rw [phase_done1]
    rfl

/-- The finite conjunction, assembled from the ten clauses. -/
theorem finiteChecks : data.finiteChecks = true :=
  finiteChecks_iff.mpr
    ⟨noEscape, conflictClassified, portsDeclared, portsWellFormed, invariant,
      refines, guard, loserDisjoint, loserNoPort, terminalOutput⟩

/-! ## 8. The semantic obligations, and the accepted certificate

`closed` ranges over `candidates`, which is the *raw* semantic successor set of
`ExactSuccessor.lean`, not a set already filtered by any clause of this table.
That is what keeps the closure obligation from assuming its own conclusion. -/

theorem obligations : data.SemanticObligations where
  declaredInitial_admissible := by rintro init rfl; exact admissibleStart
  initial_nonempty := ⟨startState, rfl⟩
  admissibleTable := by
    rintro (_ | _ | _ | _ | _) -
    · exact admissibleStart
    · exact admissible_sel0
    · exact admissible_sel1
    · exact admissible_done0
    · exact admissible_done1
  coversInitial := by
    rintro init rfl
    exact ⟨Slot.start, by simp, rfl⟩
  closed := by
    rintro (_ | _ | _ | _ | _) - pt hpt
    · rw [candidates_data_start] at hpt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpt
      rcases hpt with rfl | rfl
      · exact ⟨Slot.sel0, by simp, rfl⟩
      · exact ⟨Slot.sel1, by simp, rfl⟩
    · rw [candidates_data_sel0, Finset.mem_singleton] at hpt
      subst hpt
      exact ⟨Slot.done0, by simp, rfl⟩
    · rw [candidates_data_sel1, Finset.mem_singleton] at hpt
      subst hpt
      exact ⟨Slot.done1, by simp, rfl⟩
    · rw [candidates_data_done0] at hpt
      simp at hpt
    · rw [candidates_data_done1] at hpt
      simp at hpt

/-- **The executable finite check accepts the selector.** -/
theorem accept : runCheck data = CheckOutcome.accept := by
  unfold runCheck
  rw [if_pos finiteChecks]

/-- **The selector certificate.** One object, both branches. -/
noncomputable def certificate :
    ExactPatchRefinementCertificate selSpec selSystem :=
  certificateOfAccept data accept obligations

end SharedGatewaySelector
end Gadgets
end Tile
