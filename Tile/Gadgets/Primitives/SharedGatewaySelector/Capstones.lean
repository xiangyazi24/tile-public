/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.SharedGatewaySelector.Certificate

/-!
# What the accepted selector certificate proves

Two groups of results.

**Universal (section 2).** Everything the certificate wrapper of
`Gadgets/Contract.lean` gives: every finite run from the declared start stays
inside the owned region, enables no attachment outside it, exposes positive
glue on an outward face only at a declared port, and reports
`validBranchCompleted` if it is terminal. Nothing here consumes a trace.

**Reachability and exclusion (sections 3–5).** Section 2 quantifies over runs
but derives no reachability, so it cannot by itself rule out a *third* outcome.
`track` supplies the missing middle by induction over `PlacementRun`: the five
tabled states are closed under attachment, so every reachable state is one of
them. From that:

* `reachable_terminal_exact` — a run with no further candidate has ended at one
  of exactly two concrete states, and the theorem pins the occupancy of the
  gateway and of **both** output cells, so the coarse shared observable cannot
  be read as "the branches are interchangeable";
* `at_most_one_winner` — no reachable state has both outputs placed;
* `selector_race_real_and_safe` — the whole content of the classified conflict
  in one statement.

Section 6 answers the standard vacuity objections one by one: the five decoded
states are pairwise distinct, no reachable candidate carries the default claim,
every enabled step raises the abstract rank by exactly one, and each guard cell
really carries the tile that *produces* the glue the claim consumes rather than
merely being occupied.
-/

namespace Tile
namespace Gadgets
namespace SharedGatewaySelector

open Tile.ATAM
open Tile.Checker

attribute [local irreducible] candidates


/-! ## 1. Reading the certificate -/

@[simp] theorem certificate_claim : certificate.claim = claimOf := rfl
@[simp] theorem certificate_table : certificate.table = data.table := rfl
@[simp] theorem certificate_decode : certificate.decode = data.decode := rfl

/-- The declared start is reachable in the table's sense — because it is the
declared initial state, not because a slot happens to decode to it. -/
theorem reachable_start : certificate.Reachable startState :=
  certificate.reachable_of_declaredInitial (rfl : startState = startState)

/-! ## 2. The universal capstone

All-run safety and output correctness, taken from the accepted certificate
through the wrappers of `Gadgets/Contract.lean`. -/

/-- **The selector capstone.** Every finite run from the declared start is
confined to the owned region, enables no attachment outside it, exposes
positive outward glue only at a declared port, and — if its abstract state is
terminal — reports that a valid branch completed. -/
theorem selector_universal {finish : selSystem.State}
    {ps : List selSystem.Placement}
    (run : selSystem.PlacementRun startState ps finish) :
    (∀ q ∈ (finish : RawAssembly 3 (GluePort Glue)).support,
        q ∈ selSpec.footprint.owned) ∧
      (∀ {p : Geometry.Position 3} {t : TileType 3 (GluePort Glue)},
        selSystem.CanAttach finish p t → p ∈ selSpec.footprint.owned) ∧
      (∀ {f : Geometry.Face 3}, f ∈ selSpec.footprint.outwardFaces →
        ExposedPositiveGlue selSystem (finish : RawAssembly 3 (GluePort Glue)) f →
          f ∈ selSpec.ports) ∧
      (Terminal (phaseOf finish) →
        output (phaseOf finish) = Completion.validBranchCompleted) :=
  ⟨certificate.confinement reachable_start run,
   fun h => certificate.no_escape_after_run reachable_start run h,
   fun hf hg => certificate.port_safety_after_run reachable_start run hf hg,
   fun ht => certificate.terminal_output_correct reachable_start run ht⟩

/-- **Every finite run refines abstractly.** The all-run refinement half of
obligation 8, specialised to this selector: along any finite run from the
declared start the abstract phase moves by a reflexive-transitive chain of
`Refines` steps. Kept as a separate theorem so that `selector_universal`'s
API stays stable, mirroring the bit-reader-chain surface. -/
theorem selector_refines_of_run {finish : selSystem.State}
    {ps : List selSystem.Placement}
    (run : selSystem.PlacementRun startState ps finish) :
    Relation.ReflTransGen certificate.Refines (phaseOf startState)
      (phaseOf finish) :=
  certificate.refines_of_run reachable_start run

/-! ## 3. Determinism of the state set

The attached state depends on the cell and the tile, not on the legality proof.
Needed because the candidate equalities identify the pair while a run carries
its own `CanAttach` term. -/

theorem attach_congr {st : selSystem.State} {p p' : Geometry.Position 3}
    {t t' : TileType 3 (GluePort Glue)} (hp : p = p') (ht : t = t')
    (h : selSystem.CanAttach st p t) (h' : selSystem.CanAttach st p' t') :
    selSystem.attachState st p t h = selSystem.attachState st p' t' h' := by
  subst hp; subst ht; rfl

/-- **The five tabled states are closed under attachment**, so every state
reachable from the declared start is one of them. Proved by induction over
`PlacementRun` from the five candidate equalities; no new attachment semantics
is introduced, and no schedule is privileged. -/
theorem track {s finish : selSystem.State} {ps : List selSystem.Placement}
    (run : selSystem.PlacementRun s ps finish) :
    (s = startState ∨ s = sel0State ∨ s = sel1State ∨ s = done0State ∨
        s = done1State) →
      (finish = startState ∨ finish = sel0State ∨ finish = sel1State ∨
        finish = done0State ∨ finish = done1State) := by
  induction run with
  | nil s => exact id
  | @cons before fin placement rest enabled tail ih =>
      intro hs
      refine ih ?_
      rcases hs with hs | hs | hs | hs | hs
      · subst hs
        have hmem := mem_candidates_of_canAttach selSpec selSystem
          admissibleStart.confined enabled
        rw [candidates_start_eq] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
          at hmem
        rcases hmem with ⟨hp, ht⟩ | ⟨hp, ht⟩
        · refine Or.inr (Or.inl ?_)
          rw [attach_congr hp ht enabled (hp ▸ ht ▸ enabled)]
          exact attach_eq_sel0 _
        · refine Or.inr (Or.inr (Or.inl ?_))
          rw [attach_congr hp ht enabled (hp ▸ ht ▸ enabled)]
          exact attach_eq_sel1 _
      · subst hs
        have hmem := mem_candidates_of_canAttach selSpec selSystem
          admissible_sel0.confined enabled
        rw [candidates_sel0_eq, Finset.mem_singleton, Prod.ext_iff] at hmem
        refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        rw [attach_congr hmem.1 hmem.2 enabled (hmem.1 ▸ hmem.2 ▸ enabled)]
        exact attach_eq_done0 _
      · subst hs
        have hmem := mem_candidates_of_canAttach selSpec selSystem
          admissible_sel1.confined enabled
        rw [candidates_sel1_eq, Finset.mem_singleton, Prod.ext_iff] at hmem
        refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        rw [attach_congr hmem.1 hmem.2 enabled (hmem.1 ▸ hmem.2 ▸ enabled)]
        exact attach_eq_done1 _
      · subst hs
        have hmem := mem_candidates_of_canAttach selSpec selSystem
          admissible_done0.confined enabled
        rw [candidates_done0_eq] at hmem
        exact absurd hmem (Finset.notMem_empty _)
      · subst hs
        have hmem := mem_candidates_of_canAttach selSpec selSystem
          admissible_done1.confined enabled
        rw [candidates_done1_eq] at hmem
        exact absurd hmem (Finset.notMem_empty _)

/-- Every state reachable from the declared start is one of the five. -/
theorem reachable_states {finish : selSystem.State}
    {ps : List selSystem.Placement}
    (run : selSystem.PlacementRun startState ps finish) :
    finish = startState ∨ finish = sel0State ∨ finish = sel1State ∨
      finish = done0State ∨ finish = done1State :=
  track run (Or.inl rfl)

/-! ## 4. The exact terminal dichotomy

The shared `expectedOutput` deliberately forgets which branch ran. This theorem
is what keeps that information, and it states it in the concrete assembly
rather than in the classifier: at a terminal reachable state the gateway holds
one named selector, that branch's output cell holds its named output tile, and
the **other** branch's output cell is empty. -/

theorem reachable_terminal_exact {finish : selSystem.State}
    {ps : List selSystem.Placement}
    (run : selSystem.PlacementRun startState ps finish)
    (hterm : candidates selSpec selSystem finish = ∅) :
    (finish = done0State ∧
        (finish : RawAssembly 3 (GluePort Glue)) gateCell = some select0Tile ∧
        (finish : RawAssembly 3 (GluePort Glue)) out0Cell = some out0Tile ∧
        (finish : RawAssembly 3 (GluePort Glue)) out1Cell = none ∧
        phaseOf finish = Phase.emitted0) ∨
      (finish = done1State ∧
        (finish : RawAssembly 3 (GluePort Glue)) gateCell = some select1Tile ∧
        (finish : RawAssembly 3 (GluePort Glue)) out1Cell = some out1Tile ∧
        (finish : RawAssembly 3 (GluePort Glue)) out0Cell = none ∧
        phaseOf finish = Phase.emitted1) := by
  rcases reachable_states run with rfl | rfl | rfl | rfl | rfl
  · rw [candidates_start_eq] at hterm
    exact absurd hterm (by simp)
  · rw [candidates_sel0_eq] at hterm
    exact absurd hterm (Finset.singleton_ne_empty _)
  · rw [candidates_sel1_eq] at hterm
    exact absurd hterm (Finset.singleton_ne_empty _)
  · exact Or.inl ⟨rfl, by simp, by simp, by simp, phase_done0⟩
  · exact Or.inr ⟨rfl, by simp, by simp, by simp, phase_done1⟩

/-- **A terminal reachable state reports a completed branch.** The coarse
observable, now with reachability behind it. -/
theorem reachable_terminal_output {finish : selSystem.State}
    {ps : List selSystem.Placement}
    (run : selSystem.PlacementRun startState ps finish)
    (hterm : candidates selSpec selSystem finish = ∅) :
    output (phaseOf finish) = Completion.validBranchCompleted := by
  rcases reachable_terminal_exact run hterm with ⟨-, -, -, -, hp⟩ | ⟨-, -, -, -, hp⟩ <;>
    rw [hp] <;> rfl

/-- **At most one winner.** No state reachable from the declared start has both
branch outputs in place. -/
theorem at_most_one_winner {finish : selSystem.State}
    {ps : List selSystem.Placement}
    (run : selSystem.PlacementRun startState ps finish) :
    ¬ ((finish : RawAssembly 3 (GluePort Glue)) out0Cell ≠ none ∧
      (finish : RawAssembly 3 (GluePort Glue)) out1Cell ≠ none) := by
  rcases reachable_states run with rfl | rfl | rfl | rfl | rfl <;>
    rintro ⟨h0, h1⟩ <;> simp_all

/-- **The gateway holds at most one selector, and it decides the branch.** -/
theorem gateway_decides {finish : selSystem.State}
    {ps : List selSystem.Placement}
    (run : selSystem.PlacementRun startState ps finish) :
    (finish : RawAssembly 3 (GluePort Glue)) gateCell = none ∨
      ((finish : RawAssembly 3 (GluePort Glue)) gateCell = some select0Tile ∧
        (finish : RawAssembly 3 (GluePort Glue)) out1Cell = none) ∨
      ((finish : RawAssembly 3 (GluePort Glue)) gateCell = some select1Tile ∧
        (finish : RawAssembly 3 (GluePort Glue)) out0Cell = none) := by
  rcases reachable_states run with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (Or.inl ⟨by simp, by simp⟩)
  · exact Or.inr (Or.inr ⟨by simp, by simp⟩)
  · exact Or.inr (Or.inl ⟨by simp, by simp⟩)
  · exact Or.inr (Or.inr ⟨by simp, by simp⟩)

/-! ## 5. The classified conflict is not vacuous

`conflict_classified` is a clause about same-cell candidate pairs. Declaring
two labels compatible and checking a Boolean would satisfy it with no content.
The theorem below is the content: the pair exists, the tiles differ, the claims
differ, the **certificate's own** classification returns the compatible
disjunct rather than the equal-claims one, and each resolution physically
annihilates the other for the remainder of every run. -/

/-- The certificate itself classifies the gateway pair as a *competition*, not
as two names for one claim. -/
theorem certificate_conflict_at_gateway :
    certificate.Compatible (certificate.claim (gateCell, select0Tile))
      (certificate.claim (gateCell, select1Tile)) := by
  rcases certificate.conflict_classification reachable_start
      canAttach_select0_start canAttach_select1_start with heq | hcompat
  · exact absurd heq gateway_claims_ne
  · exact hcompat

/-- **The whole content of the race, in one statement.** -/
theorem selector_race_real_and_safe :
    selSystem.CanAttach startState gateCell select0Tile ∧
      selSystem.CanAttach startState gateCell select1Tile ∧
      select0Tile ≠ select1Tile ∧
      claimOf (gateCell, select0Tile) = Claim.chooseZero ∧
      claimOf (gateCell, select1Tile) = Claim.chooseOne ∧
      claimOf (gateCell, select0Tile) ≠ claimOf (gateCell, select1Tile) ∧
      compatibleBool (claimOf (gateCell, select0Tile))
        (claimOf (gateCell, select1Tile)) = true ∧
      compatibleBool (claimOf (gateCell, select1Tile))
        (claimOf (gateCell, select0Tile)) = true ∧
      candidates selSpec selSystem sel0State = {(out0Cell, out0Tile)} ∧
      candidates selSpec selSystem sel1State = {(out1Cell, out1Tile)} ∧
      (∀ {finish : selSystem.State} {ps : List selSystem.Placement},
        selSystem.PlacementRun sel0State ps finish →
          ¬ selSystem.CanAttach finish gateCell select1Tile) ∧
      (∀ {finish : selSystem.State} {ps : List selSystem.Placement},
        selSystem.PlacementRun sel1State ps finish →
          ¬ selSystem.CanAttach finish gateCell select0Tile) :=
  ⟨canAttach_select0_start, canAttach_select1_start, select0Tile_ne_select1Tile,
    claim_select0, claim_select1, gateway_claims_ne, gateway_compatible.1,
    gateway_compatible.2, candidates_sel0_eq, candidates_sel1_eq,
    fun run => select1_not_canAttach_after_select0 run,
    fun run => select0_not_canAttach_after_select1 run⟩

/-! ## 6. Answers to the standard vacuity objections -/

/-- **The port audit is not vacuous.** `port_declared` is an implication, so it
holds trivially at any state exposing no outward positive glue. It does not
hold trivially here: at the declared start the entrance really exposes `OE`
across the boundary, and each completed state really exposes its output glue —
each on a face that is genuinely outward and genuinely declared. Without this
witness a reviewer could dismiss the whole port discipline as empty. -/
theorem port_audit_nonvacuous :
    (entrancePort ∈ selSpec.footprint.outwardFaces ∧
        ExposedPositiveGlue selSystem rawSeed entrancePort ∧
        entrancePort ∈ selSpec.ports) ∧
      (out0Port ∈ selSpec.footprint.outwardFaces ∧
        ExposedPositiveGlue selSystem done0Raw out0Port ∧
        out0Port ∈ selSpec.ports) ∧
      (out1Port ∈ selSpec.footprint.outwardFaces ∧
        ExposedPositiveGlue selSystem done1Raw out1Port ∧
        out1Port ∈ selSpec.ports) :=
  ⟨⟨entrancePort_mem_outwardFaces, by decide, by decide⟩,
   ⟨out0Port_mem_outwardFaces, by decide, by decide⟩,
   ⟨out1Port_mem_outwardFaces, by decide, by decide⟩⟩

/-- **The refinement clause now carries branch consistency itself.** With
`Refines` given as the exact four-edge automaton, `refinesBool = true` says
every enabled step of every tabled state is one of the selector's real
transitions — in particular no step crosses branches. The rank-based relation
this replaced admitted `chose0 → emitted1`, so the branch-consistency argument
was silently resting on `track` instead. -/
theorem refines_is_branch_consistent :
    Refines Phase.chose0 Phase.emitted0 ∧
      Refines Phase.chose1 Phase.emitted1 ∧
      ¬ Refines Phase.chose0 Phase.emitted1 ∧
      ¬ Refines Phase.chose1 Phase.emitted0 :=
  ⟨refines_edges.2.2.1, refines_edges.2.2.2.1, refines_edges.2.2.2.2.1,
    refines_edges.2.2.2.2.2.1⟩

private theorem ne_of_phase_ne {s t : selSystem.State}
    (h : phaseOf s ≠ phaseOf t) : s ≠ t := fun heq => h (by rw [heq])

/-- **The five encodings decode to five distinct states.** Without this, five
slots could certify fewer than five states. -/
theorem five_states_distinct :
    startState ≠ sel0State ∧ startState ≠ sel1State ∧
      startState ≠ done0State ∧ startState ≠ done1State ∧
      sel0State ≠ sel1State ∧ sel0State ≠ done0State ∧
      sel0State ≠ done1State ∧ sel1State ≠ done0State ∧
      sel1State ≠ done1State ∧ done0State ≠ done1State :=
  ⟨ne_of_phase_ne (by rw [phase_start, phase_sel0]; decide),
   ne_of_phase_ne (by rw [phase_start, phase_sel1]; decide),
   ne_of_phase_ne (by rw [phase_start, phase_done0]; decide),
   ne_of_phase_ne (by rw [phase_start, phase_done1]; decide),
   ne_of_phase_ne (by rw [phase_sel0, phase_sel1]; decide),
   ne_of_phase_ne (by rw [phase_sel0, phase_done0]; decide),
   ne_of_phase_ne (by rw [phase_sel0, phase_done1]; decide),
   ne_of_phase_ne (by rw [phase_sel1, phase_done0]; decide),
   ne_of_phase_ne (by rw [phase_sel1, phase_done1]; decide),
   ne_of_phase_ne (by rw [phase_done0, phase_done1]; decide)⟩

/-- **No reachable candidate carries the default claim.** Otherwise an
unexpected competitor could evade the interesting compatibility case by falling
into `other`. -/
theorem no_other_claim {e : Slot} (_he : e ∈ data.table)
    {pt : Geometry.Position 3 × TileType 3 (GluePort Glue)}
    (hpt : pt ∈ candidates selSpec selSystem (data.decode e)) :
    claimOf pt ≠ Claim.other := by
  clear _he
  rcases e with _ | _ | _ | _ | _
  · rw [candidates_data_start] at hpt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpt
    rcases hpt with rfl | rfl <;> decide
  · rw [candidates_data_sel0, Finset.mem_singleton] at hpt
    subst hpt; decide
  · rw [candidates_data_sel1, Finset.mem_singleton] at hpt
    subst hpt; decide
  · rw [candidates_data_done0] at hpt
    simp at hpt
  · rw [candidates_data_done1] at hpt
    simp at hpt

/-- **Every enabled step raises the abstract rank by exactly one.** The exact
refinement automaton already excludes stutter; this independent numerical
audit confirms that no concrete placement is invisible to the abstraction. -/
theorem rank_step_exact {e : Slot} (_he : e ∈ data.table)
    {pt : Geometry.Position 3 × TileType 3 (GluePort Glue)}
    (hpt : pt ∈ candidates selSpec selSystem (data.decode e)) :
    rank (phaseOf (selSystem.attachState (data.decode e) pt.1 pt.2
        (canAttach_of_mem_candidates selSpec selSystem hpt))) =
      rank (phaseOf (data.decode e)) + 1 := by
  clear _he
  rcases e with _ | _ | _ | _ | _
  · have hpt2 := hpt
    rw [candidates_data_start] at hpt2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpt2
    rcases hpt2 with rfl | rfl
    · rw [show selSystem.attachState (data.decode Slot.start) gateCell select0Tile
        (canAttach_of_mem_candidates selSpec selSystem hpt) = sel0State from
          attach_eq_sel0 _, phase_sel0, data_decode_start, phase_start]
      rfl
    · rw [show selSystem.attachState (data.decode Slot.start) gateCell select1Tile
        (canAttach_of_mem_candidates selSpec selSystem hpt) = sel1State from
          attach_eq_sel1 _, phase_sel1, data_decode_start, phase_start]
      rfl
  · have hpt2 := hpt
    rw [candidates_data_sel0, Finset.mem_singleton] at hpt2
    subst hpt2
    rw [show selSystem.attachState (data.decode Slot.sel0) out0Cell out0Tile
      (canAttach_of_mem_candidates selSpec selSystem hpt) = done0State from
        attach_eq_done0 _, phase_done0, data_decode_sel0, phase_sel0]
    rfl
  · have hpt2 := hpt
    rw [candidates_data_sel1, Finset.mem_singleton] at hpt2
    subst hpt2
    rw [show selSystem.attachState (data.decode Slot.sel1) out1Cell out1Tile
      (canAttach_of_mem_candidates selSpec selSystem hpt) = done1State from
        attach_eq_done1 _, phase_done1, data_decode_sel1, phase_sel1]
    rfl
  · rw [candidates_data_done0] at hpt
    simp at hpt
  · rw [candidates_data_done1] at hpt
    simp at hpt

/-! ### The guards are causal, not ceremonial

`guardBool` only forces the guarded cells to be occupied. These theorems say
what is occupying them, and that the occupant is the tile whose exposed glue is
the one the claim's own tile consumes across the shared face. -/

/-- **At the declared start, a selector claim's guard cell carries the hub, and
the hub is the producer of the gateway glue the selector consumes.** -/
theorem guard_reads_producer_start :
    ∀ pt ∈ candidates selSpec selSystem startState,
      ∀ q ∈ guardOf (claimOf pt),
        (startState : RawAssembly 3 (GluePort Glue)) q = some hubTile ∧
          hubTile xp = some Glue.G ∧ pt.2 xm = some Glue.G ∧
            Geometry.Position.translate xm.step pt.1 = q := by
  intro pt hpt q hq
  rw [candidates_start_eq] at hpt
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpt
  rcases hpt with rfl | rfl
  · rw [claim_select0] at hq
    rw [show guardOf Claim.chooseZero =
      ({hubCell} : Finset (Geometry.Position 3)) from rfl,
      Finset.mem_singleton] at hq
    subst hq
    exact ⟨by simp, by decide, by decide, tr_xm_gate⟩
  · rw [claim_select1] at hq
    rw [show guardOf Claim.chooseOne =
      ({hubCell} : Finset (Geometry.Position 3)) from rfl,
      Finset.mem_singleton] at hq
    subst hq
    exact ⟨by simp, by decide, by decide, tr_xm_gate⟩

/-- **After branch 0 has won, the output claim's guard cell carries the very
selector whose branch glue the output tile consumes.** -/
theorem guard_reads_producer_sel0 :
    ∀ pt ∈ candidates selSpec selSystem sel0State,
      ∀ q ∈ guardOf (claimOf pt),
        (sel0State : RawAssembly 3 (GluePort Glue)) q = some select0Tile ∧
          select0Tile zm = some Glue.B0 ∧ pt.2 zp = some Glue.B0 ∧
            Geometry.Position.translate zp.step pt.1 = q := by
  intro pt hpt q hq
  rw [candidates_sel0_eq, Finset.mem_singleton] at hpt
  subst hpt
  rw [claim_out0] at hq
  rw [show guardOf Claim.emitZero = ({gateCell} : Finset (Geometry.Position 3))
    from rfl, Finset.mem_singleton] at hq
  subst hq
  exact ⟨by simp, by decide, by decide, tr_zp_out0⟩

/-- The branch-1 mirror. -/
theorem guard_reads_producer_sel1 :
    ∀ pt ∈ candidates selSpec selSystem sel1State,
      ∀ q ∈ guardOf (claimOf pt),
        (sel1State : RawAssembly 3 (GluePort Glue)) q = some select1Tile ∧
          select1Tile zp = some Glue.B1 ∧ pt.2 zm = some Glue.B1 ∧
            Geometry.Position.translate zm.step pt.1 = q := by
  intro pt hpt q hq
  rw [candidates_sel1_eq, Finset.mem_singleton] at hpt
  subst hpt
  rw [claim_out1] at hq
  rw [show guardOf Claim.emitOne = ({gateCell} : Finset (Geometry.Position 3))
    from rfl, Finset.mem_singleton] at hq
  subst hq
  exact ⟨by simp, by decide, by decide, tr_zm_out1⟩

end SharedGatewaySelector
end Gadgets
end Tile
