/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.BitReader.Certificate

/-!
# The two completion traces, and two negative controls

**Certified reimplementation, not a transcription** (`UNDERSTANDING.md:1111`).

## Liveness here, safety elsewhere — the two must not be bridged

A `FiniteTraceWitness` is existential. It exhibits *one* schedule that reaches
the declared output, and that is all it says. It gives no information about
other schedules, and nothing in this module derives universal safety from it.
Conversely nothing derives reachability from a certificate. The separation is
deliberate: a closed finite table is not liveness, and one successful run is
not safety under all schedules.

## The negative controls

A negative control here is a **kernel-checked rejection** of a **physical**
mutation: one blocker is removed from the gadget, the mutated table is run
through the same `runCheck`, and it comes back `reject`. A mutation that only
changes the semantics is not a control, because the checker might not notice
it; a rendered picture is not a control at all.

Two details decide whether such a control means anything.

* A blocker is an **immutable environment fact**, so deleting it has to change
  the `EnvironmentMode`, not only the raw configuration. Emptying the up cell
  while keeping `mode0` produces a state that fails `Agrees` by construction —
  an object outside the model — and a rejection proved against that would prove
  nothing. Each control below therefore defines a genuine blocker-free
  environment and proves it realizable before using it.
* `runCheck` never inspects `SemanticObligations.closed`, so a one-state table
  that quietly omits the bad successor would accept and would prove nothing.
  Each control therefore *includes* the offending successor explicitly.

  The two-state tables below are **minimal countertables, not
  `SemanticObligations`-complete certificates**, and they are not closed: with
  the blocker gone the initial state enables both outputs, and after either one
  the other is still attachable, so exact closure needs four states covering
  `waiting`, `zero`, `one`, `both`. That closure is not built, and none is
  needed — every complete table for the mutated environment would have to
  contain the wrong successor exhibited here, and containing it is already
  enough to falsify the invariant clause. A countertable need not enumerate the
  complete closure, precisely because rejection is monotone in what the table
  contains.

The two controls are the two blockers, mode 0 and mode 1, symmetrically. A
misstated declared output is kept afterwards as a unit test of the checker, and
deleting the entrance is recorded as what it is — a semantic change the checker
does *not* reject.
-/

namespace Tile
namespace Gadgets
namespace BitReader

open Tile.ATAM
open Tile.Checker


/-! ## 1. The mode-0 trace: the reader reports `OD` -/

/-- The single placement of the mode-0 read. -/
def placement0 : system.Placement := ⟨downCell, downTile⟩

/-- The mode-0 trace, rechecked step by step against the kernel candidate set.
The end state is `next0`, defined once in `Certificate.lean`; no second name is
introduced for the same semantic state. -/
theorem checked0 : TraceChecked (spec mode0) system state0 [placement0] next0 := by
  refine TraceChecked.cons (placement := placement0) ?_ ?_
  · rw [candidates0_eq]; exact Finset.mem_singleton_self _
  · simp only [placement0]
    rw [attach0_eq_next0 _]
    exact TraceChecked.nil _

/-- The declared mode-0 goal: the down output port exposes positive glue. -/
def goal0 (st : system.State) : Prop :=
  ExposedPositiveGlue system st.1 downPort

theorem goal0_next0 : goal0 next0 := by
  rw [goal0, next0_val]
  decide

/-- **The mode-0 completion witness.** -/
noncomputable def witness0 : FiniteTraceWitness (spec mode0) system where
  initial := state0
  admissible := admissible0
  placements := [placement0]
  final := next0
  checked := checked0
  goal := goal0
  reached := goal0_next0

/-! ## 2. The mode-1 trace: the reader reports `OU` -/

/-- The single placement of the mode-1 read. -/
def placement1 : system.Placement := ⟨upCell, upTile⟩

theorem checked1 : TraceChecked (spec mode1) system state1 [placement1] next1 := by
  refine TraceChecked.cons (placement := placement1) ?_ ?_
  · rw [candidates1_eq]; exact Finset.mem_singleton_self _
  · simp only [placement1]
    rw [attach1_eq_next1 _]
    exact TraceChecked.nil _

/-- The declared mode-1 goal: the up output port exposes positive glue. -/
def goal1 (st : system.State) : Prop :=
  ExposedPositiveGlue system st.1 upPort

theorem goal1_next1 : goal1 next1 := by
  rw [goal1, next1_val]
  decide

/-- **The mode-1 completion witness.** -/
noncomputable def witness1 : FiniteTraceWitness (spec mode1) system where
  initial := state1
  admissible := admissible1
  placements := [placement1]
  final := next1
  checked := checked1
  goal := goal1
  reached := goal1_next1

/-! ## 3. The two capstone liveness statements -/

/-- **Mode 0 completes.** A genuine semantic placement run reaches a state
whose down output port exposes positive glue. -/
theorem mode0_reaches_output :
    system.PlacementRun state0 [placement0] next0 ∧ goal0 next0 :=
  ⟨witness0.run, witness0.goal_reached⟩

/-- **Mode 1 completes.** -/
theorem mode1_reaches_output :
    system.PlacementRun state1 [placement1] next1 ∧ goal1 next1 :=
  ⟨witness1.run, witness1.goal_reached⟩

/-! ## 4. Negative controls

Each control deletes one blocker — from the environment as well as from the
configuration — puts the wrong successor that deletion makes available into the
table, names the single finite clause that turns false, and concludes
`runCheck … = reject`. The table is a minimal countertable, not a closed one;
see the module header. -/

/-! ### 4.1 The mode-0 blocker -/

/-- Mode 0 with the blocker fact removed. Three facts, not four: this is a real
environment, and the state below is realizable in it. -/
def mode0NoBlock : EnvironmentMode 3 Glue where
  factList :=
    {(entranceCell, entranceTile), (selCell, sel0Tile), (supp0Cell, supp0Tile)}
  factUnique := by decide

theorem card_mode0NoBlock_facts : mode0NoBlock.factList.card = 3 := by decide

/-- The mode-0 configuration with the blocker deleted. Still legal: the
remaining four cells are the path `entrance — arm — selector — support`. -/
def raw0NoBlock : RawAssembly 3 (GluePort Glue) := fun p =>
  if p = armCell then some armTile
  else if p = entranceCell then some entranceTile
  else if p = selCell then some sel0Tile
  else if p = supp0Cell then some supp0Tile
  else none

/-- The four occupied cells of the blocker-free mode-0 configuration. -/
def cellsNoBlock : Set (Geometry.Position 3) :=
  {armCell, entranceCell, selCell, supp0Cell}

theorem raw0NoBlock_support : raw0NoBlock.support = cellsNoBlock := by
  ext q
  simp only [Configuration.support, Set.mem_setOf_eq, cellsNoBlock,
    Set.mem_insert_iff, Set.mem_singleton_iff, raw0NoBlock]
  by_cases h1 : q = armCell
  · subst h1; simp
  · by_cases h2 : q = entranceCell
    · subst h2; simp [h1]
    · by_cases h3 : q = selCell
      · subst h3; simp [h1, h2]
      · by_cases h4 : q = supp0Cell
        · subst h4; simp [h1, h2, h3]
        · simp [h1, h2, h3, h4]

theorem bondNB_arm_entrance :
    ATAM.Bonded gluePhysics.interactionLaw raw0NoBlock armCell entranceCell := by
  refine ⟨Geometry.Face.mk armCell xm, rfl, ?_, ?_⟩
  · exact (step_arm_entrance).symm
  · unfold PositiveBond; decide

theorem bondNB_arm_sel :
    ATAM.Bonded gluePhysics.interactionLaw raw0NoBlock armCell selCell := by
  refine ⟨Geometry.Face.mk armCell yp, rfl, ?_, ?_⟩
  · exact (step_arm_sel).symm
  · unfold PositiveBond; decide

theorem bondNB_sel_supp :
    ATAM.Bonded gluePhysics.interactionLaw raw0NoBlock selCell supp0Cell := by
  refine ⟨Geometry.Face.mk selCell zp, rfl, ?_, ?_⟩
  · exact (step_sel_supp0).symm
  · unfold PositiveBond; decide

private theorem memNB_arm : armCell ∈ cellsNoBlock := by simp [cellsNoBlock]
private theorem memNB_entrance : entranceCell ∈ cellsNoBlock := by
  simp [cellsNoBlock]
private theorem memNB_sel : selCell ∈ cellsNoBlock := by simp [cellsNoBlock]
private theorem memNB_supp : supp0Cell ∈ cellsNoBlock := by simp [cellsNoBlock]

private abbrev ENB : Geometry.Position 3 → Geometry.Position 3 → Prop :=
  Geometry.RestrictedEdge (ATAM.Bonded gluePhysics.interactionLaw raw0NoBlock)
    cellsNoBlock

private theorem ENB_symm {a b : Geometry.Position 3} (h : ENB a b) : ENB b a := by
  obtain ⟨ha, hb, hab⟩ := h
  exact ⟨hb, ha, hab.symm⟩

private theorem hubNB : ∀ x ∈ cellsNoBlock,
    Relation.ReflTransGen ENB armCell x := by
  intro x hx
  simp only [cellsNoBlock, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single
      ⟨memNB_arm, memNB_entrance, bondNB_arm_entrance⟩
  · exact Relation.ReflTransGen.single ⟨memNB_arm, memNB_sel, bondNB_arm_sel⟩
  · exact (Relation.ReflTransGen.single
      ⟨memNB_arm, memNB_sel, bondNB_arm_sel⟩).tail
      ⟨memNB_sel, memNB_supp, bondNB_sel_supp⟩

private theorem hubNB' : ∀ x ∈ cellsNoBlock,
    Relation.ReflTransGen ENB x armCell := by
  intro x hx
  simp only [cellsNoBlock, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single
      (ENB_symm ⟨memNB_arm, memNB_entrance, bondNB_arm_entrance⟩)
  · exact Relation.ReflTransGen.single
      (ENB_symm ⟨memNB_arm, memNB_sel, bondNB_arm_sel⟩)
  · exact (Relation.ReflTransGen.single
      (ENB_symm ⟨memNB_sel, memNB_supp, bondNB_sel_supp⟩)).tail
      (ENB_symm ⟨memNB_arm, memNB_sel, bondNB_arm_sel⟩)

theorem raw0NoBlock_bindingConnected :
    ATAM.BindingConnected gluePhysics.interactionLaw raw0NoBlock := by
  rw [ATAM.BindingConnected, raw0NoBlock_support]
  intro x hx y hy
  exact (hubNB' x hx).trans (hubNB y hy)

theorem raw0NoBlock_stable : Stable 1 gluePhysics.interactionLaw raw0NoBlock :=
  ATAM.stable_one_of_bindingConnected raw0NoBlock_bindingConnected

theorem raw0NoBlock_isAssembly : IsAssembly raw0NoBlock := by
  refine ⟨?_, ?_⟩
  · rw [raw0NoBlock_support]; exact ⟨armCell, memNB_arm⟩
  · rw [raw0NoBlock_support]
    intro x hx y hy
    have hmono : ∀ a b, ENB a b →
        Geometry.RestrictedEdge Geometry.Adjacent cellsNoBlock a b := by
      rintro a b ⟨ha, hb, f, hcell, hnb, -⟩
      refine ⟨ha, hb, ?_⟩
      rcases f with ⟨c, e⟩
      subst hcell; subst hnb
      exact Geometry.Adjacent.of_step _ e
    have hlift : ∀ {a b}, Relation.ReflTransGen ENB a b →
        Relation.ReflTransGen
          (Geometry.RestrictedEdge Geometry.Adjacent cellsNoBlock) a b := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact ih.tail (hmono _ _ hstep)
    exact hlift ((hubNB' x hx).trans (hubNB y hy))

theorem raw0NoBlock_usesOnly : UsesOnly tileSet raw0NoBlock := by
  intro q candidate hq
  by_cases h1 : q = armCell
  · subst h1; simp [raw0NoBlock] at hq; simp [← hq, tileSet]
  · by_cases h2 : q = entranceCell
    · subst h2; simp [raw0NoBlock, h1] at hq; simp [← hq, tileSet]
    · by_cases h3 : q = selCell
      · subst h3; simp [raw0NoBlock, h1, h2] at hq; simp [← hq, tileSet]
      · by_cases h4 : q = supp0Cell
        · subst h4; simp [raw0NoBlock, h1, h2, h3] at hq; simp [← hq, tileSet]
        · simp [raw0NoBlock, h1, h2, h3, h4] at hq

/-- **The blocker-free mode-0 configuration is a legal system state**:
inventory-only, connected, stable. -/
def stateNoBlock : system.State :=
  ⟨raw0NoBlock, raw0NoBlock_usesOnly, raw0NoBlock_isAssembly, raw0NoBlock_stable⟩

@[simp] theorem stateNoBlock_val :
    (stateNoBlock : RawAssembly 3 (GluePort Glue)) = raw0NoBlock := rfl

/-- **The mutated environment is realizable**, so the control is a statement
about a gadget that exists rather than about an out-of-model configuration. -/
theorem admissible_noBlock :
    AdmissibleInitial system footprint mode0NoBlock stateNoBlock where
  confined := by
    intro q hq
    rw [stateNoBlock_val, raw0NoBlock_support] at hq
    simp only [cellsNoBlock, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact armCell_mem_owned
    · exact entranceCell_mem_owned
    · exact selCell_mem_owned
    · exact supp0Cell_mem_owned
  agrees := by unfold EnvironmentMode.Agrees; decide

theorem realizable_noBlock : Realizable system footprint mode0NoBlock :=
  Realizable.of_admissibleInitial admissible_noBlock

/-- **The blocker really is what stops the wrong branch.** With it gone the up
branch satisfies the full semantic `CanAttach`, not merely a positive-glue side
condition. Contrast `mode0_blocks_up`: the blocker works by occupying a cell,
not by any special power. -/
theorem canAttach_noBlock : system.CanAttach stateNoBlock upCell upTile := by
  decide

/-- The state reached by taking that wrong step. -/
def stateNoBlockUp : system.State :=
  ⟨raw0NoBlock.place upCell upTile,
    by simpa only [system.attachState_val, stateNoBlock_val] using
      (system.attachState stateNoBlock upCell upTile canAttach_noBlock).2⟩

@[simp] theorem stateNoBlockUp_val :
    (stateNoBlockUp : RawAssembly 3 (GluePort Glue)) =
      raw0NoBlock.place upCell upTile := rfl

/-- **The decoded wrong state is the actual semantic attachment**, not merely a
state whose raw formula was written to look like one. Without this bridge the
countertable could in principle decode to something the dynamics never
produces. -/
theorem attach_noBlock_eq_stateNoBlockUp
    (h : system.CanAttach stateNoBlock upCell upTile) :
    system.attachState stateNoBlock upCell upTile h = stateNoBlockUp :=
  Subtype.ext (by rw [system.attachState_val, stateNoBlock_val]; rfl)

theorem phase_stateNoBlockUp : phaseOf stateNoBlockUp = Phase.one := by
  unfold phaseOf; rw [stateNoBlockUp_val]; decide

/-- The mode-0 countertable over the blocker-free environment. Every field
other than the two states is `data0`'s. It lists the initial state and the
wrong successor; it is deliberately not closed, since any closed table for this
environment would have to contain that successor too. -/
abbrev badData0 : TableData (spec mode0NoBlock) system where
  Encoded := Bool
  table := {false, true}
  decode := fun b => if b then stateNoBlockUp else stateNoBlock
  DeclaredInitial := fun st => st = stateNoBlock
  ClaimLabel := Phase
  claimDecEq := inferInstance
  claim := claimOf
  compatible := fun _ _ => false
  Abstract := Phase
  abstract := phaseOf
  Invariant := fun a => a ≠ Phase.one ∧ a ≠ Phase.both
  Refines := PhaseRefines
  guard := fun _ => {armCell}
  Loser := fun _ => False
  loserFootprint := fun _ => ∅
  winnerFuture := fun _ => reservedWinnerFuture0
  Terminal := fun a => a ≠ Phase.waiting
  OutputLabel := Phase
  output := id
  expectedOutput := Phase.zero
  invariantDec := fun _ => inferInstance
  refinesDec := inferInstance
  loserDec := fun _ => inferInstanceAs (Decidable False)
  terminalDec := fun _ => inferInstance
  outputDecEq := inferInstance

@[simp] theorem badData0_table :
    badData0.table = ({false, true} : Finset Bool) := rfl
@[simp] theorem badData0_decode_true :
    badData0.decode true = stateNoBlockUp := rfl

/-- The clause that turns false: the tabled successor reads `one`, which the
mode-0 invariant excludes. -/
theorem badData0_invariant_false : badData0.invariantBool = false := by
  simp only [TableData.invariantBool, decide_eq_false_iff_not]
  intro h
  have h1 : phaseOf stateNoBlockUp ≠ Phase.one ∧
      phaseOf stateNoBlockUp ≠ Phase.both := h true (by simp)
  exact h1.1 phase_stateNoBlockUp

theorem badData0_finiteChecks_false : badData0.finiteChecks = false := by
  simp [TableData.finiteChecks, badData0_invariant_false]

/-- **Negative control 1: delete the mode-0 blocker and the checker rejects.** -/
theorem control_mode0_blocker_rejects :
    runCheck badData0 = CheckOutcome.reject := by
  unfold runCheck
  rw [if_neg (by simp [badData0_finiteChecks_false])]

/-! ### 4.2 The mode-1 blocker, symmetrically -/

/-- Mode 1 with the blocker fact removed. -/
def mode1NoBlock : EnvironmentMode 3 Glue where
  factList :=
    {(entranceCell, entranceTile), (selCell, sel1Tile), (supp1Cell, supp1Tile)}
  factUnique := by decide

theorem card_mode1NoBlock_facts : mode1NoBlock.factList.card = 3 := by decide

/-- The mode-1 configuration with the blocker deleted. -/
def raw1NoBlock : RawAssembly 3 (GluePort Glue) := fun p =>
  if p = armCell then some armTile
  else if p = entranceCell then some entranceTile
  else if p = selCell then some sel1Tile
  else if p = supp1Cell then some supp1Tile
  else none

/-- The four occupied cells of the blocker-free mode-1 configuration. -/
def cellsNoBlock1 : Set (Geometry.Position 3) :=
  {armCell, entranceCell, selCell, supp1Cell}

theorem raw1NoBlock_support : raw1NoBlock.support = cellsNoBlock1 := by
  ext q
  simp only [Configuration.support, Set.mem_setOf_eq, cellsNoBlock1,
    Set.mem_insert_iff, Set.mem_singleton_iff, raw1NoBlock]
  by_cases h1 : q = armCell
  · subst h1; simp
  · by_cases h2 : q = entranceCell
    · subst h2; simp [h1]
    · by_cases h3 : q = selCell
      · subst h3; simp [h1, h2]
      · by_cases h4 : q = supp1Cell
        · subst h4; simp [h1, h2, h3]
        · simp [h1, h2, h3, h4]

theorem bondNB1_arm_entrance :
    ATAM.Bonded gluePhysics.interactionLaw raw1NoBlock armCell entranceCell := by
  refine ⟨Geometry.Face.mk armCell xm, rfl, ?_, ?_⟩
  · exact (step_arm_entrance).symm
  · unfold PositiveBond; decide

theorem bondNB1_arm_sel :
    ATAM.Bonded gluePhysics.interactionLaw raw1NoBlock armCell selCell := by
  refine ⟨Geometry.Face.mk armCell yp, rfl, ?_, ?_⟩
  · exact (step_arm_sel).symm
  · unfold PositiveBond; decide

theorem bondNB1_sel_supp :
    ATAM.Bonded gluePhysics.interactionLaw raw1NoBlock selCell supp1Cell := by
  refine ⟨Geometry.Face.mk selCell zm, rfl, ?_, ?_⟩
  · exact (step_sel_supp1).symm
  · unfold PositiveBond; decide

private theorem memNB1_arm : armCell ∈ cellsNoBlock1 := by simp [cellsNoBlock1]
private theorem memNB1_entrance : entranceCell ∈ cellsNoBlock1 := by
  simp [cellsNoBlock1]
private theorem memNB1_sel : selCell ∈ cellsNoBlock1 := by simp [cellsNoBlock1]
private theorem memNB1_supp : supp1Cell ∈ cellsNoBlock1 := by simp [cellsNoBlock1]

private abbrev ENB1 : Geometry.Position 3 → Geometry.Position 3 → Prop :=
  Geometry.RestrictedEdge (ATAM.Bonded gluePhysics.interactionLaw raw1NoBlock)
    cellsNoBlock1

private theorem ENB1_symm {a b : Geometry.Position 3} (h : ENB1 a b) :
    ENB1 b a := by
  obtain ⟨ha, hb, hab⟩ := h
  exact ⟨hb, ha, hab.symm⟩

private theorem hubNB1 : ∀ x ∈ cellsNoBlock1,
    Relation.ReflTransGen ENB1 armCell x := by
  intro x hx
  simp only [cellsNoBlock1, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single
      ⟨memNB1_arm, memNB1_entrance, bondNB1_arm_entrance⟩
  · exact Relation.ReflTransGen.single ⟨memNB1_arm, memNB1_sel, bondNB1_arm_sel⟩
  · exact (Relation.ReflTransGen.single
      ⟨memNB1_arm, memNB1_sel, bondNB1_arm_sel⟩).tail
      ⟨memNB1_sel, memNB1_supp, bondNB1_sel_supp⟩

private theorem hubNB1' : ∀ x ∈ cellsNoBlock1,
    Relation.ReflTransGen ENB1 x armCell := by
  intro x hx
  simp only [cellsNoBlock1, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single
      (ENB1_symm ⟨memNB1_arm, memNB1_entrance, bondNB1_arm_entrance⟩)
  · exact Relation.ReflTransGen.single
      (ENB1_symm ⟨memNB1_arm, memNB1_sel, bondNB1_arm_sel⟩)
  · exact (Relation.ReflTransGen.single
      (ENB1_symm ⟨memNB1_sel, memNB1_supp, bondNB1_sel_supp⟩)).tail
      (ENB1_symm ⟨memNB1_arm, memNB1_sel, bondNB1_arm_sel⟩)

theorem raw1NoBlock_bindingConnected :
    ATAM.BindingConnected gluePhysics.interactionLaw raw1NoBlock := by
  rw [ATAM.BindingConnected, raw1NoBlock_support]
  intro x hx y hy
  exact (hubNB1' x hx).trans (hubNB1 y hy)

theorem raw1NoBlock_stable : Stable 1 gluePhysics.interactionLaw raw1NoBlock :=
  ATAM.stable_one_of_bindingConnected raw1NoBlock_bindingConnected

theorem raw1NoBlock_isAssembly : IsAssembly raw1NoBlock := by
  refine ⟨?_, ?_⟩
  · rw [raw1NoBlock_support]; exact ⟨armCell, memNB1_arm⟩
  · rw [raw1NoBlock_support]
    intro x hx y hy
    have hmono : ∀ a b, ENB1 a b →
        Geometry.RestrictedEdge Geometry.Adjacent cellsNoBlock1 a b := by
      rintro a b ⟨ha, hb, f, hcell, hnb, -⟩
      refine ⟨ha, hb, ?_⟩
      rcases f with ⟨c, e⟩
      subst hcell; subst hnb
      exact Geometry.Adjacent.of_step _ e
    have hlift : ∀ {a b}, Relation.ReflTransGen ENB1 a b →
        Relation.ReflTransGen
          (Geometry.RestrictedEdge Geometry.Adjacent cellsNoBlock1) a b := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact ih.tail (hmono _ _ hstep)
    exact hlift ((hubNB1' x hx).trans (hubNB1 y hy))

theorem raw1NoBlock_usesOnly : UsesOnly tileSet raw1NoBlock := by
  intro q candidate hq
  by_cases h1 : q = armCell
  · subst h1; simp [raw1NoBlock] at hq; simp [← hq, tileSet]
  · by_cases h2 : q = entranceCell
    · subst h2; simp [raw1NoBlock, h1] at hq; simp [← hq, tileSet]
    · by_cases h3 : q = selCell
      · subst h3; simp [raw1NoBlock, h1, h2] at hq; simp [← hq, tileSet]
      · by_cases h4 : q = supp1Cell
        · subst h4; simp [raw1NoBlock, h1, h2, h3] at hq; simp [← hq, tileSet]
        · simp [raw1NoBlock, h1, h2, h3, h4] at hq

/-- **The blocker-free mode-1 configuration is a legal system state.** -/
def stateNoBlock1 : system.State :=
  ⟨raw1NoBlock, raw1NoBlock_usesOnly, raw1NoBlock_isAssembly, raw1NoBlock_stable⟩

@[simp] theorem stateNoBlock1_val :
    (stateNoBlock1 : RawAssembly 3 (GluePort Glue)) = raw1NoBlock := rfl

theorem admissible_noBlock1 :
    AdmissibleInitial system footprint mode1NoBlock stateNoBlock1 where
  confined := by
    intro q hq
    rw [stateNoBlock1_val, raw1NoBlock_support] at hq
    simp only [cellsNoBlock1, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact armCell_mem_owned
    · exact entranceCell_mem_owned
    · exact selCell_mem_owned
    · exact supp1Cell_mem_owned
  agrees := by unfold EnvironmentMode.Agrees; decide

theorem realizable_noBlock1 : Realizable system footprint mode1NoBlock :=
  Realizable.of_admissibleInitial admissible_noBlock1

/-- **The mode-1 blocker is load-bearing too.** -/
theorem canAttach_noBlock1 :
    system.CanAttach stateNoBlock1 downCell downTile := by
  decide

/-- The state reached by taking the mode-1 wrong step. -/
def stateNoBlock1Down : system.State :=
  ⟨raw1NoBlock.place downCell downTile,
    by simpa only [system.attachState_val, stateNoBlock1_val] using
      (system.attachState stateNoBlock1 downCell downTile canAttach_noBlock1).2⟩

@[simp] theorem stateNoBlock1Down_val :
    (stateNoBlock1Down : RawAssembly 3 (GluePort Glue)) =
      raw1NoBlock.place downCell downTile := rfl

/-- The mode-1 bridge. -/
theorem attach_noBlock1_eq_stateNoBlock1Down
    (h : system.CanAttach stateNoBlock1 downCell downTile) :
    system.attachState stateNoBlock1 downCell downTile h = stateNoBlock1Down :=
  Subtype.ext (by rw [system.attachState_val, stateNoBlock1_val]; rfl)

theorem phase_stateNoBlock1Down : phaseOf stateNoBlock1Down = Phase.zero := by
  unfold phaseOf; rw [stateNoBlock1Down_val]; decide

/-- The mode-1 countertable over the blocker-free environment: initial state
plus the wrong successor. Not closed, for the same reason. -/
abbrev badData1 : TableData (spec mode1NoBlock) system where
  Encoded := Bool
  table := {false, true}
  decode := fun b => if b then stateNoBlock1Down else stateNoBlock1
  DeclaredInitial := fun st => st = stateNoBlock1
  ClaimLabel := Phase
  claimDecEq := inferInstance
  claim := claimOf
  compatible := fun _ _ => false
  Abstract := Phase
  abstract := phaseOf
  Invariant := fun a => a ≠ Phase.zero ∧ a ≠ Phase.both
  Refines := PhaseRefines
  guard := fun _ => {armCell}
  Loser := fun _ => False
  loserFootprint := fun _ => ∅
  winnerFuture := fun _ => reservedWinnerFuture1
  Terminal := fun a => a ≠ Phase.waiting
  OutputLabel := Phase
  output := id
  expectedOutput := Phase.one
  invariantDec := fun _ => inferInstance
  refinesDec := inferInstance
  loserDec := fun _ => inferInstanceAs (Decidable False)
  terminalDec := fun _ => inferInstance
  outputDecEq := inferInstance

@[simp] theorem badData1_table :
    badData1.table = ({false, true} : Finset Bool) := rfl
@[simp] theorem badData1_decode_true :
    badData1.decode true = stateNoBlock1Down := rfl

theorem badData1_invariant_false : badData1.invariantBool = false := by
  simp only [TableData.invariantBool, decide_eq_false_iff_not]
  intro h
  have h1 : phaseOf stateNoBlock1Down ≠ Phase.zero ∧
      phaseOf stateNoBlock1Down ≠ Phase.both := h true (by simp)
  exact h1.1 phase_stateNoBlock1Down

theorem badData1_finiteChecks_false : badData1.finiteChecks = false := by
  simp [TableData.finiteChecks, badData1_invariant_false]

/-- **Negative control 2: delete the mode-1 blocker and the checker rejects.** -/
theorem control_mode1_blocker_rejects :
    runCheck badData1 = CheckOutcome.reject := by
  unfold runCheck
  rw [if_neg (by simp [badData1_finiteChecks_false])]

/-! ### 4.3 A checker unit test, not a physical control

Nothing is deleted here: the states and transitions are exactly `data0`'s, and
only the *claim* is falsified — the table now asserts that mode 0 reports
`one`. The terminal-output clause catches it. This is what makes
`mode0_terminal_output` a result rather than a restatement, but it is a test of
the checker, not a control on the gadget, and it is not counted as one. -/

abbrev misstatedOutput0 : TableData (spec mode0) system :=
  { data0 with expectedOutput := Phase.one }

@[simp] theorem misstatedOutput0_table :
    misstatedOutput0.table = ({false, true} : Finset Bool) := rfl

theorem misstatedOutput0_terminalOutput_false :
    misstatedOutput0.terminalOutputBool = false := by
  simp only [TableData.terminalOutputBool, decide_eq_false_iff_not]
  intro h
  have hterm : phaseOf next0 ≠ Phase.waiting := by rw [phase_next0]; decide
  have h1 : phaseOf next0 = Phase.one := h true (by simp) hterm
  rw [phase_next0] at h1
  exact absurd h1 (by decide)

theorem misstatedOutput0_finiteChecks_false :
    misstatedOutput0.finiteChecks = false := by
  simp [TableData.finiteChecks, misstatedOutput0_terminalOutput_false]

/-- Misstate the declared output and the checker rejects. -/
theorem misstated_output_rejects :
    runCheck misstatedOutput0 = CheckOutcome.reject := by
  unfold runCheck
  rw [if_neg (by simp [misstatedOutput0_finiteChecks_false])]

/-! ### 4.4 The entrance: a mutation deliberately *not* claimed as a control

Deleting the entrance fact does change the semantics — the declared entrance
port stops exposing positive glue, recorded below — but it is **not** a checker
rejection and is not presented as one. With the entrance cell empty,
`entranceTile` simply re-attaches there and the run rejoins the real mode-0
behaviour, so no finite clause is violated. The entrance is load-bearing for the
*port declaration*, not for the safety argument. Calling this a negative control
would be a fabricated result. -/

/-- The mode-0 configuration with the entrance fact deleted. -/
def raw0NoEntrance : RawAssembly 3 (GluePort Glue) := fun p =>
  if p = armCell then some armTile
  else if p = selCell then some sel0Tile
  else if p = supp0Cell then some supp0Tile
  else if p = upCell then some block0Tile
  else none

/-- **The declared entrance port is backed by a real occupied cell.** In the
real mode-0 state the entrance port exposes positive glue; delete the entrance
fact and it does not. A statement about the port declaration, not a
rejection. -/
theorem entrancePort_backed_by_occupied_cell :
    ExposedPositiveGlue system raw0 entrancePort ∧
      ¬ ExposedPositiveGlue system raw0NoEntrance entrancePort := by
  constructor
  · decide
  · decide

end BitReader
end Gadgets
end Tile
