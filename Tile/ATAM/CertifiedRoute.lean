/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Data.List.TakeDrop
import Tile.ATAM.Frontier
import Tile.ATAM.CanonicalSegment

/-!
# Finite routes certified by carried attachment frontiers

An open route owns a finite list of placements and names one further handoff.
Its stages are indexed by prefixes of the combined list.  A certified route
stores, at every owned prefix, both a genuine `PlacementRun` and an
`EnabledFrontier` whose sole move is the next route placement.  Consequently
the ordinary whole-lattice `ExactOpenCanonicalCandidates` predicate follows
without re-running a coordinate classifier for arbitrary syntactic prefixes.

This module is a finite packaging layer.  It neither manufactures the initial
frontier nor proves a construction's local face and inventory facts.  Those
remain the physical obligations used to build the carried frontiers.  It also
does not replace the event-configuration invariant needed to classify every
finite or omega execution of the complete simulator.
-/

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The position--tile pair represented by a placement. -/
def Placement.move {S : System d Label} (placement : S.Placement) :
    Geometry.Position d × TileType d (GluePort Label) :=
  (placement.position, placement.tile)

/-- A finite open route with `N` owned placements and one named handoff. -/
structure OpenRoute (S : System d Label) (N : ℕ) where
  /-- Placements owned by this route, in chronological order. -/
  owned : List S.Placement
  /-- The owned list has the advertised finite length. -/
  owned_length : owned.length = N
  /-- The first placement owned by the next route segment. -/
  handoff : S.Placement

namespace OpenRoute

variable {S : System d Label} {N : ℕ} (route : S.OpenRoute N)

/-- The owned placements followed by the handoff exactly once. -/
def full : List S.Placement := route.owned ++ [route.handoff]

/-- The combined route has one more placement than its owned part. -/
@[simp]
theorem length_full : route.full.length = N + 1 := by
  simp [full, route.owned_length]

/-- The placement at a bounded stage index of the combined route. -/
def nodeAt (i : Fin (N + 1)) : S.Placement :=
  route.full.get ⟨i.1, by rw [route.length_full]; exact i.2⟩

/-- The chronological placements strictly before a bounded stage index. -/
def prior (i : Fin (N + 1)) : List S.Placement :=
  route.full.take i.1

/-- The zero-stage prefix contains no placements. -/
@[simp]
theorem prefix_zero : route.prior 0 = [] := by
  simp [prior]

/-- The last owned stage has exactly the owned placement list as its prefix. -/
theorem prefix_last : route.prior (Fin.last N) = route.owned := by
  simp [prior, full, route.owned_length]

/-- At the last owned stage, the next placement is the named handoff. -/
theorem at_last : route.nodeAt (Fin.last N) = route.handoff := by
  simp [nodeAt, full, route.owned_length]

/-- Extending one bounded prefix appends exactly the placement at that index. -/
theorem prefix_succ (i : Fin N) :
    route.prior i.castSucc ++ [route.nodeAt i.castSucc] = route.prior i.succ := by
  unfold prior nodeAt
  exact List.take_concat_get' route.full i.1 (by
    rw [route.length_full]
    exact Nat.lt_succ_of_lt i.2)

/-- A bounded prefix followed by its indexed placement and the remaining drop
reconstructs the combined route. -/
theorem prefix_at_drop (i : Fin (N + 1)) :
    route.full = route.prior i ++ route.nodeAt i :: route.full.drop (i.1 + 1) := by
  rw [prior, nodeAt]
  nth_rw 1 [← List.take_append_drop (i.1 + 1) route.full]
  rw [← List.take_concat_get' route.full i.1 (by
    rw [route.length_full]
    exact i.2)]
  simp

/-- The indexed placement is precisely the element that may immediately
extend its bounded prefix. -/
theorem next_decomposition_iff (i : Fin (N + 1)) (placement : S.Placement) :
    (∃ trailing, route.full = route.prior i ++ placement :: trailing) ↔
      placement = route.nodeAt i := by
  constructor
  · rintro ⟨trailing, equality⟩
    have canonical := route.prefix_at_drop i
    have tails : placement :: trailing =
        route.nodeAt i :: route.full.drop (i.1 + 1) :=
      List.append_cancel_left (equality.symm.trans canonical)
    exact (List.cons.inj tails).1
  · rintro rfl
    exact ⟨route.full.drop (i.1 + 1), route.prefix_at_drop i⟩

/-- Every prefix of the owned list is the bounded prefix indexed by its own
length. -/
theorem eq_prefix_of_isPrefix {leading : List S.Placement}
    (hprefix : leading <+: route.owned) :
    leading = route.prior ⟨leading.length, by
      apply Nat.lt_succ_of_le
      simpa [route.owned_length] using hprefix.length_le⟩ := by
  apply List.prefix_iff_eq_take.mp
  exact hprefix.trans (route.owned.prefix_append [route.handoff])

end OpenRoute

/-- The support prescribed by the actual chronological prefix at one route
stage.  This is a model set, not an independently asserted assembly. -/
def OpenRoute.supportAt {S : System d Label} {N : ℕ} (route : S.OpenRoute N)
    (start : S.State) (i : Fin (N + 1)) : Set (Geometry.Position d) :=
  start.1.support ∪ PlacementRun.placedSupport (route.prior i)

/-- The reachable state and exact carried frontier at one owned route prefix. -/
structure OpenRouteStage {S : System d Label} {N : ℕ}
    (route : S.OpenRoute N) (start : S.State) (i : Fin (N + 1)) where
  /-- The state reached after the indexed prefix. -/
  state : S.State
  /-- A genuine run reaches that state using exactly the indexed prefix. -/
  run : S.PlacementRun start (route.prior i) state
  /-- The exact whole-lattice attachment frontier at that state. -/
  frontier : EnabledFrontier S state
  /-- The next indexed route placement is the frontier's sole move. -/
  singleton : frontier.moves = {(route.nodeAt i).move}

/-- A finite open route equipped with a reachable singleton frontier at every
owned prefix. -/
structure CertifiedOpenRoute (S : System d Label) (start : S.State) (N : ℕ) where
  /-- The finite owned route and its named handoff. -/
  route : S.OpenRoute N
  /-- The reachable, exact frontier certificate for every owned prefix. -/
  stage : ∀ i : Fin (N + 1), OpenRouteStage route start i

namespace OpenRouteStage

variable {S : System d Label} {N : ℕ} {route : S.OpenRoute N}
  {start : S.State} {i : Fin (N + 1)} (stage : OpenRouteStage route start i)

/-- A certified stage classifies every possible attachment as its indexed
route placement. -/
theorem canAttach_iff (position : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    S.CanAttach stage.state position tile ↔
      position = (route.nodeAt i).position ∧ tile = (route.nodeAt i).tile := by
  simpa [Placement.move] using
    stage.frontier.canAttach_iff_of_singleton stage.singleton position tile

/-- A certified stage's support is exactly the initial support plus the
positions in its indexed chronological prefix. -/
theorem support_eq :
    stage.state.1.support = route.supportAt start i :=
  PlacementRun.support_eq S stage.run

/-- The indexed route placement is genuinely enabled at a certified stage. -/
theorem current_enabled :
    S.CanAttach stage.state (route.nodeAt i).position (route.nodeAt i).tile :=
  (stage.canAttach_iff _ _).2 ⟨rfl, rfl⟩

end OpenRouteStage

/-! ## Local rules for transporting a singleton frontier

The semantic effect of every owned transition is that advancing the carried
frontier leaves the next indexed placement as its sole move.  The raw effect is
private: callers can build a rule only from the two public local certificates
below.  In particular, a previous whole-state `CanAttach` classifier cannot be
inserted as a new route rule.
-/

/-- Static support and inventory data for one ordinary two-ended serial tile. -/
structure SerialAtSupport {S : System d Label} {N : ℕ}
    (route : S.OpenRoute N) (start : S.State) (i : Fin N) where
  /-- Direction from the current cell back to its occupied predecessor. -/
  predecessor : Geometry.Direction d
  /-- Direction from the current cell toward its vacant successor. -/
  outgoing : Geometry.Direction d
  /-- A serial cell has two distinct ends. -/
  directions_ne : predecessor ≠ outgoing
  /-- Every face other than the serial input and output is blank. -/
  other_blank : ∀ direction,
    direction ≠ predecessor → direction ≠ outgoing →
      (route.nodeAt i.castSucc).tile direction = none
  /-- The predecessor belongs to the actual-prefix support model. -/
  predecessor_mem :
    nbr (route.nodeAt i.castSucc).position predecessor ∈ route.supportAt start i.castSucc
  /-- The successor does not yet belong to the actual-prefix support model. -/
  successor_not_mem :
    nbr (route.nodeAt i.castSucc).position outgoing ∉ route.supportAt start i.castSucc
  /-- The next indexed placement occupies the serial successor cell. -/
  next_position :
    (route.nodeAt i.succ).position = nbr (route.nodeAt i.castSucc).position outgoing
  /-- Exactly the next indexed tile consumes the published output glue. -/
  unique_incoming : UniqueIncomingTile S outgoing.opposite
    ((route.nodeAt i.castSucc).tile outgoing) (route.nodeAt i.succ).tile

/-- A local finite-door audit computes only the moves newly exposed by the
current placement, uniformly over assemblies with the correct route support. -/
structure LocalNewMovesAtSupport {S : System d Label} {N : ℕ}
    (route : S.OpenRoute N) (start : S.State) (i : Fin N) where
  /-- Exact local new-move computation; existing remote moves remain the
  responsibility of the carried frontier. -/
  exact : ∀ {assembly : RawAssembly d (GluePort Label)},
    assembly.support = route.supportAt start i.castSucc →
      newMoves S assembly (route.nodeAt i.castSucc).position
          (route.nodeAt i.castSucc).tile = {(route.nodeAt i.succ).move}

/-- A local rule whose only introduction forms are the checked serial and
finite-door certificates.  Making these two physical cases the constructors
prevents an arbitrary whole-state classifier from being inserted as a route
rule, including by unfolding the public type. -/
inductive StepRuleAt {S : System d Label} {N : ℕ}
    (temperature_one : S.temperature = 1) (route : S.OpenRoute N)
    (start : S.State) (i : Fin N) : Type
  /-- An ordinary two-ended serial tile with an occupied predecessor, vacant
  successor, blank side faces, and a unique inventory consumer. -/
  | serial (certificate : SerialAtSupport route start i) :
      StepRuleAt temperature_one route start i
  /-- A finite local door computation whose exact new move is the next route
  placement. -/
  | finiteDoor (certificate : LocalNewMovesAtSupport route start i) :
      StepRuleAt temperature_one route start i

/-- Apply one of the two checked local route rules to a carried singleton
frontier. -/
theorem StepRuleAt.advance_singleton {S : System d Label} {N : ℕ}
    {temperature_one : S.temperature = 1} {route : S.OpenRoute N}
    {start : S.State} {i : Fin N}
    (rule : StepRuleAt temperature_one route start i)
    {state : S.State} (frontier : EnabledFrontier S state)
    (singleton : frontier.moves = {(route.nodeAt i.castSucc).move})
    (support_eq : state.1.support = route.supportAt start i.castSucc) :
    ∀ (enabled : S.CanAttach state (route.nodeAt i.castSucc).position
        (route.nodeAt i.castSucc).tile),
    (frontier.advance temperature_one enabled).moves =
      {(route.nodeAt i.succ).move} := by
  intro enabled
  cases rule with
  | serial certificate =>
      have occupied : ¬ Configuration.Vacant state.1
          (nbr (route.nodeAt i.castSucc).position certificate.predecessor) := by
        rw [Configuration.Vacant]
        intro vacant
        have member : nbr (route.nodeAt i.castSucc).position certificate.predecessor ∈
            state.1.support := support_eq ▸ certificate.predecessor_mem
        exact (Configuration.mem_support _ _).mp member vacant
      have vacant : Configuration.Vacant state.1
          (nbr (route.nodeAt i.castSucc).position certificate.outgoing) := by
        rw [Configuration.Vacant]
        by_contra notVacant
        have member : nbr (route.nodeAt i.castSucc).position certificate.outgoing ∈
            state.1.support := (Configuration.mem_support _ _).mpr notVacant
        exact certificate.successor_not_mem (support_eq ▸ member)
      have nextMove :
          (nbr (route.nodeAt i.castSucc).position certificate.outgoing,
              (route.nodeAt i.succ).tile) = (route.nodeAt i.succ).move := by
        simp only [Placement.move, Prod.mk.injEq]
        exact ⟨certificate.next_position.symm, trivial⟩
      rw [show (frontier.advance temperature_one enabled).moves =
          newMoves S state.1 (route.nodeAt i.castSucc).position
            (route.nodeAt i.castSucc).tile by
        exact advance_moves_eq frontier singleton]
      rw [newMoves_serial_eq_singleton certificate.directions_ne
        certificate.other_blank occupied vacant
        (incomingTiles_eq_singleton certificate.unique_incoming)]
      exact congrArg Singleton.singleton nextMove
  | finiteDoor certificate =>
      rw [show (frontier.advance temperature_one enabled).moves =
          newMoves S state.1 (route.nodeAt i.castSucc).position
            (route.nodeAt i.castSucc).tile by
        exact advance_moves_eq frontier singleton]
      exact certificate.exact support_eq

/-- Author-facing data for building a certified route from one initial exact
frontier and one sealed local rule for every owned transition. -/
structure OpenRouteRecipe (S : System d Label)
    (temperature_one : S.temperature = 1) (start : S.State) (N : ℕ) where
  /-- The finite owned route and its named handoff. -/
  route : S.OpenRoute N
  /-- The exact attachment frontier at the initial state. -/
  initial : EnabledFrontier S start
  /-- The first route placement is the initial frontier's sole move. -/
  initial_singleton : initial.moves = {(route.nodeAt 0).move}
  /-- A sealed local transport rule for every owned placement. -/
  step : ∀ i : Fin N, StepRuleAt temperature_one route start i

namespace OpenRouteRecipe

variable {S : System d Label} {start : S.State} {N : ℕ}
  (temperature_one : S.temperature = 1)
  (recipe : S.OpenRouteRecipe temperature_one start N)

/-- The route's initial state, run, and singleton frontier. -/
def zeroStage : OpenRouteStage recipe.route start 0 where
  state := start
  run := by simpa using PlacementRun.nil start
  frontier := recipe.initial
  singleton := recipe.initial_singleton

/-- Advance one certified route stage using its sealed local rule. -/
def succStage (i : Fin N)
    (stage : OpenRouteStage recipe.route start i.castSucc) :
    OpenRouteStage recipe.route start i.succ := by
  let enabled := stage.current_enabled
  let nextState := S.attachState stage.state (recipe.route.nodeAt i.castSucc).position
    (recipe.route.nodeAt i.castSucc).tile enabled
  let nextFrontier := stage.frontier.advance temperature_one enabled
  refine {
    state := nextState
    run := ?_
    frontier := nextFrontier
    singleton := ?_ }
  · have run := PlacementRun.snoc S stage.run enabled rfl
    simpa [recipe.route.prefix_succ i] using run
  · exact (recipe.step i).advance_singleton stage.frontier stage.singleton
      stage.support_eq enabled

/-- Construct the certified stage at every bounded prefix by dependent
recursion on its natural index. -/
noncomputable def buildStage (recipe : S.OpenRouteRecipe temperature_one start N)
    (i : Fin (N + 1)) : OpenRouteStage recipe.route start i :=
  match i with
  | ⟨0, _bound⟩ => recipe.zeroStage temperature_one
  | ⟨k + 1, bound⟩ =>
      let j : Fin N := ⟨k, Nat.lt_of_succ_lt_succ bound⟩
      recipe.succStage temperature_one j (buildStage recipe j.castSucc)
termination_by i.1
decreasing_by simp

/-- Execute a route recipe into a reachable singleton frontier at every owned
prefix. -/
noncomputable def build : S.CertifiedOpenRoute start N where
  route := recipe.route
  stage := buildStage temperature_one recipe

end OpenRouteRecipe

namespace CertifiedOpenRoute

variable {S : System d Label} {start : S.State} {N : ℕ}
  (certificate : S.CertifiedOpenRoute start N)

/-- The certified route satisfies the ordinary open exact-candidate equation
at every genuine syntactic prefix. -/
theorem exactOpen : S.ExactOpenCanonicalCandidates start
    certificate.route.owned certificate.route.handoff := by
  intro leading current hprefix run placement
  let i : Fin (N + 1) := ⟨leading.length, by
    apply Nat.lt_succ_of_le
    simpa [certificate.route.owned_length] using hprefix.length_le⟩
  have leading_eq : leading = certificate.route.prior i :=
    certificate.route.eq_prefix_of_isPrefix hprefix
  have state_eq : current = (certificate.stage i).state := by
    apply PlacementRun.final_unique S run
    simpa [leading_eq] using (certificate.stage i).run
  subst current
  have candidate :
      S.CanAttach (certificate.stage i).state placement.position placement.tile ↔
        placement = certificate.route.nodeAt i := by
    rw [(certificate.stage i).canAttach_iff]
    constructor
    · rintro ⟨hposition, htile⟩
      apply Placement.ext <;> assumption
    · rintro rfl
      exact ⟨rfl, rfl⟩
  rw [candidate, ← certificate.route.next_decomposition_iff i placement]
  simp [OpenRoute.full, leading_eq]

/-- The endpoint stage reached after all owned placements. -/
abbrev finishStage : OpenRouteStage certificate.route start (Fin.last N) :=
  certificate.stage (Fin.last N)

/-- A certified route packages directly as an executable open canonical
segment, with no additional reachability or classifier premise. -/
def toOpenCanonicalSegment : S.OpenCanonicalSegment start
    certificate.route.owned certificate.route.handoff where
  execution := ⟨certificate.finishStage.state, by
    simpa [certificate.route.prefix_last] using certificate.finishStage.run⟩
  exact := certificate.exactOpen

end CertifiedOpenRoute

end System
end ATAM
end Tile
