/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Thm_MW17_thm12
import Tile.ATAM.PointwiseInvariant
import Tile.ATAM.SingletonRoot
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Printed MW17 Theorem 1.2 is false

Checked 2026-11-11 (controller, realplane stage): 44 theorems, standard axioms. Draft Pro the source analysis; controller fixes:
explicit machine state type in `acceptedCfg`, a `default` simp lemma, a hand-written `Fintype Role`.

The printed theorem universally quantifies over every total bounded machine.
The witness below halts and accepts every input after one transition.  Its
fixed temperature-one simulator family has two tile types:

* `A` is the singleton seed tile at `(0,0)`, exposing one east glue;
* `H` exposes the matching west glue and can occur only at `(1,0)`.

Every terminal producible assembly contains `H` at `(1,0)`, and every
producible occurrence is one of these two intended occurrences.  Thus the
literal `BoundedSimulation` conditions hold for time bound one.
-/

set_option autoImplicit false

namespace Tile.MW17.ErrataProofSteps

open Geometry ATAM

/-- The prescribed running-time bound is constantly one. -/
def printedTime (_ : ℕ) : ℕ := 1

/-- The formal space measure includes the input cells already on the tape. -/
def printedSpace (n : ℕ) : ℕ := n + 1

/-- A box large enough for both the input-space bound and the two-tile TAS. -/
def printedBox (n : ℕ) : ℕ := max 2 (printedSpace n)

namespace FastAccept

open Turing
open _root_.MW17.BoundedTM

/-- Start and accepting-halt states of the one-transition machine. -/
inductive State
  | start
  | accept
  deriving DecidableEq

instance : Inhabited State := ⟨.start⟩

@[simp] theorem default_state : (default : State) = State.start := rfl

/-- On every scanned symbol, write blank, enter `accept`, then halt. -/
def transition : Turing.TM0.Machine Symbol State
  | .start, _ => some (.accept, .write .blank)
  | .accept, _ => none

/-- The finite-control machine used by the counterexample. -/
def machine : Machine State where
  transition := transition
  states := {State.start, State.accept}
  supports := by
    constructor
    · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    · intro q symbol q' statement hstep hq
      cases q' <;> simp
  accepting := {State.accept}
  accepting_subset := by
    intro q hq
    simp at hq
    simp [hq]

/-- The exact configuration reached after the single transition. -/
def acceptedCfg (x : Input) : LocatedCfg State :=
  ⟨⟨State.accept, (initial (Q := State) x).core.Tape.write Symbol.blank⟩, 0⟩

/-- The first machine transition is the advertised accepting write. -/
theorem step_initial (x : Input) :
    machine.step (initial x) = some (acceptedCfg x) := by
  simp [Machine.step, machine, transition, initial, acceptedCfg,
    Turing.TM0.init]

/-- `runFor` reaches the accepting configuration at time one. -/
theorem run_one (x : Input) : machine.runFor x 1 = acceptedCfg x := by
  simp [Machine.runFor, step_initial]

/-- The machine is halted by time one. -/
theorem halted_one (x : Input) : machine.HaltedBy x 1 := by
  unfold Machine.HaltedBy
  rw [run_one]
  simp [Machine.step, machine, transition, acceptedCfg]

/-- Every binary input is accepted. -/
theorem accepts_all (x : Input) : machine.Accepts x := by
  refine ⟨1, halted_one x, ?_⟩
  rw [run_one]
  simp [acceptedCfg, machine]

/-- During times zero and one the head remains at the origin. -/
theorem run_head (x : Input) (j : ℕ) (hj : j ≤ 1) :
    (machine.runFor x j).head = 0 := by
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · rfl
  · rw [run_one]
    rfl

/-- The interval `[0,|x|]` contains the head history and every input cell. -/
theorem uses_space (x : Input) :
    machine.UsesSpaceThrough x 1 (printedSpace x.length) := by
  refine ⟨0, (x.length : ℤ), by omega, ?_, ?_, ?_⟩
  · simp [printedSpace]
  · intro j hj
    rw [run_head x j hj]
    omega
  · intro i hi
    constructor <;> omega

/-- The one-step acceptor satisfies the formal resource premise. -/
theorem bounds :
    machine.HaltsWithinTimeSpace printedTime printedSpace := by
  intro x
  exact ⟨1, le_rfl, halted_one x, uses_space x⟩

end FastAccept

namespace TwoTile

/-- The paper’s `A` seed tile and `H` answer tile. -/
inductive Role
  | anchor
  | answer
  deriving DecidableEq

instance : Fintype Role :=
  ⟨{Role.anchor, Role.answer}, by intro r; cases r <;> simp⟩

/-- The only two permitted occurrence sites. -/
def site : Role → Position 2
  | .anchor => ![0, 0]
  | .answer => ![1, 0]

/-- `A` has one east glue and `H` the matching west glue. -/
def tile : Role → _root_.MW17.TTy Unit
  | .anchor => _root_.MW17.mkTile none (some ()) none none
  | .answer => _root_.MW17.mkTile none none none (some ())

theorem site_injective : Function.Injective site := by decide

theorem tile_injective : Function.Injective tile := by decide

/-- The fixed two-tile, temperature-one system. -/
noncomputable def system : System 2 Unit := by
  classical
  exact {
    glue := ⟨fun _ => 1⟩
    tileSet := Finset.univ.image tile
    seed := System.SingletonRoot.raw (site .anchor) (tile .anchor)
    temperature := 1
    temperature_pos := Nat.one_pos
    seed_finite := by
      rw [System.SingletonRoot.raw_support]
      exact Set.finite_singleton _
    seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
    seed_usesOnly := by
      intro p candidate hp
      by_cases hroot : p = site .anchor
      · subst p
        rw [System.SingletonRoot.raw_root] at hp
        cases hp
        exact Finset.mem_image.mpr
          ⟨Role.anchor, Finset.mem_univ _, rfl⟩
      · rw [System.SingletonRoot.raw_of_ne (tile .anchor) hroot] at hp
        cases hp
    seed_stable := stable_one_of_bindingConnected
      (System.SingletonRoot.raw_bindingConnected _
        (site .anchor) (tile .anchor)) }

/-- The system operates at temperature one. -/
theorem temperature_one : system.TemperatureOne := rfl

/-- Unfolding lemma for the singleton seed. -/
theorem system_seed :
    system.seed = System.SingletonRoot.raw (site .anchor) (tile .anchor) := rfl

/-- Every named tile belongs to the fixed inventory. -/
theorem tile_mem (role : Role) : tile role ∈ system.tileSet := by
  classical
  change tile role ∈ Finset.univ.image tile
  exact Finset.mem_image.mpr ⟨role, Finset.mem_univ _, rfl⟩

/-- Inventory membership names one of the two roles. -/
theorem mem_tileSet_iff (candidate : _root_.MW17.TTy Unit) :
    candidate ∈ system.tileSet ↔ ∃ role, candidate = tile role := by
  classical
  change candidate ∈ Finset.univ.image tile ↔ _
  constructor
  · intro h
    obtain ⟨role, -, hrole⟩ := Finset.mem_image.mp h
    exact ⟨role, hrole.symm⟩
  · rintro ⟨role, rfl⟩
    exact tile_mem role

/-- The anchor occurs in the initial state. -/
@[simp]
theorem seed_root :
    system.seedState.1 (site .anchor) = some (tile .anchor) := by
  change system.seed (site .anchor) = some (tile .anchor)
  rw [system_seed, System.SingletonRoot.raw_root]

/-- A positive inventory bond fixes the unique intended relative sites. -/
theorem bond_site :
    ∀ (child neighbour : Role) (direction : Direction 2),
      0 < bondStrength system.glue.interactionLaw
        (tile child) (tile neighbour) direction →
      Position.translate direction.step (site child) = site neighbour := by
  decide

/-- Pointwise occurrence discipline for the two-tile system. -/
def AtSite (p : Position 2) (candidate : _root_.MW17.TTy Unit) : Prop :=
  ∃ role, p = site role ∧ candidate = tile role

/-- The singleton seed satisfies the occurrence discipline. -/
theorem seed_pointwise :
    System.PointwiseHolds system AtSite system.seedState := by
  intro p candidate hp
  change system.seed p = some candidate at hp
  rw [system_seed] at hp
  by_cases hroot : p = site .anchor
  · subst p
    rw [System.SingletonRoot.raw_root] at hp
    exact ⟨Role.anchor, rfl, (Option.some.inj hp).symm⟩
  · rw [System.SingletonRoot.raw_of_ne (tile .anchor) hroot] at hp
    cases hp

/-- One legal attachment preserves the occurrence discipline. -/
theorem pointwise_step
    (before : system.State) (p : Position 2)
    (candidate : _root_.MW17.TTy Unit)
    (hbefore : System.PointwiseHolds system AtSite before)
    (hattach : system.CanAttach before p candidate) :
    AtSite p candidate := by
  obtain ⟨role, hcandidate⟩ :=
    (mem_tileSet_iff candidate).mp hattach.1
  subst candidate
  obtain ⟨direction, neighbour, hneighbour, hpositive⟩ :=
    System.exists_supporting_neighbour system hattach
  obtain ⟨other, hsite, htile⟩ := hbefore _ _ hneighbour
  subst neighbour
  have hp : p = site role :=
    Position.translate_injective direction.step
      (hsite.trans (bond_site role other direction hpositive).symm)
  exact ⟨role, hp, rfl⟩

/-- Every finite or omega producible state contains only the two intended
occurrences. -/
theorem occurrence_of_producible {a : system.State}
    (ha : system.Producible a) :
    System.PointwiseHolds system AtSite a :=
  System.pointwise_of_producible system seed_pointwise pointwise_step ha

/-- If the answer site is vacant while the anchor remains, `H` can attach. -/
theorem answer_can_attach (a : system.State)
    (hroot : a.1 (site .anchor) = some (tile .anchor))
    (hfree : a.1 (site .answer) = none) :
    system.CanAttach a (site .answer) (tile .answer) := by
  apply System.CanAttach.of_positiveRouteStep system temperature_one a
    (parent := (site .anchor, tile .anchor))
    (child := (site .answer, tile .answer))
  · exact hroot
  · exact tile_mem .answer
  · exact hfree
  · exact ⟨_root_.MW17.west, by decide, by decide⟩

/-- Every terminal producible state contains `H` at `(1,0)`. -/
theorem terminal_answer (a : system.State)
    (ha : system.Producible a) (hterminal : system.Terminal a) :
    a.1 (site .answer) = some (tile .answer) := by
  have hroot : a.1 (site .anchor) = some (tile .anchor) :=
    (System.Produces.isSubconfiguration system ha)
      (site .anchor) (tile .anchor) seed_root
  cases hanswer : a.1 (site .answer) with
  | none =>
      have hattach := answer_can_attach a hroot hanswer
      exact ((system.terminal_iff_no_canAttach a).mp hterminal
        (site .answer) (tile .answer) hattach).elim
  | some candidate =>
      obtain ⟨role, hsite, htile⟩ :=
        occurrence_of_producible ha (site .answer) candidate hanswer
      have hrole : Role.answer = role := site_injective hsite
      subst role
      simpa [htile] using hanswer

/-- In every producible state containing `H`, that occurrence is globally
rightmost. -/
theorem answer_rightmost {a : system.State}
    (ha : system.Producible a)
    (hanswer : a.1 (site .answer) = some (tile .answer)) :
    _root_.MW17.HasAnswerOnRightmostColumn a.1 (tile .answer) := by
  refine ⟨⟨site .answer, hanswer⟩, ?_⟩
  intro p hp q hq
  obtain ⟨answerRole, hpSite, hpTile⟩ :=
    occurrence_of_producible ha p (tile .answer) hp
  have hanswerRole : answerRole = Role.answer :=
    tile_injective hpTile.symm
  subst answerRole
  obtain ⟨qTile, hqTile⟩ := Option.ne_none_iff_exists'.mp hq
  obtain ⟨qRole, hqSite, -⟩ :=
    occurrence_of_producible ha q qTile hqTile
  rw [hpSite, hqSite]
  cases qRole <;> decide

/-- The selected box is at least two cells wide and high. -/
theorem two_le_box (n : ℕ) : 2 ≤ printedBox n := by
  unfold printedBox
  exact Nat.le_max_left _ _

/-- The selected box dominates the formal input-space bound. -/
theorem space_le_box (n : ℕ) : printedSpace n ≤ printedBox n := by
  unfold printedBox
  exact Nat.le_max_right _ _

/-- The singleton seed lies in the required `B×B` square. -/
theorem seed_in_rectangle (n : ℕ) :
    system.seed.support ⊆
      _root_.MW17.rectangle (printedBox n) (printedBox n) := by
  rw [system_seed, System.SingletonRoot.raw_support]
  intro p hp
  simp only [Set.mem_singleton_iff] at hp
  subst p
  have hbox : (2 : ℤ) ≤ (printedBox n : ℤ) := by
    exact_mod_cast two_le_box n
  simp only [_root_.MW17.rectangle, Set.mem_setOf_eq]
  simp [site] <;> omega

/-- Every producible support lies in the literal `tB×B` rectangle. -/
theorem support_in_rectangle {a : system.State}
    (ha : system.Producible a) (n : ℕ) :
    a.1.support ⊆
      _root_.MW17.rectangle
        (printedTime n * printedBox n) (printedBox n) := by
  intro p hp
  obtain ⟨candidate, hcandidate⟩ := Option.ne_none_iff_exists'.mp hp
  obtain ⟨role, hsite, -⟩ :=
    occurrence_of_producible ha p candidate hcandidate
  rw [hsite]
  have hbox : (2 : ℤ) ≤ (printedBox n : ℤ) := by
    exact_mod_cast two_le_box n
  simp only [_root_.MW17.rectangle, Set.mem_setOf_eq]
  cases role <;> simp [site, printedTime] <;> omega

/-- The answer tile witnesses nonemptiness of the literal final slab. -/
theorem final_window_hit {a : system.State}
    (hanswer : a.1 (site .answer) = some (tile .answer)) (n : ℕ) :
    (a.1.support ∩
      _root_.MW17.finalWindow printedTime printedBox n).Nonempty := by
  refine ⟨site .answer, ?_⟩
  constructor
  · show a.1 (site .answer) ≠ none
    rw [hanswer]
    simp
  · have hbox : (2 : ℤ) ≤ (printedBox n : ℤ) := by
      exact_mod_cast two_le_box n
    simp [_root_.MW17.finalWindow, printedTime, site] <;> omega

/-- The input-independent fixed simulator family. -/
noncomputable def family : _root_.MW17.SimulatorFamily Unit where
  glue := system.glue
  tileSet := system.tileSet
  system := fun _ => system
  same_glue := fun _ => rfl
  same_tileSet := fun _ => rfl
  temperatureOne := fun _ => temperature_one

/-- The two-tile family satisfies the exact landed `BoundedSimulation`
predicate. -/
theorem bounded_simulation :
    _root_.MW17.BoundedSimulation FastAccept.machine
      printedTime printedSpace printedBox family (tile .answer) := by
  refine ⟨space_le_box, ?_, ?_⟩
  · change tile Role.answer ∈ system.tileSet
    exact tile_mem .answer
  · intro x
    change system.seed.support ⊆
        _root_.MW17.rectangle
          (printedBox x.length) (printedBox x.length) ∧
      ∀ a : system.State,
        system.Producible a → system.Terminal a →
          a.1.support ⊆
              _root_.MW17.rectangle
                (printedTime x.length * printedBox x.length)
                (printedBox x.length) ∧
            (a.1.support ∩
              _root_.MW17.finalWindow
                printedTime printedBox x.length).Nonempty ∧
            (_root_.MW17.HasAnswerOnRightmostColumn
              a.1 (tile .answer) ↔ FastAccept.machine.Accepts x)
    refine ⟨seed_in_rectangle x.length, ?_⟩
    intro a ha hterminal
    have hanswer := terminal_answer a ha hterminal
    refine ⟨support_in_rectangle ha x.length,
      final_window_hit hanswer x.length, ?_⟩
    constructor
    · intro _
      exact FastAccept.accepts_all x
    · intro _
      exact answer_rightmost ha hanswer

end TwoTile

/-- **Literal printed Theorem 1.2 is false.**  There is a total machine with
constant prescribed time one, a valid space bound, and a fixed two-tile
temperature-one family satisfying every field of `BoundedSimulation`. -/
theorem printed_thm_1_2_false :
    ∃ (M : _root_.MW17.BoundedTM.Machine FastAccept.State)
      (t s B : ℕ → ℕ)
      (F : _root_.MW17.SimulatorFamily Unit)
      (H : _root_.MW17.TTy Unit),
      M.HaltsWithinTimeSpace t s ∧
      (∀ n, t n = 1) ∧
      (∀ x : _root_.MW17.BoundedTM.Input, M.Accepts x) ∧
      _root_.MW17.BoundedSimulation M t s B F H := by
  refine ⟨FastAccept.machine, printedTime, printedSpace, printedBox,
    TwoTile.family, TwoTile.tile TwoTile.Role.answer,
    FastAccept.bounds, ?_, FastAccept.accepts_all,
    TwoTile.bounded_simulation⟩
  intro n
  rfl

end Tile.MW17.ErrataProofSteps
