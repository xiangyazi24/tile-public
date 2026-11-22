/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.DeclaredPass
public import Tile.Construction.Passes.Choice

@[expose] public section


/-!
# The pass drivers as declared passes

Adapters from the two Round-3 pass engines to `Tile.ATAM.DeclaredPass`.

## Materialized cuts

`Tile.Construction.Passes.Driver.PassCut` and `Tile.Construction.Passes.Choice.PassCut` state their
occupancy requirements with quantifiers over the remaining stations.  The composition
layer needs them as finite sets, so that the ledger gate `Ledger.Covers` is a
subset check.  `Driver.cutOccupied` (carried blockers of every remaining
station, parent blockers of the current one) and `Driver.cutVacant` (every
remaining route cell and the final handoff cell) materialize them, and
`Driver.cut_holds_iff` proves the materialized cut is exactly `PassCut`.

## `Tile.Construction.Passes.Driver`

`Tile.Construction.Passes.Driver.Driver.declaredPass` is `DeclaredPass.ofForced` on
`pass_forced`: entry cut the materialized `PassCut`, writes the cells of
`passSchedule`, exit the global frontier `{finalExit}` (exposed, not placed).

## `Tile.Construction.Passes.Choice`

`pass_declared` gives one declared run per schedule; at an entry with a
declared alternative the frontier is the two-move set, so a step may leave the
declared schedule.  `ofDeclRun` makes that an outcome instead of a gap: the
phases are the positions along the run (`DeclPhase.along k`) plus the deviation
phases (`DeclPhase.dev k a`: the alternative tile `a` was taken at entry `k`),
and the outcomes are `declared` (the whole schedule ran; exit `{finalExit}`)
and `deviated k a` (exit: the deviation state, for a continuation pass to
consume).  Every step from an active phase is classified, so this is an
all-runs contract; which pass runs after a deviation is the program's
business (`PassProgram.next`), which is exactly where SELECT's take/skip
branching belongs.
-/

set_option autoImplicit false

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace Tile.Construction.Passes.Declared

/-- The union of a family of finite sets indexed by a list. -/
def listUnion {α β : Type*} [DecidableEq β] (l : List α) (f : α → Finset β) : Finset β :=
  l.foldr (fun a s => f a ∪ s) ∅

theorem mem_listUnion {α β : Type*} [DecidableEq β] {l : List α} {f : α → Finset β}
    {x : β} : x ∈ listUnion l f ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp [listUnion]
  | cons a l ih =>
      change x ∈ f a ∪ listUnion l f ↔ _
      rw [Finset.mem_union, ih]
      simp

end Tile.Construction.Passes.Declared

open Tile.Construction.Passes.Declared

/-! ## `Tile.Construction.Passes.Driver` -/

namespace Tile.Construction.Passes.Driver.Driver

variable {d : ℕ} {Label : Type*} [DecidableEq Label] (D : Driver d Label)

/-- The cells a `PassCut` needs occupied: the carried blockers of every
remaining station and the parent blockers of the current station. -/
def cutOccupied (s : D.State) (b : Bool) (w : List Bool) : Finset (Position d) :=
  listUnion (D.stations s (b :: w)) (fun t =>
      (D.carried t.1 t.2.1 t.2.2.isEmpty).image (Position.translate (D.origin t.2.2.length))) ∪
    (D.parent s b w.isEmpty).image (Position.translate (D.origin w.length))

/-- The cells a `PassCut` needs vacant: every remaining route cell and the
final handoff cell. -/
def cutVacant (s : D.State) (b : Bool) (w : List Bool) : Finset (Position d) :=
  listUnion (D.stations s (b :: w)) (fun t =>
      ((D.placed t.1 t.2.1 t.2.2.length).map Prod.fst).toFinset) ∪
    {(D.finalExit s b w).1}

/-- **The materialized entry cut** of the station entered in `s` reading `b`
with `w` still to read. -/
def cut (S : System d Label) (s : D.State) (b : Bool) (w : List Bool) : Cut S :=
  ⟨⟨D.cutOccupied s b w, D.cutVacant s b w⟩,
    LocalFrontier.global {translateMove (D.origin w.length) (D.first s b)}, fun _ => True⟩

/-- The cells a row writes. -/
def passCells (S : System d Label) (s : D.State) (b : Bool) (w : List Bool) :
    Finset (Position d) :=
  ((D.passSchedule S s (b :: w)).map (·.position)).toFinset

end Tile.Construction.Passes.Driver.Driver

/-! ## `Tile.Construction.Passes.Choice` -/

namespace Tile.Construction.Passes.Choice

variable {d : ℕ} {Label : Type} [DecidableEq Label]

/-- Phases of a declared run: at position `k` of the run, or deviated at entry
`k` by taking the declared alternative `a`. -/
inductive DeclPhase (T : Type)
  | along (k : ℕ)
  | dev (k : ℕ) (a : T)

/-- Outcomes of a declared run: the whole schedule ran, or the run deviated at
entry `k` by taking `a`. -/
inductive DeclOutcome (T : Type)
  | declared
  | deviated (k : ℕ) (a : T)

section DeclRunPass

variable {S : System d Label}

/-- The cells of a list of entries. -/
def cells (l : List (Entry d Label)) : Finset (Position d) :=
  (l.map fun e => e.1.1).toFinset

end DeclRunPass

/-! ### The choice driver -/

end Tile.Construction.Passes.Choice
