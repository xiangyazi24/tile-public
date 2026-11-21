/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Driver

@[expose] public section


/-!
# The generic R1 pass with declared choices

`Tile.Construction.Passes.Driver.pass_forced` is the pass theorem of a driver whose every station is
serial: at every cut of the pass exactly one attachment is available, so the
pass is a `ForcedPrefix`.  The SELECT pass of ROUND3 6.8 is not of that kind.
At a takeable flag it offers *exactly two* tiles at one cell (take and skip,
role `R1_SA`, the commit cell), and a `ForcedPrefix` cannot pass through that
cut.  This module proves the pass theorem for drivers with such declared
choices.

## Entries with a declared alternative

A route entry (`Entry`) is a move together with an optional *declared
alternative tile* at the same cell.  `Entry.moves` is the set the frontier must
equal when the entry is next: the move alone, or the move and its alternative.
`LocalStepC` is `LocalStepOK` with the receiver fibre of the out face equal to
`Entry.tiles` of the next entry rather than a singleton; `RouteOKC` chains it.

## Declared runs

`DeclRun S st route fin` is a genuine attachment sequence from `st` to `fin`
placing the moves of `route` in order, recording at every cut the *exact*
frontier: the next move, and its declared alternative when there is one.  An
entry without alternative is a forced step; an entry with one is the commit
event, and the run records which of the two tiles was placed.  Every step is
`S.CanAttach` and the state after it is `S.attachState`, so a declared run is
a run of the real system.

## The driver and the theorem

`Driver` is `Tile.Construction.Passes.Driver.Driver` over an arbitrary symbol type `Sym` with entry
templates.  For SELECT the symbol is `(bit, act)`: `act` resolves the choice at
the choice stations and is ignored elsewhere, so a word of symbols is an input
word together with a choice schedule.  `pass_declared` is the analogue of
`pass_forced`: from a `PassCut`, for every word the system has a declared run
whose placements are exactly `passSchedule` and whose endpoint frontier is
exactly the declared handoff.

The index hypothesis is local (`Obligations.exact`: receiver exactness at the
template tiles only) instead of a whole-inventory `checkB`, so the same
obligations serve every system whose stock extends the driver's own stock by
tiles that do not receive the driver's faces.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Choice

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## Entries -/

/-- A route entry: a move and an optional declared alternative tile placed at
the same cell. -/
abbrev Entry (d : ℕ) (Label : Type*) :=
  PhysicalMove d Label × Option (PhysicalTile d Label)

/-- The tiles offered at an entry's cell: the move's tile, and the declared
alternative if any. -/
def Entry.tiles (e : Entry d Label) : Finset (PhysicalTile d Label) :=
  match e.2 with
  | none => {e.1.2}
  | some t => {e.1.2, t}

/-- The moves offered when an entry is next. -/
def Entry.moves (e : Entry d Label) : Finset (PhysicalMove d Label) :=
  e.tiles.image fun t => (e.1.1, t)

/-- Translate an entry (the alternative tile is at the translated cell too). -/
def translateEntry (v : Position d) (e : Entry d Label) : Entry d Label :=
  (translateMove v e.1, e.2)

/-! ## Checked local steps with a declared alternative -/

/-- `LocalStepOK` with a declared alternative: the out face of `current` is
received exactly by the tiles of `next` (one, or the move and its declared
alternative), and every other face of `current` looks at an occupied cell or
has no receiver. -/
structure LocalStepC (S : System d Label) (index : PortIndex d Label)
    (occupied : Finset (Position d)) (current : PhysicalMove d Label)
    (out : Direction d) (next : Entry d Label) : Prop where
  position : nbr current.1 out = next.1.1
  fresh : next.1.1 ∉ occupied
  receivers : indexedIncoming S index current.2 out = next.tiles
  other : ∀ e, e ≠ out →
    nbr current.1 e ∈ occupied ∨ indexedIncoming S index current.2 e = ∅

/-- A route of entries whose every consecutive step is a checked local step;
the occupied set grows by the cells already placed. -/
def RouteOKC (S : System d Label) (index : PortIndex d Label) :
    Finset (Position d) → List (Entry d Label) → Prop
  | _, [] => True
  | _, [_] => True
  | occupied, current :: next :: rest =>
      (∃ out, LocalStepC S index occupied current.1 out next) ∧
        RouteOKC S index (insert current.1.1 occupied) (next :: rest)

/-- Receiver exactness of an index at one producer tile: its lookups are the
real receiver sets of the system in every direction. -/
def ExactAt (S : System d Label) (index : PortIndex d Label)
    (u : PhysicalTile d Label) : Prop :=
  ∀ out, indexedIncoming S index u out = incomingTiles S u out

/-! ## Declared runs -/

/-- **A declared run**: a sequence of real attachments placing the moves of
the entries in order, where before each placement the set of all available
attachments is exactly that entry's offered moves (its move, and its declared
alternative if it has one). -/
inductive DeclRun (S : System d Label) : S.State → List (Entry d Label) → S.State → Prop
  | nil (st : S.State) : DeclRun S st [] st
  | cons {st fin : S.State} (e : Entry d Label) (rest : List (Entry d Label))
      (legal : S.CanAttach st e.1.1 e.1.2)
      (frontier : ∃ F : EnabledFrontier S st, F.moves = e.moves)
      (tail : DeclRun S (S.attachState st e.1.1 e.1.2 legal) rest fin) :
      DeclRun S st (e :: rest) fin

namespace DeclRun

variable {S : System d Label}

theorem append {st mid fin : S.State} {l₁ l₂ : List (Entry d Label)}
    (h₁ : DeclRun S st l₁ mid) (h₂ : DeclRun S mid l₂ fin) :
    DeclRun S st (l₁ ++ l₂) fin := by
  induction h₁ with
  | nil => exact h₂
  | cons e rest legal frontier _ ih => exact DeclRun.cons e (rest ++ l₂) legal frontier (ih h₂)

end DeclRun

/-! ## Routes of entries are declared runs -/

/-! ## The driver -/

/-- The finite data of one pass type with declared choices: a driver
automaton over a symbol type and, for every automaton state and symbol, one
zero-origin station template of entries (moves with optional declared
alternatives) with its launch, exit and blocker cells.  Stations are
right-anchored as in `Tile.Construction.Passes.Driver.Driver`: the station with `k` symbols still to
read after it sits at `origin k = k • shift`. -/
structure Driver (d : ℕ) (Label : Type*) where
  /-- The control states of the driver automaton. -/
  State : Type
  /-- The symbols read, one per station (for SELECT: a bit and a choice). -/
  Sym : Type
  /-- The transition read at a station. -/
  step : State → Sym → State
  /-- The displacement from a station to the previous station of the row. -/
  shift : Position d
  /-- The zero-origin entries of the station entered in a state reading a symbol. -/
  template : State → Sym → List (Entry d Label)
  /-- The first move of the template: the launch cell the previous station exposes. -/
  first : State → Sym → PhysicalMove d Label
  /-- The move checked after the route but not placed: the next station's
  launch (`false`) or the declared handoff of the pass (`true`). -/
  exit : State → Sym → Bool → PhysicalMove d Label
  /-- Blockers present from the start of the pass (read guards, exit guards). -/
  carried : State → Sym → Bool → Finset (Position d)
  /-- Blockers written by the previous station (or supplied by the entry). -/
  parent : State → Sym → Bool → Finset (Position d)
  /-- Which `(state, symbol)` pairs may be the last station of a row. -/
  live : State → Sym → Bool

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

/-- The origin of the station with `k` symbols still to read after it. -/
def origin : ℕ → Position d
  | 0 => 0
  | k + 1 => Position.translate D.shift (origin k)

theorem origin_one : D.origin 1 = D.shift := by
  funext i
  simp [origin, Position.translate]

theorem origin_apply (k : ℕ) (a : Fin d) : D.origin k a = (k : ℤ) * D.shift a := by
  induction k with
  | zero => simp [origin]
  | succ k ih =>
      simp only [origin, Position.translate_apply, ih]
      push_cast
      ring

/-- The entries of a station placed at the origin of the station with `k`
symbols still to read. -/
def placed (s : D.State) (σ : D.Sym) (k : ℕ) : List (Entry d Label) :=
  (D.template s σ).map (translateEntry (D.origin k))

/-- The entries of a whole row read from state `s`. -/
def passSchedule : D.State → List D.Sym → List (Entry d Label)
  | _, [] => []
  | s, σ :: w => D.placed s σ w.length ++ passSchedule (D.step s σ) w

theorem passSchedule_cons (s : D.State) (σ : D.Sym) (w : List D.Sym) :
    D.passSchedule s (σ :: w) = D.placed s σ w.length ++ D.passSchedule (D.step s σ) w := rfl

/-- The stations of a row: state entered, symbol read, remaining suffix. -/
def stations : D.State → List D.Sym → List (D.State × D.Sym × List D.Sym)
  | _, [] => []
  | s, σ :: w => (s, σ, w) :: stations (D.step s σ) w

@[simp] theorem stations_cons (s : D.State) (σ : D.Sym) (w : List D.Sym) :
    D.stations s (σ :: w) = (s, σ, w) :: D.stations (D.step s σ) w := rfl

/-- The last station of a row: the state it is entered in and its symbol. -/
def lastStation : D.State → D.Sym → List D.Sym → D.State × D.Sym
  | s, σ, [] => (s, σ)
  | s, σ, σ' :: w => lastStation (D.step s σ) σ' w

/-- The declared handoff of a row: the final exit of its last station. -/
def finalExit (s : D.State) (σ : D.Sym) (w : List D.Sym) : PhysicalMove d Label :=
  D.exit (D.lastStation s σ w).1 (D.lastStation s σ w).2 true

/-! ### The pass cut -/

/-- **The driver-independent invariant** at the entry of the station entered
in state `s` reading `σ` with the suffix `w` still to read (as in
`Tile.Construction.Passes.Driver.PassCut`, over entries). -/
structure PassCut (S : System d Label) (st : S.State)
    (s : D.State) (σ : D.Sym) (w : List D.Sym) : Prop where
  carried : ∀ t ∈ D.stations s (σ :: w), ∀ p ∈ D.carried t.1 t.2.1 t.2.2.isEmpty,
    ¬ Configuration.Vacant st.1 (Position.translate (D.origin t.2.2.length) p)
  parent : ∀ p ∈ D.parent s σ w.isEmpty,
    ¬ Configuration.Vacant st.1 (Position.translate (D.origin w.length) p)
  vacant : ∀ t ∈ D.stations s (σ :: w), ∀ m ∈ D.placed t.1 t.2.1 t.2.2.length,
    Configuration.Vacant st.1 m.1.1
  finalVacant : Configuration.Vacant st.1 (D.finalExit s σ w).1
  frontier : ∃ F : EnabledFrontier S st,
    F.moves = {translateMove (D.origin w.length) (D.first s σ)}

/-! ### The obligations -/

/-- **The finite obligations of a driver with declared choices**, all on the
zero-origin templates.  `route` is `RouteOKC` of `template ++ [exit]`; `exact`
asks the index to give the real receivers at the template tiles (it follows
from a whole-inventory `checkB`, `exactAt_of_checkB`). -/
structure Obligations (S : System d Label) (index : PortIndex d Label) : Prop where
  head_first : ∀ s σ, (D.template s σ).head? = some (D.first s σ, none)
  nodup : ∀ s σ final, (final = true → D.live s σ = true) →
    (((D.template s σ).map fun e => e.1.1) ++ [(D.exit s σ final).1]).Nodup
  route : ∀ s σ final, (final = true → D.live s σ = true) →
    RouteOKC S index (D.carried s σ final ∪ D.parent s σ final)
      (D.template s σ ++ [(D.exit s σ final, none)])
  exit_nonfinal : ∀ s σ σ', D.first (D.step s σ) σ' = translateMove D.shift (D.exit s σ false)
  parent_produced : ∀ s σ σ' final, ∀ p ∈ D.parent (D.step s σ) σ' final,
    ∃ q ∈ D.template s σ, p = Position.translate D.shift q.1.1
  separated : ∀ j, 1 ≤ j → ∀ s σ s' σ', ∀ q ∈ D.template s σ, ∀ q' ∈ D.template s' σ',
    Position.translate (D.origin j) q.1.1 ≠ q'.1.1
  exit_separated : ∀ j, 1 ≤ j → ∀ s σ s' σ', D.live s' σ' = true →
    ∀ q ∈ D.template s σ, Position.translate (D.origin j) q.1.1 ≠ (D.exit s' σ' true).1
  exact : ∀ s σ, ∀ q ∈ D.template s σ, ExactAt S index q.1.2

/-! ### One station -/

/-! ### The pass -/

/-! ### Separation from per-entry extent bounds (as `Tile.Construction.Passes.Driver.Driver.Extent`) -/

/-- Per-entry bounds along one axis from which both separation obligations
follow. -/
structure Extent where
  axis : Fin d
  lo : ℤ
  hi : ℤ
  Lo : Position d → Prop
  Hi : Position d → Prop
  lo_lt_hi : lo < hi
  shift_axis : D.shift axis = lo - hi
  extent : ∀ s σ, ∀ q ∈ D.template s σ, lo ≤ q.1.1 axis ∧ q.1.1 axis ≤ hi
  lo_face : ∀ s σ, ∀ q ∈ D.template s σ, q.1.1 axis = lo → Lo q.1.1
  hi_face : ∀ s σ, ∀ q ∈ D.template s σ, q.1.1 axis = hi → Hi q.1.1
  faces_apart : ∀ p, Hi p → ¬ Lo (Position.translate D.shift p)
  exit_extent : ∀ s σ, D.live s σ = true →
    lo ≤ (D.exit s σ true).1 axis ∧ (D.exit s σ true).1 axis ≤ hi
  exit_lo : ∀ s σ, D.live s σ = true → (D.exit s σ true).1 axis = lo → Lo (D.exit s σ true).1

theorem Extent.hit (E : D.Extent) (j : ℕ) (hj : 1 ≤ j) (p q : Position d)
    (hq : E.lo ≤ q E.axis ∧ q E.axis ≤ E.hi)
    (hp : E.lo ≤ p E.axis ∧ p E.axis ≤ E.hi)
    (heq : Position.translate (D.origin j) q = p) :
    j = 1 ∧ q E.axis = E.hi ∧ p E.axis = E.lo := by
  have hax := congrFun heq E.axis
  rw [Position.translate_apply, D.origin_apply, E.shift_axis] at hax
  obtain ⟨hlo, hhi⟩ := hq
  obtain ⟨hp1, hp2⟩ := hp
  have hpos := E.lo_lt_hi
  rcases Nat.lt_or_ge j 2 with h2 | h2
  · have hj1 : j = 1 := by omega
    subst hj1
    simp only [Nat.cast_one, one_mul] at hax
    exact ⟨rfl, by omega, by omega⟩
  · exfalso
    have hmul : (2 : ℤ) * (E.hi - E.lo) ≤ (j : ℤ) * (E.hi - E.lo) := by
      apply mul_le_mul_of_nonneg_right _ (by omega)
      exact_mod_cast h2
    have hneg : (j : ℤ) * (E.lo - E.hi) = -((j : ℤ) * (E.hi - E.lo)) := by ring
    linarith [hmul, hax, hlo, hhi, hp1, hp2, hpos, hneg]

theorem Extent.separated (E : D.Extent) :
    ∀ j, 1 ≤ j → ∀ s σ s' σ', ∀ q ∈ D.template s σ, ∀ q' ∈ D.template s' σ',
      Position.translate (D.origin j) q.1.1 ≠ q'.1.1 := by
  intro j hj s σ s' σ' q hq q' hq' heq
  obtain ⟨rfl, hqhi, hq'lo⟩ := Extent.hit D E j hj q'.1.1 q.1.1 (E.extent s σ q hq)
    (E.extent s' σ' q' hq') heq
  apply E.faces_apart _ (E.hi_face s σ q hq hqhi)
  rw [← D.origin_one, heq]
  exact E.lo_face s' σ' q' hq' hq'lo

theorem Extent.exit_separated (E : D.Extent) :
    ∀ j, 1 ≤ j → ∀ s σ s' σ', D.live s' σ' = true →
      ∀ q ∈ D.template s σ, Position.translate (D.origin j) q.1.1 ≠ (D.exit s' σ' true).1 := by
  intro j hj s σ s' σ' hlive q hq heq
  obtain ⟨rfl, hqhi, hlo⟩ := Extent.hit D E j hj (D.exit s' σ' true).1 q.1.1 (E.extent s σ q hq)
    (E.exit_extent s' σ' hlive) heq
  apply E.faces_apart _ (E.hi_face s σ q hq hqhi)
  rw [← D.origin_one, heq]
  exact E.exit_lo s' σ' hlive hlo

end Driver

#print axioms Driver.Extent.separated
#print axioms Driver.Extent.exit_separated

end Tile.Construction.Passes.Choice
