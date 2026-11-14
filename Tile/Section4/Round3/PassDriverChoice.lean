/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriver

@[expose] public section


/-!
# The generic R1 pass with declared choices

`PassDriver.pass_forced` is the pass theorem of a driver whose every station is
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

`Driver` is `PassDriver.Driver` over an arbitrary symbol type `Sym` with entry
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

namespace Tile.Section4.Round3.PassDriverChoice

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

theorem Entry.mem_tiles_self (e : Entry d Label) : e.1.2 ∈ e.tiles := by
  unfold Entry.tiles
  cases e.2 <;> simp

theorem Entry.mem_moves (e : Entry d Label) (m : PhysicalMove d Label) :
    m ∈ e.moves ↔ m.1 = e.1.1 ∧ m.2 ∈ e.tiles := by
  unfold Entry.moves
  constructor
  · rintro hm
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨rfl, ht⟩
  · rintro ⟨h1, h2⟩
    exact Finset.mem_image.mpr ⟨m.2, h2, by rw [← h1]⟩

theorem Entry.self_mem_moves (e : Entry d Label) : e.1 ∈ e.moves :=
  (e.mem_moves e.1).2 ⟨rfl, e.mem_tiles_self⟩

/-- An entry without alternative offers exactly its move. -/
theorem Entry.moves_none (m : PhysicalMove d Label) :
    Entry.moves ((m, none) : Entry d Label) = {m} := by
  simp [Entry.moves, Entry.tiles]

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

/-- A whole-inventory index check gives exactness at every tile. -/
theorem exactAt_of_checkB (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true) (u : PhysicalTile d Label) :
    ExactAt S index u :=
  fun out => indexedIncoming_eq_incomingTiles S index hindex u out

theorem LocalStepC.translate {S : System d Label} {index : PortIndex d Label}
    {occupied : Finset (Position d)} {current : PhysicalMove d Label}
    {out : Direction d} {next : Entry d Label}
    (h : LocalStepC S index occupied current out next) (v : Position d) :
    LocalStepC S index (occupied.image (Position.translate v))
      (translateMove v current) out (translateEntry v next) where
  position := by
    simpa [translateMove, translateEntry, route_nbr_translate] using
      congrArg (Position.translate v) h.position
  fresh := by
    simpa [translateEntry, translateMove, Finset.mem_image,
      (Position.translate_injective v).eq_iff] using h.fresh
  receivers := by
    simpa [translateMove, translateEntry, Entry.tiles] using h.receivers
  other := by
    intro e he
    rcases h.other e he with hocc | hempty
    · left
      simpa only [translateMove, route_nbr_translate] using
        Finset.mem_image_of_mem (Position.translate v) hocc
    · exact Or.inr hempty

/-- A checked route of entries is a checked route at every translate. -/
theorem RouteOKC.translate {S : System d Label} {index : PortIndex d Label}
    (route : List (Entry d Label)) (occupied : Finset (Position d))
    (h : RouteOKC S index occupied route) (v : Position d) :
    RouteOKC S index (occupied.image (Position.translate v))
      (route.map (translateEntry v)) := by
  induction route generalizing occupied with
  | nil => trivial
  | cons current rest ih =>
      cases rest with
      | nil => trivial
      | cons next rest =>
          obtain ⟨⟨out, hlocal⟩, hrest⟩ := h
          refine ⟨⟨out, hlocal.translate v⟩, ?_⟩
          simpa [Finset.image_insert, translateEntry, translateMove] using
            ih (insert current.1.1 occupied) hrest

/-- **The new moves of a checked placement.**  With exact receivers at the
placed tile, its blockers occupied and the next cell vacant, the moves the
placement creates are exactly the next entry's offered moves. -/
theorem newMoves_eq_moves (S : System d Label) (index : PortIndex d Label)
    (A : RawAssembly d (GluePort Label)) (occupied : Finset (Position d))
    (current : PhysicalMove d Label) (out : Direction d) (next : Entry d Label)
    (hexact : ExactAt S index current.2)
    (hstep : LocalStepC S index occupied current out next)
    (hocc : ∀ p ∈ occupied, ¬ Configuration.Vacant A p)
    (hvac : Configuration.Vacant A next.1.1) :
    newMoves S A current.1 current.2 = next.moves := by
  ext ⟨p, t⟩
  rw [mem_newMoves, Entry.mem_moves]
  constructor
  · rintro ⟨htile, hvacant, hsupport⟩
    obtain ⟨e, hposition, hbond⟩ :=
      (newSupport_iff_outward S.glue.interactionLaw current.1 current.2 p t).1 hsupport
    have hin : t ∈ incomingTiles S current.2 e := (mem_incomingTiles).2 ⟨htile, hbond⟩
    by_cases he : e = out
    · subst e
      rw [← hexact out, hstep.receivers] at hin
      exact ⟨hposition.symm.trans hstep.position, hin⟩
    · rcases hstep.other e he with hoccupied | hempty
      · exact False.elim (hocc _ hoccupied (hposition ▸ hvacant))
      · rw [← hexact e, hempty] at hin
        simp at hin
  · rintro ⟨hp, ht⟩
    simp only at hp ht
    subst hp
    have hin : t ∈ incomingTiles S current.2 out := by
      rw [← hexact out, hstep.receivers]
      exact ht
    obtain ⟨htile, hbond⟩ := (mem_incomingTiles).1 hin
    refine ⟨htile, hvac, ?_⟩
    exact (newSupport_iff_outward S.glue.interactionLaw current.1 current.2 _ t).2
      ⟨out, hstep.position, hbond⟩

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

/-- Occupied cells stay occupied along a declared run. -/
theorem occupied_of_initial {st fin : S.State} {l : List (Entry d Label)}
    (h : DeclRun S st l fin) (p : Position d)
    (hp : ¬ Configuration.Vacant st.1 p) : ¬ Configuration.Vacant fin.1 p := by
  induction h with
  | nil => exact hp
  | cons e rest legal frontier _ ih =>
      apply ih
      by_cases hpe : p = e.1.1
      · subst hpe
        simp [Configuration.Vacant, S.attachState_val]
      · simpa [Configuration.Vacant, S.attachState_val,
          Configuration.place_of_ne _ _ hpe] using hp

/-- Every cell placed by a declared run is occupied at its end. -/
theorem occupied_of_mem {st fin : S.State} {l : List (Entry d Label)}
    (h : DeclRun S st l fin) (e : Entry d Label) (he : e ∈ l) :
    ¬ Configuration.Vacant fin.1 e.1.1 := by
  induction h with
  | nil => simp at he
  | cons e' rest legal frontier tail ih =>
      rcases List.mem_cons.mp he with rfl | he
      · apply tail.occupied_of_initial
        simp [Configuration.Vacant, S.attachState_val]
      · exact ih he

/-- A vacant cell missed by every placement of a declared run stays vacant. -/
theorem vacant_of_not_mem {st fin : S.State} {l : List (Entry d Label)}
    (h : DeclRun S st l fin) (p : Position d) (hv : Configuration.Vacant st.1 p)
    (hmiss : ∀ e ∈ l, p ≠ e.1.1) : Configuration.Vacant fin.1 p := by
  induction h with
  | nil => exact hv
  | cons e rest legal frontier _ ih =>
      apply ih
      · have hpe : p ≠ e.1.1 := hmiss e (by simp)
        simpa [Configuration.Vacant, S.attachState_val,
          Configuration.place_of_ne _ _ hpe] using hv
      · intro e' he'
        exact hmiss e' (List.mem_cons_of_mem _ he')

/-- A declared run whose entries carry no alternative is forced at every
step: the only available attachment is the next move. -/
theorem forced_step {st fin : S.State} {e : Entry d Label} {rest : List (Entry d Label)}
    (h : DeclRun S st (e :: rest) fin) (hnone : e.2 = none) (p : Position d)
    (t : PhysicalTile d Label) : S.CanAttach st p t ↔ (p, t) = e.1 := by
  cases h with
  | cons _ _ legal frontier tail =>
      obtain ⟨F, hF⟩ := frontier
      rw [← F.exact, hF, Entry.mem_moves]
      obtain ⟨m, a⟩ := e
      simp only at hnone
      subst hnone
      simp [Entry.tiles, Prod.ext_iff]

end DeclRun

/-! ## Routes of entries are declared runs -/

/-- **A checked route of entries is a declared run.**  From its blockers
occupied, its cells and its exit vacant, and the first entry's moves the exact
frontier, a route whose every step passes `RouteOKC` (with exact receivers at
its tiles) is a declared run ending with the exit as the unique available
move.  This is `route_forcedPrefix_handoff` with alternatives. -/
theorem route_declRun (S : System d Label) (index : PortIndex d Label)
    (hτ : S.temperature = 1) (exit : PhysicalMove d Label) :
    ∀ (route : List (Entry d Label)) (start : S.State)
      (initial : EnabledFrontier S start) (occupied : Finset (Position d)),
      ((route.map fun e => e.1.1) ++ [exit.1]).Nodup →
      (∀ p ∈ occupied, ¬ Configuration.Vacant start.1 p) →
      (∀ e ∈ route, Configuration.Vacant start.1 e.1.1) →
      Configuration.Vacant start.1 exit.1 →
      (∀ e ∈ route, ExactAt S index e.1.2) →
      (∀ first rest, route ++ [(exit, none)] = first :: rest → initial.moves = first.moves) →
      RouteOKC S index occupied (route ++ [(exit, none)]) →
      ∃ fin, DeclRun S start route fin ∧
        ∃ fr : EnabledFrontier S fin, fr.moves = {exit} := by
  intro route
  induction route with
  | nil =>
      intro start initial occupied _ _ _ _ _ hfront _
      refine ⟨start, DeclRun.nil start, initial, ?_⟩
      rw [hfront (exit, none) [] rfl, Entry.moves_none]
  | cons current rest ih =>
      intro start initial occupied hnodup hocc hvac hvexit hexact hfront hroute
      have hmoves : initial.moves = current.moves := hfront current (rest ++ [(exit, none)]) rfl
      have hlegal : S.CanAttach start current.1.1 current.1.2 := by
        rw [← initial.exact, hmoves]
        exact current.self_mem_moves
      have hn := List.nodup_cons.mp (by simpa using hnodup :
        (current.1.1 :: ((rest.map fun e => e.1.1) ++ [exit.1])).Nodup)
      obtain ⟨next, remaining, hrest⟩ : ∃ next remaining,
          rest ++ [((exit, none) : Entry d Label)] = next :: remaining := by
        cases rest with
        | nil => exact ⟨(exit, none), [], rfl⟩
        | cons next remaining => exact ⟨next, remaining ++ [(exit, none)], rfl⟩
      have hparts : (∃ out, LocalStepC S index occupied current.1 out next) ∧
          RouteOKC S index (insert current.1.1 occupied) (rest ++ [(exit, none)]) := by
        simpa only [List.cons_append, hrest, RouteOKC] using hroute
      obtain ⟨out, hstep⟩ := hparts.1
      let after := S.attachState start current.1.1 current.1.2 hlegal
      -- the next entry's cell is vacant before the placement
      have hnextVac : Configuration.Vacant start.1 next.1.1 := by
        have hmem : next ∈ rest ++ [((exit, none) : Entry d Label)] := by rw [hrest]; simp
        rcases List.mem_append.mp hmem with h | h
        · exact hvac next (List.mem_cons_of_mem _ h)
        · rw [List.mem_singleton] at h
          subst h
          exact hvexit
      have hnew := newMoves_eq_moves S index start.1 occupied current.1 out next
        (hexact current (by simp)) hstep hocc hnextVac
      let nextFrontier := initial.advance hτ hlegal
      have hnextMoves : nextFrontier.moves = next.moves := by
        show (initial.moves.filter fun m => m.1 ≠ current.1.1) ∪
          newMoves S start.1 current.1.1 current.1.2 = _
        have hfilter : initial.moves.filter (fun m => m.1 ≠ current.1.1) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro m hm
          rw [hmoves, Entry.mem_moves] at hm
          simp [hm.1]
        rw [hfilter, Finset.empty_union]
        exact hnew
      -- transport the cut
      have hocc' : ∀ p ∈ insert current.1.1 occupied, ¬ Configuration.Vacant after.1 p := by
        intro p hp
        rw [Finset.mem_insert] at hp
        by_cases hpc : p = current.1.1
        · subst hpc
          simp [after, Configuration.Vacant, S.attachState_val]
        · rcases hp with hp | hp
          · exact absurd hp hpc
          · simpa [after, Configuration.Vacant, S.attachState_val,
              Configuration.place_of_ne _ _ hpc] using hocc p hp
      have hne : ∀ q, q ∈ (rest.map fun e => e.1.1) ++ [exit.1] → q ≠ current.1.1 := by
        intro q hq heq
        exact hn.1 (heq ▸ hq)
      have hvac' : ∀ e ∈ rest, Configuration.Vacant after.1 e.1.1 := by
        intro e he
        have hq := hne e.1.1 (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))
        simpa [after, Configuration.Vacant, S.attachState_val,
          Configuration.place_of_ne _ _ hq] using hvac e (List.mem_cons_of_mem _ he)
      have hvexit' : Configuration.Vacant after.1 exit.1 := by
        have hq := hne exit.1 (by simp)
        simpa [after, Configuration.Vacant, S.attachState_val,
          Configuration.place_of_ne _ _ hq] using hvexit
      obtain ⟨fin, hrun, fr, hfr⟩ := ih after nextFrontier (insert current.1.1 occupied)
        hn.2 hocc' hvac' hvexit' (fun e he => hexact e (List.mem_cons_of_mem _ he))
        (by
          intro first suffix heq
          rw [hrest] at heq
          obtain ⟨rfl, -⟩ := List.cons.inj heq
          exact hnextMoves)
        hparts.2
      exact ⟨fin, DeclRun.cons current rest hlegal ⟨initial, hmoves⟩ hrun, fr, hfr⟩

/-! ## The driver -/

/-- The finite data of one pass type with declared choices: a driver
automaton over a symbol type and, for every automaton state and symbol, one
zero-origin station template of entries (moves with optional declared
alternatives) with its launch, exit and blocker cells.  Stations are
right-anchored as in `PassDriver.Driver`: the station with `k` symbols still to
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

theorem translate_origin_succ (k : ℕ) (p : Position d) :
    Position.translate (D.origin (k + 1)) p =
      Position.translate (D.origin k) (Position.translate D.shift p) := by
  funext i
  simp only [origin, Position.translate_apply]
  ring

theorem translate_origin_add (i j : ℕ) (p : Position d) :
    Position.translate (D.origin (i + j)) p =
      Position.translate (D.origin i) (Position.translate (D.origin j) p) := by
  induction j generalizing p with
  | zero => simp [origin, PassDriver.translate_zero]
  | succ j ih =>
      rw [← Nat.add_assoc, D.translate_origin_succ (i + j), ih, ← D.translate_origin_succ j]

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

theorem translateMove_origin_zero (m : PhysicalMove d Label) :
    translateMove (D.origin 0) m = m := by
  simp [translateMove, origin, PassDriver.translate_zero]

theorem translateMove_origin_succ (k : ℕ) (m : PhysicalMove d Label) :
    translateMove (D.origin (k + 1)) m =
      translateMove (D.origin k) (translateMove D.shift m) := by
  simp [translateMove, translate_origin_succ]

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

theorem stations_length_lt (s : D.State) (w : List D.Sym) :
    ∀ t ∈ D.stations s w, t.2.2.length < w.length := by
  induction w generalizing s with
  | nil => simp [stations]
  | cons σ w ih =>
      intro t ht
      rw [stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp
      · have := ih (D.step s σ) t ht
        simp only [List.length_cons]
        omega

/-- The last station of a row: the state it is entered in and its symbol. -/
def lastStation : D.State → D.Sym → List D.Sym → D.State × D.Sym
  | s, σ, [] => (s, σ)
  | s, σ, σ' :: w => lastStation (D.step s σ) σ' w

theorem lastStation_mem_stations (s : D.State) (σ : D.Sym) (w : List D.Sym) :
    ((D.lastStation s σ w).1, (D.lastStation s σ w).2, ([] : List D.Sym)) ∈
      D.stations s (σ :: w) := by
  induction w generalizing s σ with
  | nil => simp [lastStation, stations]
  | cons σ' w ih =>
      rw [lastStation, stations_cons]
      exact List.mem_cons_of_mem _ (ih (D.step s σ) σ')

/-- The declared handoff of a row: the final exit of its last station. -/
def finalExit (s : D.State) (σ : D.Sym) (w : List D.Sym) : PhysicalMove d Label :=
  D.exit (D.lastStation s σ w).1 (D.lastStation s σ w).2 true

/-! ### The pass cut -/

/-- **The driver-independent invariant** at the entry of the station entered
in state `s` reading `σ` with the suffix `w` still to read (as in
`PassDriver.PassCut`, over entries). -/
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

/-- **One station is a declared run.**  From its blockers occupied, its cells
and exit vacant and its launch the unique enabled move, the station at origin
`k` is a declared run whose endpoint frontier is exactly its exit. -/
theorem station_declared (S : System d Label) (index : PortIndex d Label)
    (O : D.Obligations S index) (hτ : S.temperature = 1)
    (s : D.State) (σ : D.Sym) (k : ℕ) (final : Bool) (st : S.State)
    (hlive : final = true → D.live s σ = true)
    (hcarried : ∀ p ∈ D.carried s σ final,
      ¬ Configuration.Vacant st.1 (Position.translate (D.origin k) p))
    (hparent : ∀ p ∈ D.parent s σ final,
      ¬ Configuration.Vacant st.1 (Position.translate (D.origin k) p))
    (hvacant : ∀ m ∈ D.placed s σ k, Configuration.Vacant st.1 m.1.1)
    (hexit : Configuration.Vacant st.1 (translateMove (D.origin k) (D.exit s σ final)).1)
    (hfront : ∃ F : EnabledFrontier S st,
      F.moves = {translateMove (D.origin k) (D.first s σ)}) :
    ∃ fin, DeclRun S st (D.placed s σ k) fin ∧
      ∃ fr : EnabledFrontier S fin,
        fr.moves = {translateMove (D.origin k) (D.exit s σ final)} := by
  obtain ⟨initial, hsingle⟩ := hfront
  have htranslate : D.placed s σ k ++ [(translateMove (D.origin k) (D.exit s σ final), none)] =
      (D.template s σ ++ [(D.exit s σ final, none)]).map (translateEntry (D.origin k)) := by
    simp [placed, translateEntry]
  have hnodup : (((D.placed s σ k).map fun e => e.1.1) ++
      [(translateMove (D.origin k) (D.exit s σ final)).1]).Nodup := by
    have h := (O.nodup s σ final hlive).map (Position.translate_injective (D.origin k))
    simpa [placed, List.map_map, translateEntry, translateMove, Function.comp_def] using h
  have hroute : RouteOKC S index
      ((D.carried s σ final ∪ D.parent s σ final).image (Position.translate (D.origin k)))
      (D.placed s σ k ++ [(translateMove (D.origin k) (D.exit s σ final), none)]) := by
    rw [htranslate]
    exact RouteOKC.translate _ _ (O.route s σ final hlive) (D.origin k)
  have hocc : ∀ p ∈ (D.carried s σ final ∪ D.parent s σ final).image
      (Position.translate (D.origin k)), ¬ Configuration.Vacant st.1 p := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    rcases Finset.mem_union.mp hq with h | h
    · exact hcarried q h
    · exact hparent q h
  have hexact : ∀ e ∈ D.placed s σ k, ExactAt S index e.1.2 := by
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact O.exact s σ q hq
  have hfirst : ∀ first rest,
      D.placed s σ k ++ [(translateMove (D.origin k) (D.exit s σ final), none)] =
        first :: rest → initial.moves = first.moves := by
    intro first rest heq
    have hh := O.head_first s σ
    cases ht : D.template s σ with
    | nil => simp [ht] at hh
    | cons x t =>
        rw [ht] at hh
        simp only [List.head?_cons, Option.some.injEq] at hh
        simp only [placed, ht, List.map_cons, List.cons_append, List.cons.injEq] at heq
        rw [hsingle, ← heq.1, hh]
        simp [translateEntry, Entry.moves, Entry.tiles]
  exact route_declRun S index hτ _ _ st initial _ hnodup hocc hvacant hexit hexact hfirst hroute

/-! ### The pass -/

/-- **The generic pass theorem with declared choices.**  For every word
`σ :: w` and driver state `s` whose row ends at a live station, from a
`PassCut` the system has a declared run whose entries are exactly
`passSchedule s (σ :: w)` (every step forced, except at the entries with a
declared alternative, where exactly the move and its alternative are
available) and whose endpoint frontier is exactly the declared handoff
`finalExit s σ w`. -/
theorem pass_declared (S : System d Label) (index : PortIndex d Label)
    (O : D.Obligations S index) (hτ : S.temperature = 1) :
    ∀ (w : List D.Sym) (s : D.State) (σ : D.Sym) (st : S.State),
      D.live (D.lastStation s σ w).1 (D.lastStation s σ w).2 = true →
      D.PassCut S st s σ w →
      ∃ fin, DeclRun S st (D.passSchedule s (σ :: w)) fin ∧
        ∃ fr : EnabledFrontier S fin, fr.moves = {D.finalExit s σ w} := by
  intro w
  induction w with
  | nil =>
      intro s σ st hlive hcut
      have hcarried := hcut.carried (s, σ, []) (by simp [stations])
      have hvacant := hcut.vacant (s, σ, []) (by simp [stations])
      obtain ⟨fin, hrun, fr, hfr⟩ :=
        D.station_declared S index O hτ s σ 0 true st (fun _ => hlive)
          hcarried hcut.parent hvacant
          (by rw [translateMove_origin_zero]; exact hcut.finalVacant) hcut.frontier
      refine ⟨fin, ?_, fr, ?_⟩
      · simpa [passSchedule] using hrun
      · simp only [hfr, translateMove_origin_zero, finalExit, lastStation]
  | cons σ' w ih =>
      intro s σ st hlive hcut
      have hfirst : ((D.first (D.step s σ) σ', none) : Entry d Label) ∈
          D.template (D.step s σ) σ' := by
        have hh := O.head_first (D.step s σ) σ'
        cases ht : D.template (D.step s σ) σ' with
        | nil => simp [ht] at hh
        | cons x t =>
            rw [ht] at hh
            simp only [List.head?_cons, Option.some.injEq] at hh
            simp [hh]
      have hexitEq : translateMove (D.origin (σ' :: w).length) (D.exit s σ false) =
          translateMove (D.origin w.length) (D.first (D.step s σ) σ') := by
        rw [List.length_cons, translateMove_origin_succ, O.exit_nonfinal]
      have hcarried := hcut.carried (s, σ, σ' :: w) (by simp)
      have hvacant := hcut.vacant (s, σ, σ' :: w) (by simp)
      have hexit : Configuration.Vacant st.1
          (translateMove (D.origin (σ' :: w).length) (D.exit s σ false)).1 := by
        rw [hexitEq]
        exact hcut.vacant (D.step s σ, σ', w) (by simp) _
          (List.mem_map.mpr ⟨_, hfirst, rfl⟩)
      obtain ⟨mid, hrun₁, fr₁, hfr₁⟩ :=
        D.station_declared S index O hτ s σ (σ' :: w).length false st
          (fun h => absurd h Bool.false_ne_true) hcarried hcut.parent hvacant hexit
          hcut.frontier
      have hnext : D.PassCut S mid (D.step s σ) σ' w := by
        constructor
        · intro t ht p hp
          exact hrun₁.occupied_of_initial _ (hcut.carried t (List.mem_cons_of_mem _ ht) p hp)
        · intro p hp
          obtain ⟨q, hq, rfl⟩ := O.parent_produced s σ σ' w.isEmpty p hp
          have h := hrun₁.occupied_of_mem (translateEntry (D.origin (σ' :: w).length) q)
            (List.mem_map.mpr ⟨q, hq, rfl⟩)
          simpa only [translateEntry, translateMove, List.length_cons,
            translate_origin_succ] using h
        · intro t ht m hm
          apply hrun₁.vacant_of_not_mem _ (hcut.vacant t (List.mem_cons_of_mem _ ht) m hm)
          intro e he
          simp only [placed, List.mem_map] at he hm
          obtain ⟨q, hq, rfl⟩ := he
          obtain ⟨q', hq', rfl⟩ := hm
          have hlt := D.stations_length_lt _ _ t ht
          obtain ⟨j, hj, hk⟩ : ∃ j, 1 ≤ j ∧ (σ' :: w).length = t.2.2.length + j :=
            ⟨(σ' :: w).length - t.2.2.length, by omega, by omega⟩
          simp only [translateEntry, translateMove]
          rw [hk, translate_origin_add]
          intro heq
          exact O.separated j hj _ _ _ _ q hq q' hq'
            (Position.translate_injective _ heq).symm
        · apply hrun₁.vacant_of_not_mem _ hcut.finalVacant
          intro e he
          simp only [placed, List.mem_map] at he
          obtain ⟨q, hq, rfl⟩ := he
          simp only [translateEntry, translateMove, finalExit]
          intro heq
          exact O.exit_separated (σ' :: w).length (by simp) s σ _ _ hlive q hq heq.symm
        · refine ⟨fr₁, ?_⟩
          rw [hfr₁, hexitEq]
      obtain ⟨fin, hrun₂, fr₂, hfr₂⟩ := ih (D.step s σ) σ' mid hlive hnext
      refine ⟨fin, ?_, fr₂, hfr₂⟩
      rw [passSchedule_cons]
      exact hrun₁.append hrun₂

/-! ### Separation from per-entry extent bounds (as `PassDriver.Driver.Extent`) -/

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

#print axioms route_declRun
#print axioms Driver.pass_declared
#print axioms Driver.Extent.separated
#print axioms Driver.Extent.exit_separated

end Tile.Section4.Round3.PassDriverChoice
