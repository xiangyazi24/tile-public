/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSingletonRouteHandoff
public import Tile.Checker.FiniteSingletonRouteTranslation
public import Tile.Checker.FiniteSingletonRouteEffect
public import Tile.ATAM.ForcedPrefixAppend

@[expose] public section


/-!
# The generic R1 pass: a driver automaton over a row of stations

Round 3 (`.tilecc/rebuild/ROUND3.md` §1.3, §10.2) makes every pass of every
stage an *R1 pass*: a row of stations at a fixed pitch, one station per input
symbol, each station a finite template selected by the state of a finite
*driver automaton* and the symbol it reads.  The identity R1 chain
(`C43R1GenerationWord.generationWord_forcedPrefix`, four templates, one
state) and the counter chain (`C43R1CounterGenerationWord`, thirty-six
templates, nine states) prove the same theorem twice, template family by
template family.  This module proves it once.

## The data

A `Driver` is the finite data of one pass: the automaton (`State`, `step`), the
station pitch (`shift`), and for every `(state, symbol)` the zero-origin
station `template`, its `first` move (the launch cell the previous station
hands to), its `exit` move (the move checked but not placed at the end of the
route: the next station's launch for a nonfinal station, the declared handoff
for the final one), and the two kinds of cells the route needs occupied:
`carried` blockers (present at the start of the pass, read guards and exit
guards) and the `parent` blockers (written by the previous station).  `live`
marks the `(state, symbol)` pairs at which a row may end.

## The obligations

`Obligations` are the finitely many checked facts a driver owes, all decided
on the zero-origin templates: the head of each template is its `first`
move; positions are distinct; the whole-inventory route check `RouteOK` of
`template ++ [exit]` with `carried ∪ parent` occupied; the nonfinal exit is
the next station's `first` one pitch down; the next station's `parent`
blockers are cells of the current template; and two separation facts (a
template shifted by `j ≥ 1` pitches misses every template and every live
handoff).  `Extent` derives the two separation facts from per-entry bounds
along one axis, so that they too are finite `List.all` checks.

## The theorem

`pass_forced`: for every input word, from a `PassCut` (the driver-independent
invariant: carried blockers of all remaining stations occupied, parent
blockers of the current station occupied, all remaining routes and the
handoff cell vacant, the current launch the unique enabled move) the system
has one `ForcedPrefix` whose placements are exactly the `passSchedule` of the
word, and whose endpoint frontier is exactly the declared handoff `finalExit`.
The proof is the word induction of the two hand-written chains with every
template-specific step replaced by an obligation.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## Placement lists of concatenated forced prefixes

The endpoint lemmas of `Tile.Checker.FiniteSingletonRouteEffect` take the
placement list of a prefix as `List.ofFn`; concatenation of prefixes
concatenates the lists.  (Mirror of `ForcedPrefix.append_placements` in
`C43R1StationChain`, restated here so that this module depends on no stock.) -/

theorem placements_append {S : System d Label} {M N : ℕ}
    (left : ForcedPrefix S M) (right : ForcedPrefix S N)
    (hjoin : left.state (Fin.last M) = right.state 0) :
    List.ofFn (fun i : Fin (M + N) =>
      ({ position := (ForcedPrefix.append left right hjoin).pos i,
         tile := (ForcedPrefix.append left right hjoin).tile i } : S.Placement)) =
      List.ofFn (fun i : Fin M =>
        ({ position := left.pos i, tile := left.tile i } : S.Placement)) ++
        List.ofFn (fun i : Fin N =>
          ({ position := right.pos i, tile := right.tile i } : S.Placement)) := by
  simp only [ForcedPrefix.append, List.ofFn_add, Fin.append_right]
  apply congrArg (fun l => l ++
    List.ofFn (fun i : Fin N =>
      ({ position := right.pos i, tile := right.tile i } : S.Placement)))
  apply congrArg List.ofFn
  funext i
  change
    ({ position := Fin.append left.pos right.pos (Fin.castAdd N i),
       tile := Fin.append left.tile right.tile (Fin.castAdd N i) } : S.Placement) = _
  simp only [Fin.append_left]

theorem translate_zero (p : Position d) : Position.translate 0 p = p := by
  funext i
  simp [Position.translate]

/-! ## The driver -/

/-- The finite data of one pass type: a driver automaton over the input
symbols and, for every automaton state and symbol, one zero-origin station
template with its launch, exit and blocker cells.  Stations are
right-anchored: the station with `k` symbols still to read after it sits at
`origin k = k • shift`, the last station at the lattice origin. -/
structure Driver (d : ℕ) (Label : Type*) where
  /-- The control states of the driver automaton. -/
  State : Type
  /-- The transition read at a station: state entered, symbol read, state left in. -/
  step : State → Bool → State
  /-- The displacement from a station to the previous station of the row
  (the one that reads the earlier symbol). -/
  shift : Position d
  /-- The zero-origin route of the station entered in a state reading a symbol. -/
  template : State → Bool → List (PhysicalMove d Label)
  /-- The first move of the template: the launch cell the previous station exposes. -/
  first : State → Bool → PhysicalMove d Label
  /-- The move checked after the route but not placed: for `final = false` the
  next station's launch, for `final = true` the declared handoff of the pass. -/
  exit : State → Bool → Bool → PhysicalMove d Label
  /-- Blockers the route reads that are present from the start of the pass
  (read guards, exit guards), by state, symbol and finality. -/
  carried : State → Bool → Bool → Finset (Position d)
  /-- Blockers the route reads that the previous station writes (or, for the
  first station, the entry supplies). -/
  parent : State → Bool → Bool → Finset (Position d)
  /-- Which `(state, symbol)` pairs may be the last station of a row: only
  these have a certified handoff exit. -/
  live : State → Bool → Bool

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

/-! ### Station coordinates -/

/-- The origin of the station with `k` symbols still to read after it. -/
def origin : ℕ → Position d
  | 0 => 0
  | k + 1 => Position.translate D.shift (origin k)

@[simp] theorem origin_zero : D.origin 0 = 0 := rfl

theorem origin_succ (k : ℕ) :
    D.origin (k + 1) = Position.translate D.shift (D.origin k) := rfl

theorem origin_one : D.origin 1 = D.shift := by
  simp [origin_succ, Position.translate]

theorem translate_origin_succ (k : ℕ) (p : Position d) :
    Position.translate (D.origin (k + 1)) p =
      Position.translate (D.origin k) (Position.translate D.shift p) := by
  funext i
  simp only [origin_succ, Position.translate_apply]
  ring

theorem translate_origin_add (i j : ℕ) (p : Position d) :
    Position.translate (D.origin (i + j)) p =
      Position.translate (D.origin i) (Position.translate (D.origin j) p) := by
  induction j generalizing p with
  | zero => simp [translate_zero]
  | succ j ih =>
      rw [← Nat.add_assoc, D.translate_origin_succ (i + j), ih, ← D.translate_origin_succ j]

/-- Along any axis the origin of station `k` is `k` times the shift. -/
theorem origin_apply (k : ℕ) (a : Fin d) : D.origin k a = (k : ℤ) * D.shift a := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [origin_succ, Position.translate_apply, ih]
      push_cast
      ring

theorem translateMove_origin_zero (m : PhysicalMove d Label) :
    translateMove (D.origin 0) m = m := by
  simp [translateMove, translate_zero]

theorem translateMove_origin_succ (k : ℕ) (m : PhysicalMove d Label) :
    translateMove (D.origin (k + 1)) m =
      translateMove (D.origin k) (translateMove D.shift m) := by
  simp [translateMove, translate_origin_succ]

/-! ### Schedules -/

/-- The template of a station placed at the origin of the station with `k`
symbols still to read. -/
def placed (s : D.State) (b : Bool) (k : ℕ) : List (PhysicalMove d Label) :=
  (D.template s b).map (translateMove (D.origin k))

/-- The placements of one station as placements of a system. -/
def stationSchedule (S : System d Label) (s : D.State) (b : Bool) (k : ℕ) :
    List S.Placement :=
  (D.placed s b k).map (Move.toPlacement S)

/-- The placements of a whole row read from state `s`: one station per
symbol, each entered in the state the previous one left. -/
def passSchedule (S : System d Label) : D.State → List Bool → List S.Placement
  | _, [] => []
  | s, b :: w => D.stationSchedule S s b w.length ++ passSchedule S (D.step s b) w

theorem passSchedule_cons (S : System d Label) (s : D.State) (b : Bool) (w : List Bool) :
    D.passSchedule S s (b :: w) =
      D.stationSchedule S s b w.length ++ D.passSchedule S (D.step s b) w := rfl

/-- The stations of a row: state entered, symbol read, remaining suffix. -/
def stations : D.State → List Bool → List (D.State × Bool × List Bool)
  | _, [] => []
  | s, b :: w => (s, b, w) :: stations (D.step s b) w

@[simp] theorem stations_nil (s : D.State) : D.stations s [] = [] := rfl

@[simp] theorem stations_cons (s : D.State) (b : Bool) (w : List Bool) :
    D.stations s (b :: w) = (s, b, w) :: D.stations (D.step s b) w := rfl

theorem stations_length_lt (s : D.State) (w : List Bool) :
    ∀ t ∈ D.stations s w, t.2.2.length < w.length := by
  induction w generalizing s with
  | nil => simp
  | cons b w ih =>
      intro t ht
      rw [stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp
      · have := ih (D.step s b) t ht
        simp only [List.length_cons]
        omega

/-- Every station of a row reads one symbol of the word at its own suffix. -/
theorem mem_stations (s : D.State) (w : List Bool) (t : D.State × Bool × List Bool)
    (ht : t ∈ D.stations s w) : ∃ pre, w = pre ++ t.2.1 :: t.2.2 := by
  induction w generalizing s with
  | nil => simp at ht
  | cons b w ih =>
      rw [stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨[], rfl⟩
      · obtain ⟨pre, hpre⟩ := ih (D.step s b) ht
        exact ⟨b :: pre, by rw [hpre]; rfl⟩

/-- The last station of a row: the state it is entered in and its symbol. -/
def lastStation : D.State → Bool → List Bool → D.State × Bool
  | s, b, [] => (s, b)
  | s, b, b' :: w => lastStation (D.step s b) b' w

@[simp] theorem lastStation_nil (s : D.State) (b : Bool) : D.lastStation s b [] = (s, b) := rfl

theorem lastStation_cons (s : D.State) (b b' : Bool) (w : List Bool) :
    D.lastStation s b (b' :: w) = D.lastStation (D.step s b) b' w := rfl

/-- The last station of a row is a station of the row, with the empty suffix. -/
theorem lastStation_mem_stations (s : D.State) (b : Bool) (w : List Bool) :
    ((D.lastStation s b w).1, (D.lastStation s b w).2, ([] : List Bool)) ∈
      D.stations s (b :: w) := by
  induction w generalizing s b with
  | nil => simp
  | cons b' w ih =>
      rw [lastStation_cons, stations_cons]
      exact List.mem_cons_of_mem _ (ih (D.step s b) b')

/-- The declared handoff of a row: the final exit of its last station, at
the lattice origin. -/
def finalExit (s : D.State) (b : Bool) (w : List Bool) : PhysicalMove d Label :=
  D.exit (D.lastStation s b w).1 (D.lastStation s b w).2 true

theorem finalExit_cons (s : D.State) (b b' : Bool) (w : List Bool) :
    D.finalExit s b (b' :: w) = D.finalExit (D.step s b) b' w := rfl

/-- Every placement of a row is a template entry of one of its stations at
that station's origin. -/
theorem mem_passSchedule (S : System d Label) (s : D.State) (w : List Bool)
    (pl : S.Placement) :
    pl ∈ D.passSchedule S s w ↔
      ∃ t ∈ D.stations s w, ∃ q ∈ D.template t.1 t.2.1,
        pl = Move.toPlacement S (translateMove (D.origin t.2.2.length) q) := by
  induction w generalizing s with
  | nil => simp [passSchedule]
  | cons b w ih =>
      rw [passSchedule_cons, List.mem_append, ih, stations_cons]
      constructor
      · rintro (h | ⟨t, ht, q, hq, rfl⟩)
        · simp only [stationSchedule, placed, List.mem_map] at h
          obtain ⟨m, ⟨q, hq, rfl⟩, rfl⟩ := h
          exact ⟨(s, b, w), List.mem_cons_self, q, hq, rfl⟩
        · exact ⟨t, List.mem_cons_of_mem _ ht, q, hq, rfl⟩
      · rintro ⟨t, ht, q, hq, rfl⟩
        rw [List.mem_cons] at ht
        rcases ht with rfl | ht
        · left
          simp only [stationSchedule, placed, List.mem_map]
          exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        · right
          exact ⟨t, ht, q, hq, rfl⟩

/-! ### The pass cut -/

/-- **The driver-independent invariant** at the entry of the station entered
in state `s` reading `b` with the suffix `w` still to read: the carried
blockers of every remaining station are occupied, the parent blockers of
this station are occupied, every remaining station route and the handoff
cell are vacant, and this station's launch is the unique enabled move. -/
structure PassCut (S : System d Label) (st : S.State)
    (s : D.State) (b : Bool) (w : List Bool) : Prop where
  carried : ∀ t ∈ D.stations s (b :: w), ∀ p ∈ D.carried t.1 t.2.1 t.2.2.isEmpty,
    ¬ Configuration.Vacant st.1 (Position.translate (D.origin t.2.2.length) p)
  parent : ∀ p ∈ D.parent s b w.isEmpty,
    ¬ Configuration.Vacant st.1 (Position.translate (D.origin w.length) p)
  vacant : ∀ t ∈ D.stations s (b :: w), ∀ m ∈ D.placed t.1 t.2.1 t.2.2.length,
    Configuration.Vacant st.1 m.1
  finalVacant : Configuration.Vacant st.1 (D.finalExit s b w).1
  frontier : ∃ F : EnabledFrontier S st,
    F.moves = {translateMove (D.origin w.length) (D.first s b)}

/-! ### The obligations -/

/-- **The finite obligations of a driver**, all on the zero-origin
templates.  `route` is the whole-inventory receiver check of
`Tile.Checker.FiniteSingletonRoute` (discharged by `fastRouteCheck_sound`
from a kernel-evaluated table check); the others are equalities and
membership facts on the finite tables.  `separated` and `exit_separated`
quantify over all pitches `j ≥ 1`; `Extent.separated` and
`Extent.exit_separated` derive them from per-entry bounds. -/
structure Obligations (S : System d Label) (index : PortIndex d Label) : Prop where
  head_first : ∀ s b, (D.template s b).head? = some (D.first s b)
  nodup : ∀ s b final, (final = true → D.live s b = true) →
    ((D.template s b ++ [D.exit s b final]).map Prod.fst).Nodup
  route : ∀ s b final, (final = true → D.live s b = true) →
    RouteOK S index (D.carried s b final ∪ D.parent s b final)
      (D.template s b ++ [D.exit s b final])
  exit_nonfinal : ∀ s b b', D.first (D.step s b) b' = translateMove D.shift (D.exit s b false)
  parent_produced : ∀ s b b' final, ∀ p ∈ D.parent (D.step s b) b' final,
    ∃ q ∈ D.template s b, p = Position.translate D.shift q.1
  separated : ∀ j, 1 ≤ j → ∀ s b s' b', ∀ q ∈ D.template s b, ∀ q' ∈ D.template s' b',
    Position.translate (D.origin j) q.1 ≠ q'.1
  exit_separated : ∀ j, 1 ≤ j → ∀ s b s' b', D.live s' b' = true →
    ∀ q ∈ D.template s b, Position.translate (D.origin j) q.1 ≠ (D.exit s' b' true).1

theorem first_mem (s : D.State) (b : Bool) (h : (D.template s b).head? = some (D.first s b)) :
    D.first s b ∈ D.template s b := by
  cases ht : D.template s b with
  | nil => simp [ht] at h
  | cons x t =>
      rw [ht] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      rw [← h]
      exact List.mem_cons_self

/-! ### One station -/

/-- **One station is forced.**  From its blockers occupied, its route and
exit vacant and its launch the unique enabled move, the station route at
origin `k` is a forced prefix whose endpoint frontier is exactly its exit. -/
theorem station_forced (S : System d Label) (index : PortIndex d Label)
    (O : D.Obligations S index)
    (hindex : index.checkB S.tileSet = true) (hτ : S.temperature = 1)
    (s : D.State) (b : Bool) (k : ℕ) (final : Bool) (st : S.State)
    (hlive : final = true → D.live s b = true)
    (hcarried : ∀ p ∈ D.carried s b final,
      ¬ Configuration.Vacant st.1 (Position.translate (D.origin k) p))
    (hparent : ∀ p ∈ D.parent s b final,
      ¬ Configuration.Vacant st.1 (Position.translate (D.origin k) p))
    (hvacant : ∀ m ∈ D.placed s b k, Configuration.Vacant st.1 m.1)
    (hexit : Configuration.Vacant st.1 (translateMove (D.origin k) (D.exit s b final)).1)
    (hfront : ∃ F : EnabledFrontier S st,
      F.moves = {translateMove (D.origin k) (D.first s b)}) :
    ∃ F : ForcedPrefix S (D.placed s b k).length,
      F.state 0 = st ∧
      List.ofFn (fun i : Fin (D.placed s b k).length =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
        D.stationSchedule S s b k ∧
      ∃ fr : EnabledFrontier S (F.state (Fin.last (D.placed s b k).length)),
        fr.moves = {translateMove (D.origin k) (D.exit s b final)} := by
  obtain ⟨initial, hsingle⟩ := hfront
  have htranslate : D.placed s b k ++ [translateMove (D.origin k) (D.exit s b final)] =
      (D.template s b ++ [D.exit s b final]).map (translateMove (D.origin k)) := by
    simp [placed]
  have hnodup : ((D.placed s b k ++ [translateMove (D.origin k) (D.exit s b final)]).map
      Prod.fst).Nodup := by
    rw [htranslate]
    have h := (O.nodup s b final hlive).map (Position.translate_injective (D.origin k))
    simpa [List.map_map, translateMove, Function.comp_def] using h
  have hroute : RouteOK S index
      ((D.carried s b final ∪ D.parent s b final).image (Position.translate (D.origin k)))
      (D.placed s b k ++ [translateMove (D.origin k) (D.exit s b final)]) := by
    rw [htranslate]
    exact RouteOK.translate _ _ (O.route s b final hlive) (D.origin k)
  have hcut : RouteCut S st
      ((D.carried s b final ∪ D.parent s b final).image (Position.translate (D.origin k)))
      (D.placed s b k ++ [translateMove (D.origin k) (D.exit s b final)]) := by
    constructor
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      rcases Finset.mem_union.mp hq with h | h
      · exact hcarried q h
      · exact hparent q h
    · intro m hm
      rcases List.mem_append.mp hm with h | h
      · exact hvacant m h
      · rw [List.mem_singleton] at h
        subst h
        exact hexit
  have hfront : ∀ first rest,
      D.placed s b k ++ [translateMove (D.origin k) (D.exit s b final)] = first :: rest →
      initial.moves = {first} := by
    intro first rest heq
    have hh := O.head_first s b
    cases ht : D.template s b with
    | nil => simp [ht] at hh
    | cons x t =>
        rw [ht] at hh
        simp only [List.head?_cons, Option.some.injEq] at hh
        simp only [placed, ht, List.map_cons, List.cons_append, List.cons.injEq] at heq
        rw [hsingle, ← heq.1, hh]
  obtain ⟨forced, hstart, hplaces, frontier, hfinish⟩ :=
    route_forcedPrefix_handoff S index hindex hτ
      (translateMove (D.origin k) (D.exit s b final)) (D.placed s b k)
      st initial _ hnodup hcut hfront hroute
  exact ⟨forced, hstart, hplaces, frontier, hfinish⟩

/-! ### The pass -/

/-- **The generic pass theorem.**  For every input word `b :: w` and driver
state `s` whose row ends at a live station, from a `PassCut` the system has
one forced prefix whose placements are exactly `passSchedule s (b :: w)` and
whose endpoint frontier is exactly the declared handoff `finalExit s b w`.
The only driver-specific inputs are the finite `Obligations`; the word is
arbitrary. -/
theorem pass_forced (S : System d Label) (index : PortIndex d Label)
    (O : D.Obligations S index)
    (hindex : index.checkB S.tileSet = true) (hτ : S.temperature = 1) :
    ∀ (w : List Bool) (s : D.State) (b : Bool) (st : S.State),
      D.live (D.lastStation s b w).1 (D.lastStation s b w).2 = true →
      D.PassCut S st s b w →
      ∃ (L : ℕ) (F : ForcedPrefix S L),
        F.state 0 = st ∧
        List.ofFn (fun i : Fin L =>
          ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
          D.passSchedule S s (b :: w) ∧
        ∃ fr : EnabledFrontier S (F.state (Fin.last L)), fr.moves = {D.finalExit s b w} := by
  intro w
  induction w with
  | nil =>
      intro s b st hlive hcut
      have hcarried := hcut.carried (s, b, []) (by simp)
      have hvacant := hcut.vacant (s, b, []) (by simp)
      obtain ⟨F, hstart, hplaces, fr, hfr⟩ :=
        D.station_forced S index O hindex hτ s b 0 true st (fun _ => hlive)
          hcarried hcut.parent hvacant
          (by rw [translateMove_origin_zero]; exact hcut.finalVacant) hcut.frontier
      refine ⟨_, F, hstart, ?_, fr, ?_⟩
      · rw [hplaces, passSchedule_cons]
        simp [passSchedule]
      · simp only [hfr, translateMove_origin_zero, finalExit, lastStation_nil]
  | cons b' w ih =>
      intro s b st hlive hcut
      have hfirst : D.first (D.step s b) b' ∈ D.template (D.step s b) b' :=
        D.first_mem _ _ (O.head_first _ _)
      have hexitEq : translateMove (D.origin (b' :: w).length) (D.exit s b false) =
          translateMove (D.origin w.length) (D.first (D.step s b) b') := by
        rw [List.length_cons, translateMove_origin_succ, O.exit_nonfinal]
      have hcarried := hcut.carried (s, b, b' :: w) (by simp)
      have hvacant := hcut.vacant (s, b, b' :: w) (by simp)
      have hexit : Configuration.Vacant st.1
          (translateMove (D.origin (b' :: w).length) (D.exit s b false)).1 := by
        rw [hexitEq]
        exact hcut.vacant (D.step s b, b', w) (by simp) _
          (List.mem_map.mpr ⟨_, hfirst, rfl⟩)
      obtain ⟨F₁, hstart, hplaces₁, fr₁, hfr₁⟩ :=
        D.station_forced S index O hindex hτ s b (b' :: w).length false st
          (fun h => absurd h Bool.false_ne_true) hcarried hcut.parent hvacant hexit
          hcut.frontier
      -- the cut of the next station at the endpoint of this one
      have hnext : D.PassCut S (F₁.state (Fin.last _)) (D.step s b) b' w := by
        constructor
        · intro t ht p hp
          apply F₁.endpoint_occupied_of_initial
          rw [hstart]
          exact hcut.carried t (List.mem_cons_of_mem _ ht) p hp
        · intro p hp
          obtain ⟨q, hq, rfl⟩ := O.parent_produced s b b' w.isEmpty p hp
          have h := F₁.endpoint_occupied_of_mem _ hplaces₁
            (Move.toPlacement S (translateMove (D.origin (b' :: w).length) q))
            (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩)
          simpa only [Move.toPlacement_position, translateMove, List.length_cons,
            translate_origin_succ] using h
        · intro t ht m hm
          apply F₁.endpoint_vacant_of_not_mem _ hplaces₁
          · rw [hstart]
            exact hcut.vacant t (List.mem_cons_of_mem _ ht) m hm
          · intro pl hpl
            simp only [stationSchedule, placed, List.mem_map] at hpl
            obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hpl
            simp only [placed, List.mem_map] at hm
            obtain ⟨q', hq', rfl⟩ := hm
            have hlt := D.stations_length_lt _ _ t ht
            obtain ⟨j, hj, hk⟩ : ∃ j, 1 ≤ j ∧ (b' :: w).length = t.2.2.length + j :=
              ⟨(b' :: w).length - t.2.2.length, by omega, by omega⟩
            simp only [Move.toPlacement_position, translateMove]
            rw [hk, translate_origin_add]
            intro heq
            exact O.separated j hj _ _ _ _ q hq q' hq'
              (Position.translate_injective _ heq).symm
        · apply F₁.endpoint_vacant_of_not_mem _ hplaces₁
          · rw [hstart]
            exact hcut.finalVacant
          · intro pl hpl
            simp only [stationSchedule, placed, List.mem_map] at hpl
            obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hpl
            simp only [Move.toPlacement_position, translateMove, finalExit]
            intro heq
            exact O.exit_separated (b' :: w).length (by simp) s b _ _ hlive q hq heq.symm
        · refine ⟨fr₁, ?_⟩
          rw [hfr₁, hexitEq]
      obtain ⟨L₂, F₂, hF₂0, hplaces₂, fr₂, hfr₂⟩ :=
        ih (D.step s b) b' (F₁.state (Fin.last _)) hlive hnext
      have hjoin : F₁.state (Fin.last _) = F₂.state 0 := hF₂0.symm
      refine ⟨_, ForcedPrefix.append F₁ F₂ hjoin, ?_, ?_, ?_⟩
      · rw [ForcedPrefix.append_state_zero]
        exact hstart
      · rw [placements_append, hplaces₁, hplaces₂]
        exact (D.passSchedule_cons S s b (b' :: w)).symm
      · rw [ForcedPrefix.append_state_last]
        exact ⟨fr₂, hfr₂⟩

/-! ### Separation from per-entry extent bounds

The two separation obligations quantify over every pitch `j ≥ 1`.  When all
templates lie in a slab `lo ≤ x ≤ hi` along one axis and the shift along
that axis is exactly `lo - hi`, a station shifted by two or more pitches is
disjoint from every station for arithmetic reasons, and a station shifted by
one pitch can meet another only where the `hi` face of the first lands on
the `lo` face of the second.  `Lo` and `Hi` are any two per-entry predicates
that separate those faces; a driver supplies them with `List.all` checks. -/

/-- Per-entry bounds along one axis from which both separation obligations
follow.  Every field is a finite check on the zero-origin tables. -/
structure Extent where
  axis : Fin d
  lo : ℤ
  hi : ℤ
  Lo : Position d → Prop
  Hi : Position d → Prop
  lo_lt_hi : lo < hi
  shift_axis : D.shift axis = lo - hi
  extent : ∀ s b, ∀ q ∈ D.template s b, lo ≤ q.1 axis ∧ q.1 axis ≤ hi
  lo_face : ∀ s b, ∀ q ∈ D.template s b, q.1 axis = lo → Lo q.1
  hi_face : ∀ s b, ∀ q ∈ D.template s b, q.1 axis = hi → Hi q.1
  faces_apart : ∀ p, Hi p → ¬ Lo (Position.translate D.shift p)
  exit_extent : ∀ s b, D.live s b = true →
    lo ≤ (D.exit s b true).1 axis ∧ (D.exit s b true).1 axis ≤ hi
  exit_lo : ∀ s b, D.live s b = true → (D.exit s b true).1 axis = lo → Lo (D.exit s b true).1

/-- A cell inside the slab is never hit by a template shifted `j ≥ 1`
pitches, unless `j = 1`, the template entry is on the `hi` face and the cell
is on the `lo` face. -/
theorem Extent.hit (E : D.Extent) (j : ℕ) (hj : 1 ≤ j) (s : D.State) (b : Bool)
    (q : PhysicalMove d Label) (hq : q ∈ D.template s b) (p : Position d)
    (hp : E.lo ≤ p E.axis ∧ p E.axis ≤ E.hi)
    (heq : Position.translate (D.origin j) q.1 = p) :
    j = 1 ∧ q.1 E.axis = E.hi ∧ p E.axis = E.lo := by
  have hax := congrFun heq E.axis
  rw [Position.translate_apply, D.origin_apply, E.shift_axis] at hax
  obtain ⟨hlo, hhi⟩ := E.extent s b q hq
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
    ∀ j, 1 ≤ j → ∀ s b s' b', ∀ q ∈ D.template s b, ∀ q' ∈ D.template s' b',
      Position.translate (D.origin j) q.1 ≠ q'.1 := by
  intro j hj s b s' b' q hq q' hq' heq
  obtain ⟨rfl, hqhi, hq'lo⟩ := Extent.hit D E j hj s b q hq q'.1 (E.extent s' b' q' hq') heq
  apply E.faces_apart _ (E.hi_face s b q hq hqhi)
  rw [← D.origin_one, heq]
  exact E.lo_face s' b' q' hq' hq'lo

theorem Extent.exit_separated (E : D.Extent) :
    ∀ j, 1 ≤ j → ∀ s b s' b', D.live s' b' = true →
      ∀ q ∈ D.template s b, Position.translate (D.origin j) q.1 ≠ (D.exit s' b' true).1 := by
  intro j hj s b s' b' hlive q hq heq
  obtain ⟨rfl, hqhi, hlo⟩ := Extent.hit D E j hj s b q hq _ (E.exit_extent s' b' hlive) heq
  apply E.faces_apart _ (E.hi_face s b q hq hqhi)
  rw [← D.origin_one, heq]
  exact E.exit_lo s' b' hlive hlo

end Driver

#print axioms Driver.pass_forced
#print axioms Driver.mem_passSchedule
#print axioms Driver.Extent.separated
#print axioms Driver.Extent.exit_separated

end Tile.Section4.Round3.PassDriver
