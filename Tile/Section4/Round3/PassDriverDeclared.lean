/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.DeclaredPass
public import Tile.Section4.Round3.PassDriverChoice

@[expose] public section


/-!
# The pass drivers as declared passes

Adapters from the two Round-3 pass engines to `Tile.ATAM.DeclaredPass`.

## Materialized cuts

`PassDriver.PassCut` and `PassDriverChoice.PassCut` state their occupancy
requirements with quantifiers over the remaining stations.  The composition
layer needs them as finite sets, so that the ledger gate `Ledger.Covers` is a
subset check.  `Driver.cutOccupied` (carried blockers of every remaining
station, parent blockers of the current one) and `Driver.cutVacant` (every
remaining route cell and the final handoff cell) materialize them, and
`Driver.cut_holds_iff` proves the materialized cut is exactly `PassCut`.

## `PassDriver`

`PassDriver.Driver.declaredPass` is `DeclaredPass.ofForced` on
`pass_forced`: entry cut the materialized `PassCut`, writes the cells of
`passSchedule`, exit the global frontier `{finalExit}` (exposed, not placed).

## `PassDriverChoice`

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

namespace Tile.Section4.Round3.PassDriverDeclared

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

end Tile.Section4.Round3.PassDriverDeclared

open Tile.Section4.Round3.PassDriverDeclared

/-! ## `PassDriver` -/

namespace Tile.Section4.Round3.PassDriver.Driver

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

/-- **The declared exit**: the global frontier is exactly the handoff. -/
def exitCut (S : System d Label) (s : D.State) (b : Bool) (w : List Bool) : Cut S :=
  ⟨CutNeed.none, LocalFrontier.global {D.finalExit s b w}, fun _ => True⟩

/-- The cells a row writes. -/
def passCells (S : System d Label) (s : D.State) (b : Bool) (w : List Bool) :
    Finset (Position d) :=
  ((D.passSchedule S s (b :: w)).map (·.position)).toFinset

/-- **The materialized cut is exactly `PassCut`.** -/
theorem cut_holds_iff (S : System d Label) (s : D.State) (b : Bool) (w : List Bool)
    (st : S.State) : (D.cut S s b w).Holds st ↔ D.PassCut S st s b w := by
  constructor
  · rintro ⟨⟨hocc, hvac⟩, hfr, -⟩
    refine ⟨?_, ?_, ?_, ?_, LocalFrontier.global_holds_iff.mp hfr⟩
    · intro t ht p hp
      exact hocc _ (Finset.mem_union_left _
        (mem_listUnion.mpr ⟨t, ht, Finset.mem_image_of_mem _ hp⟩))
    · intro p hp
      exact hocc _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
    · intro t ht m hm
      exact hvac _ (Finset.mem_union_left _
        (mem_listUnion.mpr ⟨t, ht, List.mem_toFinset.mpr (List.mem_map_of_mem hm)⟩))
    · exact hvac _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  · intro h
    refine ⟨⟨fun p hp => ?_, fun p hp => ?_⟩,
      LocalFrontier.global_holds_iff.mpr h.frontier, trivial⟩
    · rcases Finset.mem_union.mp hp with hp | hp
      · obtain ⟨t, ht, hp⟩ := mem_listUnion.mp hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact h.carried t ht q hq
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact h.parent q hq
    · rcases Finset.mem_union.mp hp with hp | hp
      · obtain ⟨t, ht, hp⟩ := mem_listUnion.mp hp
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
        exact h.vacant t ht m hm
      · rw [Finset.mem_singleton.mp hp]
        exact h.finalVacant

/-- **`pass_forced` as a declared pass.**  For a row `b :: w` from state `s`
ending at a live station: entry the materialized `PassCut`, phases the forced
prefix indices, writes the schedule cells, exit the exposed handoff
`{finalExit s b w}`. -/
def declaredPass (S : System d Label) (index : PortIndex d Label)
    (O : D.Obligations S index) (hindex : index.checkB S.tileSet = true)
    (hτ : S.temperature = 1) (s : D.State) (b : Bool) (w : List Bool)
    (hlive : D.live (D.lastStation s b w).1 (D.lastStation s b w).2 = true) :
    DeclaredPass S :=
  DeclaredPass.ofForced (D.cut S s b w) (D.passSchedule S s (b :: w)).length
    (D.passCells S s b w) (D.exitCut S s b w)
    (fun st _ hcut => by
      obtain ⟨L, F, h0, hsched, fr, hfr⟩ := D.pass_forced S index O hindex hτ w s b st
        hlive ((D.cut_holds_iff S s b w st).mp hcut)
      have hL : L = (D.passSchedule S s (b :: w)).length := by
        rw [← hsched, List.length_ofFn]
      subst hL
      refine ⟨F, h0, ?_, CutNeed.none_holds _,
        LocalFrontier.global_holds_iff.mpr ⟨fr, hfr⟩, trivial⟩
      have hmap := congrArg (List.map fun pl : S.Placement => pl.position) hsched
      rw [List.map_ofFn] at hmap
      intro p
      rw [passCells, ← hmap, List.mem_toFinset, List.mem_ofFn]
      exact Iff.rfl)

/-- **The pass completes**: from a producible state meeting `PassCut`, a finite
production reaches the completed phase of `declaredPass`, where the exit cut
(the handoff frontier) holds. -/
theorem declaredPass_complete (S : System d Label) (index : PortIndex d Label)
    (O : D.Obligations S index) (hindex : index.checkB S.tileSet = true)
    (hτ : S.temperature = 1) (s : D.State) (b : Bool) (w : List Bool)
    (hlive : D.live (D.lastStation s b w).1 (D.lastStation s b w).2 = true)
    {st : S.State} (hprod : S.Producible st) (hcut : D.PassCut S st s b w) :
    ∃ st', S.FiniteProduces st st' ∧
      (D.declaredPass S index O hindex hτ s b w hlive).At
        (Fin.last (D.passSchedule S s (b :: w)).length) st' :=
  DeclaredPass.ofForced_complete hprod ((D.cut_holds_iff S s b w st).mpr hcut)

end Tile.Section4.Round3.PassDriver.Driver

/-! ## `PassDriverChoice` -/

namespace Tile.Section4.Round3.PassDriverChoice

/-- **A declared run is a placement run** of its primary moves: the frontier
certificates are forgotten, the event list is kept.  Declared runs of
successive passes can then be joined with `System.PlacementRun.append` and
replayed in a larger ambient state with `System.PlacementRun.replay`
(`Tile.ATAM.AmbientReplay`). -/
theorem DeclRun.toPlacementRun {d : ℕ} {Label : Type*} [DecidableEq Label]
    {S : System d Label} {st fin : S.State} {l : List (Entry d Label)}
    (h : DeclRun S st l fin) :
    S.PlacementRun st (l.map fun e => ({ position := e.1.1, tile := e.1.2 } : S.Placement))
      fin := by
  induction h with
  | nil st => exact System.PlacementRun.nil st
  | cons e rest legal _ _ ih =>
      exact System.PlacementRun.cons (placement := { position := e.1.1, tile := e.1.2 })
        legal ih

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

/-- At position `k` of the declared run `l` started at an entry state, with the
rest of the run and its exit still ahead. -/
def OnAt (entry : Cut S) (l : List (Entry d Label)) (exitCut : Cut S) (k : ℕ)
    (st : S.State) : Prop :=
  ∃ st₀ fin, S.Producible st₀ ∧ entry.Holds st₀ ∧ k ≤ l.length ∧
    DeclRun S st₀ (l.take k) st ∧ DeclRun S st (l.drop k) fin ∧ exitCut.Holds fin

/-- The run followed `l` for `k` entries and then placed the declared
alternative `a` at entry `k`. -/
def DeviatedAt (entry : Cut S) (l : List (Entry d Label)) (k : ℕ)
    (a : PhysicalTile d Label) (st : S.State) : Prop :=
  ∃ st₀ mid, ∃ e : Entry d Label, ∃ h : S.CanAttach mid e.1.1 a,
    S.Producible st₀ ∧ entry.Holds st₀ ∧ DeclRun S st₀ (l.take k) mid ∧
      l[k]? = some e ∧ e.2 = some a ∧ st = S.attachState mid e.1.1 a h

/-- The cells of a list of entries. -/
def cells (l : List (Entry d Label)) : Finset (Position d) :=
  (l.map fun e => e.1.1).toFinset

/-- The phase classifier of `ofDeclRun`. -/
def declAt (entry : Cut S) (l : List (Entry d Label)) (exitCut : Cut S) :
    DeclPhase (PhysicalTile d Label) → S.State → Prop
  | .along k, st => OnAt entry l exitCut k st
  | .dev k a, st => DeviatedAt entry l k a st

/-- Completion of `ofDeclRun`. -/
def declDone (l : List (Entry d Label)) :
    DeclPhase (PhysicalTile d Label) → Option (DeclOutcome (PhysicalTile d Label))
  | .along k => if k = l.length then some .declared else none
  | .dev k a => some (.deviated k a)

/-- Exits of `ofDeclRun`. -/
def declExit (entry : Cut S) (l : List (Entry d Label)) (exitCut : Cut S) :
    DeclOutcome (PhysicalTile d Label) → Cut S
  | .declared => exitCut
  | .deviated k a => ⟨CutNeed.none, LocalFrontier.silent ∅, DeviatedAt entry l k a⟩

/-- Must-residues of `ofDeclRun`. -/
def declMust (l : List (Entry d Label)) :
    DeclOutcome (PhysicalTile d Label) → Finset (Position d)
  | .declared => cells l
  | .deviated k _ => cells (l.take (k + 1))

omit [DecidableEq Label] in
theorem cells_mono {l l' : List (Entry d Label)} (h : l ⊆ l') : cells l ⊆ cells l' := by
  intro p hp
  simp only [cells, List.mem_toFinset, List.mem_map] at hp ⊢
  obtain ⟨e, he, rfl⟩ := hp
  exact ⟨e, h he, rfl⟩

/-- One step from position `k < length` of a declared run: the next declared
entry or its alternative. -/
theorem onAt_step {entry : Cut S} {l : List (Entry d Label)} {exitCut : Cut S} {k : ℕ}
    {st : S.State} (hat : OnAt entry l exitCut k st) (hk : k ≠ l.length)
    {p : Position d} {t : PhysicalTile d Label} (hatt : S.CanAttach st p t) :
    ∃ hlt : k < l.length, p = l[k].1.1 ∧
      ((∃ legal : S.CanAttach st l[k].1.1 l[k].1.2, t = l[k].1.2 ∧
          OnAt entry l exitCut (k + 1) (S.attachState st l[k].1.1 l[k].1.2 legal)) ∨
        (l[k].2 = some t ∧ t ≠ l[k].1.2)) := by
  obtain ⟨st₀, fin, hp₀, he₀, hkle, hpre, hsuf, hex⟩ := hat
  have hlt : k < l.length := lt_of_le_of_ne hkle hk
  refine ⟨hlt, ?_⟩
  rw [List.drop_eq_getElem_cons hlt] at hsuf
  cases hsuf with
  | cons _ _ legal frontier tail =>
    obtain ⟨F, hF⟩ := frontier
    have hmem : (p, t) ∈ (l[k]).moves := hF ▸ (F.exact p t).mpr hatt
    obtain ⟨hp, ht⟩ := (Entry.mem_moves _ _).mp hmem
    simp only at hp ht
    subst hp
    refine ⟨rfl, ?_⟩
    by_cases htile : t = l[k].1.2
    · subst htile
      refine Or.inl ⟨legal, rfl, st₀, fin, hp₀, he₀, by omega, ?_, tail, hex⟩
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
      exact hpre.append (DeclRun.cons _ [] legal ⟨F, hF⟩ (DeclRun.nil _))
    · right
      refine ⟨?_, htile⟩
      cases h2 : l[k].2 with
      | none =>
          simp only [Entry.tiles, h2, Finset.mem_singleton] at ht
          exact absurd ht htile
      | some a =>
          simp only [Entry.tiles, h2, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with ht | ht
          · exact absurd ht htile
          · rw [ht]

/-- **The adapter from declared runs.**  `run` is the shape of `pass_declared`:
from each producible state meeting the entry cut, a declared run of `l` to a
state meeting `exitCut`.  Every step from an active phase is classified: the
next declared entry, or, at an entry with a declared alternative, the
alternative, which completes the pass with outcome `deviated k a`. -/
def ofDeclRun (entry : Cut S) (l : List (Entry d Label)) (exitCut : Cut S)
    (run : ∀ st, S.Producible st → entry.Holds st →
      ∃ fin, DeclRun S st l fin ∧ exitCut.Holds fin) :
    DeclaredPass S where
  Phase := DeclPhase (PhysicalTile d Label)
  Outcome := DeclOutcome (PhysicalTile d Label)
  start := .along 0
  At := declAt entry l exitCut
  done := declDone l
  entry := entry
  exit := declExit entry l exitCut
  mayWrite := cells l
  mustWrite := declMust l
  must_subset o := by
    cases o with
    | declared => exact Finset.Subset.refl _
    | deviated k a => exact cells_mono (fun x hx => List.mem_of_mem_take hx)
  guard := Set.univ
  start_at st hprod hentry := by
    obtain ⟨fin, hrun, hex⟩ := run st hprod hentry
    refine ⟨st, fin, hprod, hentry, Nat.zero_le _, ?_, ?_, hex⟩
    · rw [List.take_zero]
      exact DeclRun.nil st
    · rw [List.drop_zero]
      exact hrun
  phase_of_step q st st' hdone _ hat hstep := by
    cases q with
    | dev k a => simp [declDone] at hdone
    | along k =>
      have hk : k ≠ l.length := by
        intro h
        simp [declDone, h] at hdone
      rw [S.oneStep_iff_exists_canAttach] at hstep
      obtain ⟨p, t, hatt, rfl⟩ := hstep
      obtain ⟨hlt, rfl, hcase⟩ := onAt_step hat hk hatt
      rcases hcase with ⟨legal, rfl, hnext⟩ | ⟨ha, -⟩
      · exact ⟨.along (k + 1), by rw [S.attachState_congr hatt legal]; exact hnext⟩
      · obtain ⟨st₀, fin, hp₀, he₀, -, hpre, -, -⟩ := hat
        exact ⟨.dev k t, st₀, st, l[k], hatt, hp₀, he₀, hpre,
          List.getElem?_eq_getElem hlt, ha, rfl⟩
  step_guard q st p t hdone _ hat hatt := by
    cases q with
    | dev k a => simp [declDone] at hdone
    | along k =>
      have hk : k ≠ l.length := by
        intro h
        simp [declDone, h] at hdone
      obtain ⟨hlt, rfl, -⟩ := onAt_step hat hk hatt
      left
      simp only [cells, List.mem_toFinset, List.mem_map]
      exact ⟨l[k], List.getElem_mem hlt, rfl⟩
  done_exit q st o hat hdone := by
    cases q with
    | dev k a =>
      simp only [declDone, Option.some.injEq] at hdone
      subst hdone
      exact ⟨CutNeed.none_holds _, LocalFrontier.silent_empty_holds _, hat⟩
    | along k =>
      by_cases hk : k = l.length
      · have hdone' : DeclOutcome.declared = o := by simpa [declDone, hk] using hdone
        subst hdone'
        subst hk
        obtain ⟨st₀, fin, -, -, -, -, hsuf, hex⟩ := hat
        rw [List.drop_length] at hsuf
        cases hsuf
        exact hex
      · simp [declDone, hk] at hdone
  done_must q st o hat hdone := by
    cases q with
    | dev k a =>
      simp only [declDone, Option.some.injEq] at hdone
      subst hdone
      obtain ⟨st₀, mid, e, h, -, -, hpre, hget, -, rfl⟩ := hat
      intro p hp
      have hlt : k < l.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hget
        cases hget
      have hek : l[k] = e := by
        rw [List.getElem?_eq_getElem hlt] at hget
        exact Option.some.inj hget
      simp only [declMust, cells, List.mem_toFinset, List.mem_map] at hp
      obtain ⟨e', he', rfl⟩ := hp
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
        List.mem_append, List.mem_singleton] at he'
      have hsub := (S.canAttach_oneStep mid e.1.1 a h).isSubconfiguration S
      rcases he' with he' | rfl
      · exact Ledger.not_vacant_of_sub hsub (hpre.occupied_of_mem e' he')
      · rw [hek]
        intro hvac
        unfold Configuration.Vacant at hvac
        rw [S.attachState_val, Configuration.place_same] at hvac
        cases hvac
    | along k =>
      by_cases hk : k = l.length
      · have hdone' : DeclOutcome.declared = o := by simpa [declDone, hk] using hdone
        subst hdone'
        subst hk
        obtain ⟨st₀, fin, -, -, -, hpre, -, -⟩ := hat
        rw [List.take_length] at hpre
        intro p hp
        simp only [declMust, cells, List.mem_toFinset, List.mem_map] at hp
        obtain ⟨e, he, rfl⟩ := hp
        exact hpre.occupied_of_mem e he
      · simp [declDone, hk] at hdone

end DeclRunPass

/-! ### The choice driver -/

namespace Driver

variable (D : Driver d Label)

/-- The cells a choice `PassCut` needs occupied. -/
def cutOccupied (s : D.State) (σ : D.Sym) (w : List D.Sym) : Finset (Position d) :=
  listUnion (D.stations s (σ :: w)) (fun t =>
      (D.carried t.1 t.2.1 t.2.2.isEmpty).image (Position.translate (D.origin t.2.2.length))) ∪
    (D.parent s σ w.isEmpty).image (Position.translate (D.origin w.length))

/-- The cells a choice `PassCut` needs vacant. -/
def cutVacant (s : D.State) (σ : D.Sym) (w : List D.Sym) : Finset (Position d) :=
  listUnion (D.stations s (σ :: w)) (fun t =>
      ((D.placed t.1 t.2.1 t.2.2.length).map fun m => m.1.1).toFinset) ∪
    {(D.finalExit s σ w).1}

/-- The materialized entry cut of a choice row. -/
def cut (S : System d Label) (s : D.State) (σ : D.Sym) (w : List D.Sym) : Cut S :=
  ⟨⟨D.cutOccupied s σ w, D.cutVacant s σ w⟩,
    LocalFrontier.global {translateMove (D.origin w.length) (D.first s σ)}, fun _ => True⟩

/-- The declared exit of a choice row. -/
def exitCut (S : System d Label) (s : D.State) (σ : D.Sym) (w : List D.Sym) : Cut S :=
  ⟨CutNeed.none, LocalFrontier.global {D.finalExit s σ w}, fun _ => True⟩

/-- **The materialized cut is exactly the choice `PassCut`.** -/
theorem cut_holds_iff (S : System d Label) (s : D.State) (σ : D.Sym) (w : List D.Sym)
    (st : S.State) : (D.cut S s σ w).Holds st ↔ D.PassCut S st s σ w := by
  constructor
  · rintro ⟨⟨hocc, hvac⟩, hfr, -⟩
    refine ⟨?_, ?_, ?_, ?_, LocalFrontier.global_holds_iff.mp hfr⟩
    · intro t ht p hp
      exact hocc _ (Finset.mem_union_left _
        (mem_listUnion.mpr ⟨t, ht, Finset.mem_image_of_mem _ hp⟩))
    · intro p hp
      exact hocc _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
    · intro t ht m hm
      exact hvac _ (Finset.mem_union_left _
        (mem_listUnion.mpr ⟨t, ht, List.mem_toFinset.mpr
          (List.mem_map_of_mem (f := fun m : Entry d Label => m.1.1) hm)⟩))
    · exact hvac _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  · intro h
    refine ⟨⟨fun p hp => ?_, fun p hp => ?_⟩,
      LocalFrontier.global_holds_iff.mpr h.frontier, trivial⟩
    · rcases Finset.mem_union.mp hp with hp | hp
      · obtain ⟨t, ht, hp⟩ := mem_listUnion.mp hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact h.carried t ht q hq
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact h.parent q hq
    · rcases Finset.mem_union.mp hp with hp | hp
      · obtain ⟨t, ht, hp⟩ := mem_listUnion.mp hp
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
        exact h.vacant t ht m hm
      · rw [Finset.mem_singleton.mp hp]
        exact h.finalVacant

/-- **`pass_declared` as a declared pass.**  Entry the materialized choice
`PassCut`; phases along the declared run of `passSchedule s (σ :: w)` plus
deviation phases; outcomes `declared` (exit: the handoff `{finalExit s σ w}`)
and `deviated k a`. -/
def declaredPass (S : System d Label) (index : PortIndex d Label)
    (O : D.Obligations S index) (hτ : S.temperature = 1) (s : D.State) (σ : D.Sym)
    (w : List D.Sym)
    (hlive : D.live (D.lastStation s σ w).1 (D.lastStation s σ w).2 = true) :
    DeclaredPass S :=
  ofDeclRun (D.cut S s σ w) (D.passSchedule s (σ :: w)) (D.exitCut S s σ w)
    (fun st _ hcut => by
      obtain ⟨fin, hrun, fr, hfr⟩ := D.pass_declared S index O hτ w s σ st hlive
        ((D.cut_holds_iff S s σ w st).mp hcut)
      exact ⟨fin, hrun, CutNeed.none_holds _,
        LocalFrontier.global_holds_iff.mpr ⟨fr, hfr⟩, trivial⟩)

end Driver

end Tile.Section4.Round3.PassDriverChoice

#print axioms Tile.Section4.Round3.PassDriver.Driver.cut_holds_iff
#print axioms Tile.Section4.Round3.PassDriver.Driver.declaredPass
#print axioms Tile.Section4.Round3.PassDriver.Driver.declaredPass_complete
#print axioms Tile.Section4.Round3.PassDriverChoice.DeclRun.toPlacementRun
#print axioms Tile.Section4.Round3.PassDriverChoice.onAt_step
#print axioms Tile.Section4.Round3.PassDriverChoice.ofDeclRun
#print axioms Tile.Section4.Round3.PassDriverChoice.Driver.cut_holds_iff
#print axioms Tile.Section4.Round3.PassDriverChoice.Driver.declaredPass
