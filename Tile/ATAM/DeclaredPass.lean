/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.ResidueLedger
public import Tile.ATAM.RegionForcedPrefix
public import Tile.ATAM.Frontier

@[expose] public section


/-!
# Declared passes: cut, phase contract, effect and declared exit

The whole-block machine is a sequence of passes (PFX, PROBE, the centre race,
SELECT, ALIGN/PACE, ..., DROP), each already proved on its own stock by one of
three engines: `Tile.Construction.Passes.Driver.Driver.pass_forced` (a globally forced prefix),
`Tile.Construction.Passes.Choice.Driver.pass_declared` (a declared run with take/skip
alternatives) and `RegionForced` (a region-relative forced chronology that
tolerates outside activity).  `DeclaredPass` is the common wrapper the
composition layer (`Tile.ATAM.PassProgram`) consumes.  It is not a new physics
proof: every field is discharged by one of the engines.

## The contract

* `entry : Cut S` — the materialized entry requirement (`CutNeed`), a local
  frontier claim (`LocalFrontier`: inside `scope` the attachable moves are
  exactly `moves`) and any semantic extra;
* `At : Phase → S.State → Prop` — the regional phase classifier;
  `phase_of_step` says every legal step from an *active* phase (`done = none`)
  lands in some phase, and `step_guard` says where such a step can land
  (inside `mayWrite`, or outside the pass's `guard`);
* `done : Phase → Option Outcome` — completed phases carry a semantic outcome
  (a race winner, a SELECT result, or `()`), and `exit o` holds there
  (`done_exit`) together with the must-residue (`done_must`).

## The seam rule

An exit is **not** a tile the old pass places.  In `pass_forced` and
`pass_declared` the declared exit is the move exposed by the endpoint frontier;
the endpoint state of pass A is literally the entry state of pass B, and B owns
the handoff placement.  Accordingly no adapter below puts the exit cell in
`mayWrite`, and `handoffStub` is the one-placement pass that owns such a
handoff.

## Adapters in this file

* `ofForced` — from a family of `ForcedPrefix`es, one per legal entry state
  (the shape `pass_forced` and every `*_forced` headline returns); the
  `Tile.Construction.Passes.Driver` instantiation is in `Tile.Construction.Passes.Declared`.
* `handoffStub` — the pass that places the declared handoff move.
* `ofRegionForced` — from a `RegionForced` contract, with the guard obligation
  surfaced as an explicit hypothesis.

The `pass_declared` adapter needs `DeclRun` and lives in
`Tile.Construction.Passes.Declared`.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM

open Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## Local frontier claims and cuts -/

/-- **A local frontier claim**: inside `scope`, the attachable moves are exactly
`moves`.  A global `EnabledFrontier` is the case `scope = univ`
(`LocalFrontier.global_holds_iff`); a regional claim stays true while unrelated
jobs grow elsewhere. -/
structure LocalFrontier (S : System d Label) where
  /-- The cells the claim speaks about. -/
  scope : Set (Position d)
  /-- The attachable moves inside the scope. -/
  moves : Finset (Position d × TileType d (GluePort Label))

namespace LocalFrontier

variable {S : System d Label}

/-- The claim holds at a state. -/
def Holds (F : LocalFrontier S) (st : S.State) : Prop :=
  ∀ p ∈ F.scope, ∀ t, S.CanAttach st p t ↔ (p, t) ∈ F.moves

/-- The global claim: the whole frontier is `moves`. -/
def global (moves : Finset (Position d × TileType d (GluePort Label))) :
    LocalFrontier S :=
  ⟨Set.univ, moves⟩

/-- The empty claim over `scope`: nothing attaches there. -/
def silent (scope : Set (Position d)) : LocalFrontier S := ⟨scope, ∅⟩

/-- A global claim is exactly an `EnabledFrontier` with those moves. -/
theorem global_holds_iff {m : Finset (Position d × TileType d (GluePort Label))}
    {st : S.State} :
    (global (S := S) m).Holds st ↔ ∃ F : EnabledFrontier S st, F.moves = m := by
  constructor
  · intro h
    exact ⟨⟨m, fun p t => (h p (Set.mem_univ _) t).symm⟩, rfl⟩
  · rintro ⟨F, rfl⟩ p _ t
    exact (F.exact p t).symm

theorem silent_empty_holds (st : S.State) : (silent (S := S) ∅).Holds st := by
  intro p hp
  exact absurd hp (Set.notMem_empty p)

end LocalFrontier

/-- **A cut**: a materialized positional requirement, a local frontier claim,
and a semantic extra (decoder facts, a regional rim invariant, ...). -/
structure Cut (S : System d Label) where
  /-- Cells required occupied / vacant. -/
  need : CutNeed d
  /-- The frontier claim. -/
  frontier : LocalFrontier S
  /-- Anything else the next consumer needs. -/
  extra : S.State → Prop

/-- A cut holds at a state. -/
def Cut.Holds {S : System d Label} (C : Cut S) (st : S.State) : Prop :=
  C.need.Holds st.1 ∧ C.frontier.Holds st ∧ C.extra st

/-! ## The pass contract -/

/-- **A pass with a declared exit.**  `Phase` is the pass's own control state,
`Outcome` its semantic result.  Only active phases (`done q = none`) owe a
step classification; at a completed phase the next legal step belongs to the
next pass, which the composition layer starts with zero physical steps. -/
structure DeclaredPass (S : System d Label) where
  /-- Local control phases. -/
  Phase : Type
  /-- Semantic outcomes of a completed pass. -/
  Outcome : Type
  /-- The phase at the entry cut. -/
  start : Phase
  /-- The regional phase classifier. -/
  At : Phase → S.State → Prop
  /-- Completed phases and their outcomes. -/
  done : Phase → Option Outcome
  /-- The entry cut. -/
  entry : Cut S
  /-- The declared exit, per outcome. -/
  exit : Outcome → Cut S
  /-- Every cell the pass can fill. -/
  mayWrite : Finset (Position d)
  /-- The cells guaranteed filled, per outcome. -/
  mustWrite : Outcome → Finset (Position d)
  /-- Guaranteed cells are possible cells. -/
  must_subset : ∀ o, mustWrite o ⊆ mayWrite
  /-- Cells outside `mayWrite` that no step can fill while the pass is active. -/
  guard : Set (Position d)
  /-- The entry cut puts the pass at its start phase. -/
  start_at : ∀ st, S.Producible st → entry.Holds st → At start st
  /-- **The admitted source states** of the two step laws.  By default every
  producible state (a *universal* pass).  A pass whose step laws hold only where
  no foreign writer is enabled on its rim (a window pass) admits fewer states;
  the composition layer then supplies admission of each source state as
  external evidence (the realized world), never a target admission. -/
  Admitted : S.State → Prop := S.Producible
  /-- Admitted states are producible. -/
  admitted_producible : ∀ st, Admitted st → S.Producible st := by
    intro st h; exact h
  /-- Every legal step from an active phase at an admitted state lands in some phase. -/
  phase_of_step : ∀ q st st', done q = none → Admitted st → At q st →
    S.OneStep st st' → ∃ q', At q' st'
  /-- Where a step from an active phase at an admitted state can land. -/
  step_guard : ∀ q st p t, done q = none → Admitted st → At q st →
    S.CanAttach st p t → p ∈ mayWrite ∨ p ∉ guard
  /-- The declared exit holds at a completed phase. -/
  done_exit : ∀ q st o, At q st → done q = some o → (exit o).Holds st
  /-- The must-residue is present at a completed phase. -/
  done_must : ∀ q st o, At q st → done q = some o →
    ∀ p ∈ mustWrite o, ¬ Configuration.Vacant st.1 p

namespace DeclaredPass

variable {S : System d Label}

/-- The positional effect of a completed pass with outcome `o`. -/
def effect (A : DeclaredPass S) (o : A.Outcome) : Effect d :=
  ⟨A.mayWrite, A.mustWrite o, A.must_subset o⟩

/-- **A universal pass**: every producible state is admitted (the default). -/
def Universal (A : DeclaredPass S) : Prop := ∀ st, S.Producible st → A.Admitted st

/-- **The ledger frame survives a step of an active pass**, provided every
known-vacant cell outside the pass's writes is guarded.  Known-occupied cells
stay occupied by monotonicity; a known-vacant guarded cell cannot be the
placed cell by `step_guard`. -/
theorem frame_step (A : DeclaredPass S) {L : Ledger d} {q : A.Phase}
    {st st' : S.State} (hdone : A.done q = none) (hprod : A.Admitted st)
    (hat : A.At q st) (hguard : ∀ p ∈ L.vacant, p ∉ A.mayWrite → p ∈ A.guard)
    (hF : L.Frame A.mayWrite st.1) (hstep : S.OneStep st st') :
    L.Frame A.mayWrite st'.1 := by
  have hsub := hstep.isSubconfiguration S
  rw [S.oneStep_iff_exists_canAttach] at hstep
  obtain ⟨p, t, hatt, rfl⟩ := hstep
  refine ⟨fun v hv => Ledger.not_vacant_of_sub hsub (hF.1 v hv), fun v hv hvW => ?_⟩
  have hne : v ≠ p := by
    intro hvp
    rcases A.step_guard q st p t hdone hprod hat hatt with h | h
    · exact hvW (hvp ▸ h)
    · exact h (hvp ▸ hguard v hv hvW)
  unfold Configuration.Vacant
  rw [S.attachState_val, Configuration.place_of_ne st.1 t hne]
  exact hF.2 v hv hvW

end DeclaredPass

/-! ## Helpers on `Fin (N + 1)` phases -/

/-- Completion at the last index of a `Fin (N + 1)` chronology. -/
def lastDone (N : ℕ) (i : Fin (N + 1)) : Option Unit :=
  if i = Fin.last N then some () else none

theorem lastDone_eq_some {N : ℕ} {i : Fin (N + 1)} {o : Unit}
    (h : lastDone N i = some o) : i = Fin.last N := by
  by_contra hi
  simp [lastDone, hi] at h

theorem lastDone_last (N : ℕ) : lastDone N (Fin.last N) = some () := by
  simp [lastDone]

theorem exists_castSucc_of_lastDone_none {N : ℕ} {i : Fin (N + 1)}
    (h : lastDone N i = none) : ∃ j : Fin N, i = j.castSucc := by
  have hi : i ≠ Fin.last N := by
    intro hi
    simp [lastDone, hi] at h
  have hlt : i.val < N := by
    have := i.isLt
    have hne : i.val ≠ N := fun e => hi (Fin.ext (by simpa using e))
    omega
  exact ⟨⟨i.val, hlt⟩, Fin.ext rfl⟩

/-! ## Forced prefixes -/

namespace ForcedPrefix

variable {S : System d Label} {N : ℕ}

/-- The placement cells of a forced prefix are exactly `W`. -/
def Writes (F : ForcedPrefix S N) (W : Finset (Position d)) : Prop :=
  ∀ p, p ∈ W ↔ ∃ i, F.pos i = p

/-- A forced prefix is a finite production from its first state to each of its
states. -/
theorem finiteProduces_state (F : ForcedPrefix S N) (i : Fin (N + 1)) :
    S.FiniteProduces (F.state 0) (F.state i) := by
  induction i using Fin.induction with
  | zero => exact Relation.ReflTransGen.refl
  | succ j ih =>
      change Relation.ReflTransGen S.OneStep _ _ at ih ⊢
      exact ih.tail (F.state_oneStep j)

/-- Every placement of a forced prefix is present at its last state. -/
theorem occupied_last (F : ForcedPrefix S N) (j : Fin N) :
    ¬ Configuration.Vacant (F.state (Fin.last N)).1 (F.pos j) := by
  have h := F.state_apply_eq_tile_of_hit j (Fin.last N) (by simp)
    (fun k hjk _ hpos => Nat.ne_of_lt hjk (congrArg Fin.val (F.pos_injective hpos)))
  intro hvac
  unfold Configuration.Vacant at hvac
  rw [hvac] at h
  cases h

end ForcedPrefix

namespace DeclaredPass

variable {S : System d Label}

/-- **The adapter from forced prefixes.**  `run` is the shape of every
`*_forced` headline: from each producible state meeting the entry cut there is
a forced prefix of the fixed length `N` starting there, whose placement cells
are exactly `W` and whose last state meets `exitCut`.  Phases are the prefix
indices; the pass is done at the last one.  Steps are globally forced, so the
guard is the whole lattice. -/
def ofForced (entry : Cut S) (N : ℕ) (W : Finset (Position d)) (exitCut : Cut S)
    (run : ∀ st, S.Producible st → entry.Holds st →
      ∃ F : ForcedPrefix S N, F.state 0 = st ∧ F.Writes W ∧
        exitCut.Holds (F.state (Fin.last N))) :
    DeclaredPass S where
  Phase := Fin (N + 1)
  Outcome := Unit
  start := 0
  At i st := ∃ F : ForcedPrefix S N, S.Producible (F.state 0) ∧ entry.Holds (F.state 0) ∧
    F.Writes W ∧ exitCut.Holds (F.state (Fin.last N)) ∧ st = F.state i
  done := lastDone N
  entry := entry
  exit _ := exitCut
  mayWrite := W
  mustWrite _ := W
  must_subset _ := Finset.Subset.refl W
  guard := Set.univ
  start_at st hprod hentry := by
    obtain ⟨F, h0, hW, hexit⟩ := run st hprod hentry
    exact ⟨F, h0 ▸ hprod, h0 ▸ hentry, hW, hexit, h0.symm⟩
  phase_of_step q st st' hdone _ hat hstep := by
    obtain ⟨F, hp, he, hW, hx, rfl⟩ := hat
    obtain ⟨j, rfl⟩ := exists_castSucc_of_lastDone_none hdone
    exact ⟨j.succ, F, hp, he, hW, hx, F.step_castSucc j hstep⟩
  step_guard q st p t hdone _ hat hatt := by
    obtain ⟨F, -, -, hW, -, rfl⟩ := hat
    obtain ⟨j, rfl⟩ := exists_castSucc_of_lastDone_none hdone
    obtain ⟨rfl, -⟩ := (F.unique j p t).mp hatt
    exact Or.inl ((hW _).mpr ⟨j, rfl⟩)
  done_exit q st o hat hdone := by
    obtain ⟨F, -, -, -, hx, rfl⟩ := hat
    rw [lastDone_eq_some hdone]
    exact hx
  done_must q st o hat hdone := by
    obtain ⟨F, -, -, hW, -, rfl⟩ := hat
    rw [lastDone_eq_some hdone]
    intro p hp
    obtain ⟨j, rfl⟩ := (hW p).mp hp
    exact F.occupied_last j

/-- **Completion of a forced pass**: from a producible state meeting the entry
cut, the pass reaches its completed phase by a finite production. -/
theorem ofForced_complete {entry : Cut S} {N : ℕ} {W : Finset (Position d)}
    {exitCut : Cut S}
    {run : ∀ st, S.Producible st → entry.Holds st →
      ∃ F : ForcedPrefix S N, F.state 0 = st ∧ F.Writes W ∧
        exitCut.Holds (F.state (Fin.last N))}
    {st : S.State} (hprod : S.Producible st) (hentry : entry.Holds st) :
    ∃ st', S.FiniteProduces st st' ∧
      (ofForced entry N W exitCut run).At (Fin.last N) st' := by
  obtain ⟨F, h0, hW, hexit⟩ := run st hprod hentry
  refine ⟨F.state (Fin.last N), h0 ▸ F.finiteProduces_state _, F, h0 ▸ hprod,
    h0 ▸ hentry, hW, hexit, rfl⟩

/-- The one-placement prefix at a state whose whole frontier is `{m}`. -/
def singlePrefix (st : S.State) (m : Position d × TileType d (GluePort Label))
    (h : S.CanAttach st m.1 m.2)
    (hunique : ∀ p t, S.CanAttach st p t ↔ (p = m.1 ∧ t = m.2)) : ForcedPrefix S 1 :=
  ForcedPrefix.prepend (ForcedPrefix.nil (S.attachState st m.1 m.2 h)) st m.1 m.2 h
    hunique rfl

/-- **The handoff stub**: the pass that owns a declared handoff move `m`.  Its
entry claims the whole frontier is `{m}` (plus a positional requirement `need`
and a semantic extra); it places `m` and makes no exit claim.  This is the
seam rule in executable form: the previous pass exposes `m`, this pass places
it. -/
def handoffStub (m : Position d × TileType d (GluePort Label)) (need : CutNeed d)
    (extra : S.State → Prop) : DeclaredPass S :=
  ofForced ⟨need, LocalFrontier.global {m}, extra⟩ 1 {m.1}
    ⟨CutNeed.none, LocalFrontier.silent ∅, fun _ => True⟩
    (fun st _ hentry => by
      have hfr := hentry.2.1
      have hunique : ∀ p t, S.CanAttach st p t ↔ (p = m.1 ∧ t = m.2) := by
        intro p t
        rw [hfr p (Set.mem_univ _) t]
        change (p, t) ∈ ({m} : Finset _) ↔ _
        rw [Finset.mem_singleton]
        constructor
        · rintro rfl
          exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩
          rfl
      have h : S.CanAttach st m.1 m.2 := (hunique m.1 m.2).mpr ⟨rfl, rfl⟩
      refine ⟨singlePrefix st m h hunique, rfl, ?_, ?_⟩
      · intro p
        rw [Finset.mem_singleton]
        constructor
        · rintro rfl
          exact ⟨0, rfl⟩
        · rintro ⟨i, rfl⟩
          rw [Subsingleton.elim i 0]
          rfl
      · exact ⟨CutNeed.none_holds _, LocalFrontier.silent_empty_holds _, trivial⟩)

/-- **The handoff stub completes**: from a producible state meeting its entry
cut, one step reaches its completed phase. -/
theorem handoffStub_complete (m : Position d × TileType d (GluePort Label))
    (need : CutNeed d) (extra : S.State → Prop) {st : S.State} (hprod : S.Producible st)
    (hentry : (handoffStub m need extra).entry.Holds st) :
    ∃ st', S.FiniteProduces st st' ∧ (handoffStub m need extra).At (Fin.last 1) st' :=
  ofForced_complete hprod hentry

/-! ## Region-forced chronologies -/

/-- **The adapter from `RegionForced`.**  Phases are the chronology indices;
`At i` is the gadget invariant (phase, clean rim, fed entry).  The entry cut
carries the invariant at phase 0 as its extra; the exit cut records the
chronology cells as occupied, claims the footprint silent (`done_inside`) and
carries the invariant at the last phase.  Outside steps are unconstrained by
the contract, so the guard is a parameter and `hguard` is its obligation:
no outside step of an active gadget lands in `guard`. -/
def ofRegionForced {N : ℕ} {C : RegionChronology S N} {entry exit : Position d}
    {Fed : S.State → Prop} (h : RegionForced S C entry exit Fed) (need : CutNeed d)
    (guard : Set (Position d))
    (hguard : ∀ (i : Fin N) st p t, S.Producible st → C.Phase i.castSucc st →
      RimClean S C.region entry st → Fed st → S.CanAttach st p t →
      p ∉ C.region → p ∉ guard) :
    DeclaredPass S where
  Phase := Fin (N + 1)
  Outcome := Unit
  start := 0
  At i st := C.Phase i st ∧ RimClean S C.region entry st ∧ Fed st
  done := lastDone N
  entry := ⟨need, LocalFrontier.silent ∅,
    fun st => C.Phase 0 st ∧ RimClean S C.region entry st ∧ Fed st⟩
  exit _ := ⟨⟨Finset.univ.image C.pos, ∅⟩, LocalFrontier.silent ↑C.region,
    fun st => C.Phase (Fin.last N) st ∧ RimClean S C.region entry st ∧ Fed st⟩
  mayWrite := C.region
  mustWrite _ := Finset.univ.image C.pos
  must_subset _ := by
    intro p hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
    exact C.pos_mem j
  guard := guard
  start_at _ _ hentry := hentry.2.2
  phase_of_step q st st' _ hprod hat hstep := by
    obtain ⟨hph, hrim, hfed⟩ := hat
    obtain ⟨hcase, hrim', hfed'⟩ := h.phase_of_step hprod hph hrim hfed hstep
    rcases hcase with h1 | ⟨j, _, h2⟩
    · exact ⟨q, h1, hrim', hfed'⟩
    · exact ⟨j.succ, h2, hrim', hfed'⟩
  step_guard q st p t hdone hprod hat hatt := by
    obtain ⟨hph, hrim, hfed⟩ := hat
    by_cases hp : p ∈ C.region
    · exact Or.inl hp
    · obtain ⟨j, rfl⟩ := exists_castSucc_of_lastDone_none hdone
      exact Or.inr (hguard j st p t hprod hph hrim hfed hatt hp)
  done_exit q st o hat hdone := by
    obtain ⟨hph, hrim, hfed⟩ := hat
    rw [lastDone_eq_some hdone] at hph
    refine ⟨⟨fun p hp => ?_, fun p hp => absurd hp (Finset.notMem_empty p)⟩, ?_,
      hph, hrim, hfed⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
      intro hvac
      have := hph.1 j (by simp)
      unfold Configuration.Vacant at hvac
      rw [hvac] at this
      cases this
    · intro p hp t
      exact iff_of_false (h.done_inside st hph hrim hfed p hp t) (Finset.notMem_empty _)
  done_must q st o hat hdone := by
    obtain ⟨hph, -, -⟩ := hat
    rw [lastDone_eq_some hdone] at hph
    intro p hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
    intro hvac
    have := hph.1 j (by simp)
    unfold Configuration.Vacant at hvac
    rw [hvac] at this
    cases this

end DeclaredPass

end ATAM
end Tile

#print axioms Tile.ATAM.DeclaredPass.frame_step
#print axioms Tile.ATAM.DeclaredPass.ofForced
#print axioms Tile.ATAM.DeclaredPass.ofForced_complete
#print axioms Tile.ATAM.DeclaredPass.handoffStub
#print axioms Tile.ATAM.DeclaredPass.handoffStub_complete
#print axioms Tile.ATAM.DeclaredPass.ofRegionForced
