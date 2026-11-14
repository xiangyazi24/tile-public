/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.System

@[expose] public section


/-!
# The occupancy/vacancy ledger of a pass composition

A pass of the whole-block machine starts from a *cut*: some cells must already be
occupied (its blockers) and some must still be vacant (its route and its handoff
cell).  When passes are composed, these facts are not local to the pass that
needs them: a cell a later pass needs vacant may have been written by any
earlier pass, not only by its immediate predecessor.  The C8 round-2 defect
(a return-fork cell occupied by an earlier writer's residue) is exactly such a
collision.

This file makes those facts finite data and checks them once, by set algebra:

* `CutNeed` is the materialized occupied/vacant requirement of a cut;
* `Effect` is what a pass may write (`mayWrite`) and what it is guaranteed to
  have written when it completes (`mustWrite`);
* `Ledger` is the accumulated knowledge (known occupied, known vacant) along a
  history; `Ledger.advance` grows the occupied side by `mustWrite` and shrinks
  the vacant side by `mayWrite`, and `Ledger.holds_advance` proves that this is
  sound for any before/after pair whose change is confined to `mayWrite`;
* `Ledger.Covers` is the gate a pass must pass before it may start, and
  `CutNeed.holds_of_ledger` turns the gate into the cut's occupancy facts.

`firstResidueConflict` is the decidable diagnostic: scanning a serial stage list
it reports the first later stage, the earlier stage and the colliding cells at
which an earlier `mayWrite` meets a later required-vacant set.  Its soundness
(`firstResidueConflict_some`) and completeness (`firstResidueConflict_none`)
are proved, and `not_covers_of_writer` shows that a reported collision really
blocks the ledger gate.

Nothing here mentions glue, temperature or a system: the payload type of the
configurations is arbitrary.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM

open Geometry

variable {d : ℕ}

/-! ## Cut requirements -/

/-- **The positional requirement of a cut**: the cells that must be occupied
(blockers the pass reads) and the cells that must be vacant (the route still to
be written and the handoff cell). -/
structure CutNeed (d : ℕ) where
  /-- Cells the cut needs occupied. -/
  occupied : Finset (Position d)
  /-- Cells the cut needs vacant. -/
  vacant : Finset (Position d)

namespace CutNeed

/-- A configuration meets a requirement when every required-occupied cell is
occupied and every required-vacant cell is vacant. -/
def Holds {α : Type*} (N : CutNeed d) (c : Configuration (Position d) α) : Prop :=
  (∀ p ∈ N.occupied, ¬ Configuration.Vacant c p) ∧
    (∀ p ∈ N.vacant, Configuration.Vacant c p)

/-- The empty requirement. -/
def none : CutNeed d := ⟨∅, ∅⟩

theorem none_holds {α : Type*} (c : Configuration (Position d) α) :
    (none : CutNeed d).Holds c :=
  ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩

end CutNeed

/-! ## Effects -/

/-- **The positional effect of a pass**: every cell it can possibly fill, and
the cells it is guaranteed to have filled when it completes.  The handoff cell
a pass exposes is *not* in either set: the next pass owns that placement. -/
structure Effect (d : ℕ) where
  /-- Any cell the pass can fill. -/
  mayWrite : Finset (Position d)
  /-- Cells guaranteed occupied when the pass has completed. -/
  mustWrite : Finset (Position d)
  /-- What is guaranteed is possible. -/
  must_subset : mustWrite ⊆ mayWrite

/-- A change from `before` to `after` touches only cells of `W`. -/
def ChangesOnly {α : Type*} (W : Finset (Position d))
    (before after : Configuration (Position d) α) : Prop :=
  ∀ p, p ∉ W → after p = before p

/-- A before/after pair realizes an effect: it changes only `mayWrite`, and
every `mustWrite` cell is occupied afterwards.  (Under concurrent outside
activity `ChangesOnly` is false for the whole assembly; the composition layer
therefore uses the framed form `Ledger.Frame` instead, see
`Tile.ATAM.PassProgram`.) -/
def Effect.Holds {α : Type*} (E : Effect d)
    (before after : Configuration (Position d) α) : Prop :=
  ChangesOnly E.mayWrite before after ∧
    ∀ p ∈ E.mustWrite, ¬ Configuration.Vacant after p

/-! ## The ledger -/

/-- **The accumulated occupancy/vacancy knowledge** along a history: cells known
occupied (incoming seed and blockers, plus every completed pass's `mustWrite`)
and cells known still vacant (the reserve, minus every completed pass's
`mayWrite`). -/
structure Ledger (d : ℕ) where
  /-- Cells known occupied. -/
  occupied : Finset (Position d)
  /-- Cells known vacant. -/
  vacant : Finset (Position d)
  /-- No cell is known both ways. -/
  disjoint : Disjoint occupied vacant

namespace Ledger

/-- A configuration supports the ledger. -/
def Holds {α : Type*} (L : Ledger d) (c : Configuration (Position d) α) : Prop :=
  (∀ p ∈ L.occupied, ¬ Configuration.Vacant c p) ∧
    (∀ p ∈ L.vacant, Configuration.Vacant c p)

/-- **The ledger while a pass with write set `W` is running**: known-occupied
cells are occupied, and known-vacant cells outside `W` are vacant.  Cells of
`W` are the running pass's business. -/
def Frame {α : Type*} (L : Ledger d) (W : Finset (Position d))
    (c : Configuration (Position d) α) : Prop :=
  (∀ p ∈ L.occupied, ¬ Configuration.Vacant c p) ∧
    (∀ p ∈ L.vacant, p ∉ W → Configuration.Vacant c p)

theorem Holds.frame {α : Type*} {L : Ledger d} {c : Configuration (Position d) α}
    (h : L.Holds c) (W : Finset (Position d)) : L.Frame W c :=
  ⟨h.1, fun p hp _ => h.2 p hp⟩

/-- **Advance the ledger past a completed pass**: known occupied grows by the
must-residue, known vacant shrinks by the may-residue. -/
def advance (L : Ledger d) (E : Effect d) : Ledger d where
  occupied := L.occupied ∪ E.mustWrite
  vacant := L.vacant \ E.mayWrite
  disjoint := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset L.disjoint,
      Finset.disjoint_of_subset_left E.must_subset Finset.disjoint_sdiff⟩

@[simp] theorem advance_occupied (L : Ledger d) (E : Effect d) :
    (L.advance E).occupied = L.occupied ∪ E.mustWrite := rfl

@[simp] theorem advance_vacant (L : Ledger d) (E : Effect d) :
    (L.advance E).vacant = L.vacant \ E.mayWrite := rfl

/-- An occupied cell stays occupied in a larger configuration. -/
theorem not_vacant_of_sub {α : Type*} {c c' : Configuration (Position d) α}
    (hsub : Configuration.IsSubconfiguration c c') {p : Position d}
    (hp : ¬ Configuration.Vacant c p) : ¬ Configuration.Vacant c' p := by
  intro hvac
  apply hp
  unfold Configuration.Vacant at hvac ⊢
  cases h : c p with
  | none => rfl
  | some a =>
      have := hsub p a h
      rw [hvac] at this
      cases this

/-- **Soundness of `advance`.**  If the ledger holds before, growth only adds
tiles, and the pair realizes the effect, the advanced ledger holds after.  The
occupied half is monotonicity plus `mustWrite`; the vacant half is
`ChangesOnly`. -/
theorem holds_advance {α : Type*} {L : Ledger d} {E : Effect d}
    {before after : Configuration (Position d) α}
    (hL : L.Holds before) (hsub : Configuration.IsSubconfiguration before after)
    (hE : E.Holds before after) : (L.advance E).Holds after := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rcases Finset.mem_union.mp hp with hp | hp
    · exact not_vacant_of_sub hsub (hL.1 p hp)
    · exact hE.2 p hp
  · obtain ⟨hpL, hpE⟩ := Finset.mem_sdiff.mp hp
    unfold Configuration.Vacant
    rw [hE.1 p hpE]
    exact hL.2 p hpL

/-- **Framed soundness of `advance`**, the form the composition layer uses: the
running pass's frame plus its completion residue give the advanced ledger. -/
theorem holds_advance_of_frame {α : Type*} {L : Ledger d} {E : Effect d}
    {c : Configuration (Position d) α} (hF : L.Frame E.mayWrite c)
    (hmust : ∀ p ∈ E.mustWrite, ¬ Configuration.Vacant c p) :
    (L.advance E).Holds c := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rcases Finset.mem_union.mp hp with hp | hp
    · exact hF.1 p hp
    · exact hmust p hp
  · obtain ⟨hpL, hpE⟩ := Finset.mem_sdiff.mp hp
    exact hF.2 p hpL hpE

/-! ## The gate -/

/-- **The ledger covers a cut requirement** when every required-occupied cell is
known occupied and every required-vacant cell is known vacant. -/
def Covers (L : Ledger d) (N : CutNeed d) : Prop :=
  N.occupied ⊆ L.occupied ∧ N.vacant ⊆ L.vacant

instance (L : Ledger d) (N : CutNeed d) : Decidable (L.Covers N) := by
  unfold Covers; infer_instance

/-- A known-occupied cell that the cut needs vacant blocks the gate. -/
theorem not_covers_of_occupied (L : Ledger d) (N : CutNeed d) {p : Position d}
    (hocc : p ∈ L.occupied) (hvac : p ∈ N.vacant) : ¬ L.Covers N := by
  intro h
  exact Finset.disjoint_left.mp L.disjoint hocc (h.2 hvac)

end Ledger

/-- **The gate gives the cut.**  A covered requirement holds in every
configuration supporting the ledger. -/
theorem CutNeed.holds_of_ledger {α : Type*} {L : Ledger d} {N : CutNeed d}
    {c : Configuration (Position d) α} (hL : L.Holds c) (hcover : L.Covers N) :
    N.Holds c :=
  ⟨fun p hp => hL.1 p (hcover.1 hp), fun p hp => hL.2 p (hcover.2 hp)⟩

/-! ## Histories -/

namespace Ledger

/-- Advance a ledger past a whole history of completed effects, oldest first. -/
def advanceAll (L : Ledger d) : List (Effect d) → Ledger d
  | [] => L
  | E :: Es => (L.advance E).advanceAll Es

/-- The known-vacant set only shrinks along a history. -/
theorem advanceAll_vacant_subset (L : Ledger d) (Es : List (Effect d)) :
    (L.advanceAll Es).vacant ⊆ L.vacant := by
  induction Es generalizing L with
  | nil => exact Finset.Subset.refl _
  | cons E Es ih =>
      exact Finset.Subset.trans (ih (L.advance E)) Finset.sdiff_subset

/-- **A cell any earlier effect may have written is never known vacant again.** -/
theorem not_mem_vacant_advanceAll (L : Ledger d) {Es : List (Effect d)} {E : Effect d}
    (hE : E ∈ Es) {p : Position d} (hp : p ∈ E.mayWrite) :
    p ∉ (L.advanceAll Es).vacant := by
  induction Es generalizing L with
  | nil => simp at hE
  | cons E' Es ih =>
      rcases List.mem_cons.mp hE with rfl | hE
      · intro hmem
        have := advanceAll_vacant_subset (L.advance E) Es hmem
        exact (Finset.mem_sdiff.mp this).2 hp
      · exact ih (L.advance E') hE

/-- **A residue collision blocks the gate.**  If any effect of the history may
write a cell the next cut needs vacant, the advanced ledger does not cover that
cut, whatever the initial ledger was.  This is the form in which the C8 round-2
defect (an earlier writer's residue on a cell the return route needs vacant)
fails: before the return pass theorem is ever invoked. -/
theorem not_covers_of_writer (L : Ledger d) {Es : List (Effect d)} {E : Effect d}
    (hE : E ∈ Es) (N : CutNeed d) {p : Position d} (hp : p ∈ E.mayWrite)
    (hN : p ∈ N.vacant) : ¬ (L.advanceAll Es).Covers N :=
  fun h => not_mem_vacant_advanceAll L hE hp (h.2 hN)

end Ledger

/-! ## The residue diagnostic -/

section Diagnostic

variable {σ : Type*}

/-- The first stage of `hist` (oldest first) whose `mayWrite` meets the
required-vacant set of `N`, with the colliding cells. -/
def firstWriterConflict (hist : List (σ × Effect d)) (N : CutNeed d) :
    Option (σ × Finset (Position d)) :=
  match hist with
  | [] => none
  | (a, E) :: rest =>
      if Disjoint E.mayWrite N.vacant then firstWriterConflict rest N
      else some (a, E.mayWrite ∩ N.vacant)

theorem firstWriterConflict_some {hist : List (σ × Effect d)} {N : CutNeed d}
    {a : σ} {X : Finset (Position d)}
    (h : firstWriterConflict hist N = some (a, X)) :
    ∃ E, (a, E) ∈ hist ∧ X = E.mayWrite ∩ N.vacant ∧ X.Nonempty := by
  induction hist with
  | nil => simp [firstWriterConflict] at h
  | cons x rest ih =>
      obtain ⟨b, E⟩ := x
      simp only [firstWriterConflict] at h
      split_ifs at h with hdis
      · obtain ⟨E', hmem, hX, hne⟩ := ih h
        exact ⟨E', List.mem_cons_of_mem _ hmem, hX, hne⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨E, List.mem_cons_self, rfl, ?_⟩
        rwa [← Finset.not_disjoint_iff_nonempty_inter]

theorem firstWriterConflict_none {hist : List (σ × Effect d)} {N : CutNeed d}
    (h : firstWriterConflict hist N = none) :
    ∀ x ∈ hist, Disjoint x.2.mayWrite N.vacant := by
  induction hist with
  | nil => simp
  | cons x rest ih =>
      obtain ⟨b, E⟩ := x
      simp only [firstWriterConflict] at h
      by_cases hdis : Disjoint E.mayWrite N.vacant
      · rw [if_pos hdis] at h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hdis
        · exact ih h y hy
      · rw [if_neg hdis] at h
        cases h

/-- Scan a serial stage list; `hist` holds the effects of the stages already
passed, oldest first. -/
def firstResidueConflictFrom (hist : List (σ × Effect d)) :
    List (σ × Effect d × CutNeed d) → Option (σ × σ × Finset (Position d))
  | [] => none
  | (b, E, N) :: rest =>
      match firstWriterConflict hist N with
      | some (a, X) => some (a, b, X)
      | none => firstResidueConflictFrom (hist ++ [(b, E)]) rest

/-- **The residue diagnostic.**  For a serial list of stages (name, effect,
entry requirement), return the first later stage `b`, an earlier stage `a` and
the nonempty set of cells that `a` may write and `b` needs vacant; `none` when
no earlier may-write meets any later vacancy requirement.  Decidable data:
`decide` evaluates it on concrete stage tables. -/
def firstResidueConflict (stages : List (σ × Effect d × CutNeed d)) :
    Option (σ × σ × Finset (Position d)) :=
  firstResidueConflictFrom [] stages

/-- Soundness of the scan with an accumulator. -/
theorem firstResidueConflictFrom_some (hist : List (σ × Effect d))
    (stages : List (σ × Effect d × CutNeed d)) {a b : σ} {X : Finset (Position d)}
    (h : firstResidueConflictFrom hist stages = some (a, b, X)) :
    ∃ pre Eb Nb post, stages = pre ++ (b, Eb, Nb) :: post ∧
      ∃ Ea, (a, Ea) ∈ hist ++ pre.map (fun s => (s.1, s.2.1)) ∧
        X = Ea.mayWrite ∩ Nb.vacant ∧ X.Nonempty := by
  induction stages generalizing hist with
  | nil => simp [firstResidueConflictFrom] at h
  | cons s rest ih =>
      obtain ⟨b', E, N⟩ := s
      simp only [firstResidueConflictFrom] at h
      cases hw : firstWriterConflict hist N with
      | some v =>
          obtain ⟨a', X'⟩ := v
          rw [hw] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨Ea, hmem, hX, hne⟩ := firstWriterConflict_some hw
          exact ⟨[], E, N, rest, rfl, Ea, by simpa using hmem, hX, hne⟩
      | none =>
          rw [hw] at h
          obtain ⟨pre, Eb, Nb, post, hrest, Ea, hmem, hX, hne⟩ := ih _ h
          refine ⟨(b', E, N) :: pre, Eb, Nb, post, by rw [hrest]; rfl, Ea, ?_, hX, hne⟩
          simpa [List.append_assoc] using hmem

/-- Completeness of the scan with an accumulator. -/
theorem firstResidueConflictFrom_none (hist : List (σ × Effect d))
    (stages : List (σ × Effect d × CutNeed d))
    (h : firstResidueConflictFrom hist stages = none) :
    ∀ pre b Eb Nb post, stages = pre ++ (b, Eb, Nb) :: post →
      ∀ x ∈ hist ++ pre.map (fun s => (s.1, s.2.1)), Disjoint x.2.mayWrite Nb.vacant := by
  induction stages generalizing hist with
  | nil => intro pre b Eb Nb post hs; simp at hs
  | cons s rest ih =>
      obtain ⟨b', E, N⟩ := s
      simp only [firstResidueConflictFrom] at h
      cases hw : firstWriterConflict hist N with
      | some v =>
          obtain ⟨a', X'⟩ := v
          rw [hw] at h
          simp at h
      | none =>
          rw [hw] at h
          intro pre b Eb Nb post hs x hx
          cases pre with
          | nil =>
              simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hs
              obtain ⟨⟨-, -, rfl⟩, -⟩ := hs
              simp only [List.map_nil, List.append_nil] at hx
              exact firstWriterConflict_none hw x hx
          | cons s' pre =>
              simp only [List.cons_append, List.cons.injEq] at hs
              obtain ⟨rfl, hs⟩ := hs
              apply ih (hist ++ [(b', E)]) h pre b Eb Nb post hs x
              simpa [List.append_assoc] using hx

/-- **Soundness of the diagnostic**: a reported conflict names a later stage
`b` of the list, an earlier stage `a` before it, and the nonempty set of cells
that `a` may write and `b` needs vacant. -/
theorem firstResidueConflict_some {stages : List (σ × Effect d × CutNeed d)}
    {a b : σ} {X : Finset (Position d)}
    (h : firstResidueConflict stages = some (a, b, X)) :
    ∃ pre Eb Nb post, stages = pre ++ (b, Eb, Nb) :: post ∧
      ∃ Ea, (a, Ea) ∈ pre.map (fun s => (s.1, s.2.1)) ∧
        X = Ea.mayWrite ∩ Nb.vacant ∧ X.Nonempty := by
  obtain ⟨pre, Eb, Nb, post, hs, Ea, hmem, hX, hne⟩ :=
    firstResidueConflictFrom_some [] stages h
  exact ⟨pre, Eb, Nb, post, hs, Ea, by simpa using hmem, hX, hne⟩

/-- **Completeness of the diagnostic**: when it reports nothing, every earlier
stage's `mayWrite` is disjoint from every later stage's required-vacant set. -/
theorem firstResidueConflict_none {stages : List (σ × Effect d × CutNeed d)}
    (h : firstResidueConflict stages = none) :
    ∀ pre b Eb Nb post, stages = pre ++ (b, Eb, Nb) :: post →
      ∀ x ∈ pre, Disjoint x.2.1.mayWrite Nb.vacant := by
  intro pre b Eb Nb post hs x hx
  have := firstResidueConflictFrom_none [] stages h pre b Eb Nb post hs (x.1, x.2.1)
    (by simp only [List.nil_append, List.mem_map]; exact ⟨x, hx, rfl⟩)
  exact this

/-- **A reported conflict blocks the ledger gate** of the later stage, for every
initial ledger: the later stage cannot start on the ledger accumulated from
the stages before it. -/
theorem not_covers_of_firstResidueConflict (L : Ledger d)
    {stages : List (σ × Effect d × CutNeed d)} {a b : σ} {X : Finset (Position d)}
    (h : firstResidueConflict stages = some (a, b, X)) :
    ∃ pre Eb Nb post, stages = pre ++ (b, Eb, Nb) :: post ∧
      ¬ (L.advanceAll (pre.map fun s => s.2.1)).Covers Nb := by
  obtain ⟨pre, Eb, Nb, post, hs, Ea, hmem, hX, p, hp⟩ := firstResidueConflict_some h
  refine ⟨pre, Eb, Nb, post, hs, ?_⟩
  rw [hX] at hp
  obtain ⟨hpa, hpb⟩ := Finset.mem_inter.mp hp
  obtain ⟨s, hs', hseq⟩ := List.mem_map.mp hmem
  have hEa : Ea ∈ pre.map (fun s => s.2.1) :=
    List.mem_map.mpr ⟨s, hs', by simp only [Prod.mk.injEq] at hseq; exact hseq.2⟩
  exact Ledger.not_covers_of_writer L hEa Nb hpa hpb

end Diagnostic

end ATAM
end Tile

#print axioms Tile.ATAM.Ledger.holds_advance
#print axioms Tile.ATAM.Ledger.holds_advance_of_frame
#print axioms Tile.ATAM.CutNeed.holds_of_ledger
#print axioms Tile.ATAM.Ledger.not_covers_of_writer
#print axioms Tile.ATAM.firstResidueConflict_some
#print axioms Tile.ATAM.firstResidueConflict_none
#print axioms Tile.ATAM.not_covers_of_firstResidueConflict
