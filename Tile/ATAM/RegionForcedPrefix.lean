/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Advance
public import Tile.ATAM.ForcedPrefix
public import Tile.ATAM.Transitivity

@[expose] public section


/-!
# Region-relative forced prefixes

`ForcedPrefix` records a growth whose every step is the *globally* unique
attachment.  A gadget cannot promise that: the rest of the lattice keeps
growing while the gadget runs.  What a gadget can promise is the same
statement relativised to its own footprint:

* inside the footprint, in any legal state whose entry cell is fed, whose
  **vacant** cells carry no incoming bond except at the entry, and whose
  chronology cells are filled up to phase `i`, the only attachable move is the
  `i`-th cell of the chronology with its declared tile;
* outside the footprint, the gadget's own placements change nothing, except at
  one declared exit cell where the hand-off happens.

That pair is `RegionForced`.  It is preserved by arbitrary interleaved outside
activity, it advances by exactly one chronology cell per inside step, and — the
point of the file — it **composes**: two gadgets whose regions are disjoint and
whose seam is the first one's last cell form one gadget over the union region
(`RegionForced.seq`), and a list of links folds into a row (`RegionForced.row`).

Nothing here is specific to a temperature, a dimension, or a glue alphabet: the
contract's clauses are fields, and the theorems only ever consume them.

## The vacancy guard (third revision)

`RimClean` asks its condition **only at vacant footprint cells**, and names no
exit.  Both halves are forced.  An occupied gadget cell may legally receive any
live face — a downstream neighbour reads a finished cell by occupancy, and the
gadget's own last cell publishes into its hand-off cell — so the unguarded
condition is false for real atoms, and exempting a single named exit is not
enough: a transducer has two such cells, its hand-off and its write cell.  The
classifier loses nothing, because `S.CanAttach st p t` presupposes `p` vacant,
so every consumer reads the rim at a vacant cell.

Two consequences propagate.  `Gadget.Step.back` must exempt the face pointing
at `A.exit` — dual to `fwd`'s exemption at `B.entry` — because the seam bond is
live in both directions and an unexempted `back` contradicts a live seam.  And
`rim_preserved` is premised on a *phase*: splitting a merged rim back into its
left half is possible exactly when the left gadget's exit cell is still vacant
(below the seam) or its own footprint is exhausted (above it), and the phase is
what decides which.
-/

namespace Tile
namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## 0. Reachability bookkeeping

The outside-activity clauses of the contract below are stated over *producible*
states rather than over all legal states.  That restriction is not cosmetic:
an arbitrary legal state may park a stray tile just outside the rim that no
production could have put there, and that tile can later bond toward the
footprint, so the all-states form of `rim_preserved` is false for real atoms.
Every consumer of those clauses therefore has to carry producibility along, and
these two lemmas are what carries it. -/

/-- **Producibility survives one legal step.** -/
theorem producible_oneStep {S : System d Label} {st st' : S.State}
    (hst : S.Producible st) (hstep : S.OneStep st st') : S.Producible st' :=
  System.Produces.trans S hst
    (System.FiniteProduces.toProduces S (Relation.ReflTransGen.single hstep))

/-- **Producibility survives a whole finite production.** -/
theorem producible_finiteProduces {S : System d Label} {st st' : S.State}
    (hst : S.Producible st) (hprod : S.FiniteProduces st st') :
    S.Producible st' :=
  System.Produces.trans S hst (System.FiniteProduces.toProduces S hprod)

/-- **Producibility survives taking a named attachment.** -/
theorem producible_attachState {S : System d Label} {st : S.State}
    {p : Geometry.Position d} {t : TileType d (GluePort Label)}
    (h : S.CanAttach st p t) (hst : S.Producible st) :
    S.Producible (S.attachState st p t h) :=
  producible_oneStep hst (S.canAttach_oneStep st p t h)

/-- **Vacancy is only ever lost.**  A cell vacant after an attachment was
already vacant before it. -/
theorem vacant_of_attachState {S : System d Label} {st : S.State}
    {q : Geometry.Position d} {u : TileType d (GluePort Label)}
    (h : S.CanAttach st q u) {p : Geometry.Position d}
    (hvac : Configuration.Vacant (S.attachState st q u h).1 p) :
    Configuration.Vacant st.1 p := by
  by_cases hpq : p = q
  · subst hpq
    have hsome : (S.attachState st p u h).1 p = some u := by
      rw [S.attachState_val]; exact Configuration.place_same _ _ _
    rw [show (S.attachState st p u h).1 p = none from hvac] at hsome
    exact absurd hsome (by simp)
  · have hval : (S.attachState st q u h).1 p = st.1 p := by
      rw [S.attachState_val]; exact Configuration.place_of_ne st.1 u hpq
    change st.1 p = none
    rw [← hval]
    exact hvac

/-! ## 1. The chronology of a region -/

/-- **A chronology inside a region**: the cells the gadget will occupy, in the
order it occupies them, with the tile each one takes.  `region` is the gadget's
declared footprint; it may be larger than the chronology, and the contract then
also promises that the extra cells never become attachable. -/
structure RegionChronology (S : System d Label) (N : ℕ) where
  /-- The gadget's footprint. -/
  region : Finset (Geometry.Position d)
  /-- Where the `i`-th cell of the chronology sits. -/
  pos : Fin N → Geometry.Position d
  /-- What the `i`-th cell of the chronology carries. -/
  tile : Fin N → TileType d (GluePort (Label))
  /-- Every chronology cell is inside the footprint. -/
  pos_mem : ∀ i, pos i ∈ region
  /-- A chronology visits each cell once. -/
  pos_injective : Function.Injective pos

namespace RegionChronology

variable {S : System d Label} {N : ℕ}

/-- **Phase `i`**: the first `i` chronology cells hold their tiles and every
later one is still vacant.  Nothing is said about the rest of the footprint,
nor about anything outside it. -/
def Phase (C : RegionChronology S N) (i : Fin (N + 1)) (st : S.State) : Prop :=
  (∀ j : Fin N, j.val < i.val → st.1 (C.pos j) = some (C.tile j)) ∧
    (∀ j : Fin N, i.val ≤ j.val → Configuration.Vacant st.1 (C.pos j))

/-- The chronology read as an explicit chronological placement list. -/
def placements (C : RegionChronology S N) : List S.Placement :=
  List.ofFn (fun i => ({ position := C.pos i, tile := C.tile i } : S.Placement))

@[simp]
theorem length_placements (C : RegionChronology S N) :
    C.placements.length = N := by
  simp [placements]

theorem getElem_placements (C : RegionChronology S N) (k : ℕ) (hk : k < N) :
    C.placements[k]'(by simpa using hk) =
      ({ position := C.pos ⟨k, hk⟩, tile := C.tile ⟨k, hk⟩ } : S.Placement) := by
  simp [placements]

/-- **A chronology cell is never the target of another chronology cell.** -/
theorem pos_ne (C : RegionChronology S N) {i j : Fin N} (h : i ≠ j) :
    C.pos i ≠ C.pos j := fun hc => h (C.pos_injective hc)

/-- **Placing the `i`-th cell advances the phase by one.**  Pure bookkeeping on
`Configuration.place`: the new cell holds its tile, earlier cells are untouched
because the chronology is injective, and later ones stay vacant. -/
theorem phase_attach (C : RegionChronology S N) (i : Fin N) (st : S.State)
    (hphase : C.Phase i.castSucc st)
    (h : S.CanAttach st (C.pos i) (C.tile i)) :
    C.Phase i.succ (S.attachState st (C.pos i) (C.tile i) h) := by
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [S.attachState_val]
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using hj) with hlt | heq
    · have hne : C.pos j ≠ C.pos i := C.pos_ne (Fin.ne_of_val_ne (by omega))
      rw [Configuration.place_of_ne st.1 (C.tile i) hne]
      exact hphase.1 j (by simpa using hlt)
    · have hij : j = i := Fin.ext heq
      subst hij
      exact Configuration.place_same _ _ _
  · intro j hj
    have hne : C.pos j ≠ C.pos i :=
      C.pos_ne (Fin.ne_of_val_ne (by simp at hj; omega))
    change (S.attachState st (C.pos i) (C.tile i) h).1 (C.pos j) = none
    rw [S.attachState_val, Configuration.place_of_ne st.1 (C.tile i) hne]
    exact hphase.2 j (by simp at hj ⊢; omega)

/-- **An outside placement leaves the phase alone.** -/
theorem phase_outside (C : RegionChronology S N) {i : Fin (N + 1)} {st : S.State}
    (hphase : C.Phase i st) {p : Geometry.Position d}
    {t : TileType d (GluePort Label)} (h : S.CanAttach st p t)
    (hp : p ∉ C.region) :
    C.Phase i (S.attachState st p t h) := by
  have hne : ∀ j : Fin N, C.pos j ≠ p := fun j hc => hp (hc ▸ C.pos_mem j)
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [S.attachState_val, Configuration.place_of_ne st.1 t (hne j)]
    exact hphase.1 j hj
  · change (S.attachState st p t h).1 (C.pos j) = none
    rw [S.attachState_val, Configuration.place_of_ne st.1 t (hne j)]
    exact hphase.2 j hj

end RegionChronology

/-! ## 2. Rim cleanliness -/

/-- **A vacant neighbour contributes nothing**, in the form the rim lemmas
below read it. -/
theorem contribution_of_vacant_nbr {S : System d Label}
    {c : RawAssembly d (GluePort Label)} {p : Geometry.Position d}
    {t : TileType d (GluePort Label)} {e : Geometry.Direction d}
    (h : Configuration.Vacant c (nbr p e)) :
    contribution S.glue.interactionLaw c p t e = 0 :=
  contribution_of_vacant S.glue.interactionLaw c (nbr p e) p t rfl h

/-- **No outside face bonds into the region except at the declared entry.**
Read outward from a **vacant** footprint cell `p`: along every direction whose
neighbour lies outside the footprint and is not the declared entry, no
inventory tile receives any bond at `p`.

The vacancy guard on `p` is the content of this revision, and it replaces the
exit clause outright.  A gadget publishes into its hand-off cell — that is what
an exit *is* — and a neighbour reads a finished gadget cell by occupancy, so an
*occupied* footprint cell may legally receive any live face; demanding
blankness there is simply false, whether or not one cell is exempted by name.
The classifier never needs it there either: `S.CanAttach st p t` presupposes
`p` vacant, so every consumer below reads the rim at a vacant cell.  With the
guard in place no exit has to be named and `RimClean` loses that argument. -/
def RimClean (S : System d Label) (region : Finset (Geometry.Position d))
    (entry : Geometry.Position d) (st : S.State) : Prop :=
  ∀ p ∈ region, Configuration.Vacant st.1 p →
    ∀ e : Geometry.Direction d, nbr p e ∉ region → nbr p e ≠ entry →
    ∀ t ∈ S.tileSet, contribution S.glue.interactionLaw st.1 p t e = 0

/-- **An inside placement cannot break rim cleanliness.**  Every face the rim
condition reads points at a cell outside the region, an inside placement
changes no such cell, and a cell vacant afterwards was vacant before. -/
theorem RimClean.attach_inside {S : System d Label}
    {region : Finset (Geometry.Position d)} {entry : Geometry.Position d}
    {st : S.State} (hrim : RimClean S region entry st)
    {q : Geometry.Position d} {u : TileType d (GluePort Label)}
    (hq : q ∈ region) (h : S.CanAttach st q u) :
    RimClean S region entry (S.attachState st q u h) := by
  intro p hp hvac e hout hentry t ht
  have hne : nbr p e ≠ q := fun hc => hout (hc ▸ hq)
  rw [S.attachState_val,
    contribution_place_of_ne S.glue.interactionLaw st.1 q p u t hne]
  exact hrim p hp (vacant_of_attachState h hvac) e hout hentry t ht

/-! ## 3. The contract -/

/-- **A gadget contract**: relative uniqueness inside the footprint, frozen
outside it.

Every field is an obligation on the gadget's designer; nothing below this
structure ever inspects the glue alphabet again. -/
structure RegionForced (S : System d Label) {N : ℕ} (C : RegionChronology S N)
    (entry exit : Geometry.Position d) (Fed : S.State → Prop) : Prop where
  /-- The entry cell feeds the footprint from outside it. -/
  entry_not_mem : entry ∉ C.region
  /-- Being fed is a statement about the entry cell's *content*, so a fed state
  has that cell occupied.  This is what excludes an outside step at the entry. -/
  fed_occupied : ∀ st : S.State, Fed st → ¬Configuration.Vacant st.1 entry
  /-- **The classifier**: at phase `i`, with a clean rim and a fed entry, the
  only attachment anywhere in the footprint is the `i`-th chronology cell. -/
  unique_inside : ∀ (i : Fin N) (st : S.State), C.Phase i.castSucc st →
    RimClean S C.region entry st → Fed st →
    ∀ p ∈ C.region, ∀ t, S.CanAttach st p t ↔ (p = C.pos i ∧ t = C.tile i)
  /-- **And once the chronology is exhausted the footprint is inert.**  Without
  this the footprint's non-chronology cells could still grow after the gadget
  has finished, and no clause above would forbid it. -/
  done_inside : ∀ st : S.State, C.Phase (Fin.last N) st →
    RimClean S C.region entry st → Fed st →
    ∀ p ∈ C.region, ∀ t, ¬S.CanAttach st p t
  /-- **Frozen outside**: the gadget's own placements change what is attachable
  only inside the footprint and at the declared exit cell.  Stated at a
  producible state: see the note in section 0. -/
  outside_frozen : ∀ (i : Fin N) (st : S.State), S.Producible st →
    ∀ (h : S.CanAttach st (C.pos i) (C.tile i)), C.Phase i.castSucc st →
    Fed st → ∀ p, p ∉ C.region → p ≠ exit → ∀ t,
      S.CanAttach (S.attachState st (C.pos i) (C.tile i) h) p t ↔ S.CanAttach st p t
  /-- Outside activity keeps the rim clean.  This is the clause that is
  outright **false** over all legal states — an unreachable state may hold a
  stray tile outside the rim that later bonds toward the footprint — so it is
  stated at a producible state, and, since this revision, at a state the
  gadget is actually in: a *phase*.  The phase premise is what lets a
  composite split the merged rim back into its two halves, where the second
  footprint's first cell is the first footprint's exit and is vacant exactly
  while the first gadget is still running. -/
  rim_preserved : ∀ (st : S.State), S.Producible st →
    ∀ (i : Fin (N + 1)), C.Phase i st → ∀ (p : Geometry.Position d)
    (t : TileType d (GluePort Label)) (h : S.CanAttach st p t),
    RimClean S C.region entry st → p ∉ C.region →
    RimClean S C.region entry (S.attachState st p t h)
  /-- Outside activity away from the entry cell keeps the entry fed. -/
  fed_preserved : ∀ (st : S.State), S.Producible st →
    ∀ (p : Geometry.Position d)
    (t : TileType d (GluePort Label)) (h : S.CanAttach st p t), Fed st →
    p ≠ entry → Fed (S.attachState st p t h)

/-! ### 3.0 The run core -/

/-- **What the forced replay actually consumes.**  The replay only ever places
*inside* the footprint, where `RimClean.attach_inside` already preserves the
rim, so the rim clause is deliberately absent here: these three are enough to
run the whole chronology.  Isolating them is what makes the replay independent
of the outside-activity clauses. -/
structure RegionRunCore (S : System d Label) {N : ℕ} (C : RegionChronology S N)
    (entry : Geometry.Position d) (Fed : S.State → Prop) : Prop where
  /-- The entry cell feeds the footprint from outside it. -/
  entry_not_mem : entry ∉ C.region
  /-- At phase `i`, with a clean rim and a fed entry, the only attachment
  anywhere in the footprint is the `i`-th chronology cell. -/
  unique_inside : ∀ (i : Fin N) (st : S.State), C.Phase i.castSucc st →
    RimClean S C.region entry st → Fed st →
    ∀ p ∈ C.region, ∀ t, S.CanAttach st p t ↔ (p = C.pos i ∧ t = C.tile i)
  /-- Outside activity away from the entry cell keeps the entry fed. -/
  fed_preserved : ∀ (st : S.State), S.Producible st →
    ∀ (p : Geometry.Position d)
    (t : TileType d (GluePort Label)) (h : S.CanAttach st p t), Fed st →
    p ≠ entry → Fed (S.attachState st p t h)

namespace RegionRunCore

variable {S : System d Label} {N : ℕ} {C : RegionChronology S N}
  {entry : Geometry.Position d} {Fed : S.State → Prop}

/-! ### 3.1 One forced step -/

/-- **The next chronology cell really can attach.**  The `←` half of the
classifier, read at the cell it names. -/
theorem step (h : RegionRunCore S C entry Fed) (i : Fin N) (st : S.State)
    (hphase : C.Phase i.castSucc st) (hrim : RimClean S C.region entry st)
    (hfed : Fed st) : S.CanAttach st (C.pos i) (C.tile i) :=
  (h.unique_inside i st hphase hrim hfed (C.pos i) (C.pos_mem i) (C.tile i)).mpr
    ⟨rfl, rfl⟩

/-- **And taking it advances the phase, keeping the rim clean and the entry
fed.**  Rim cleanliness survives because the step is inside the footprint;
fedness survives because the entry is outside it. -/
theorem step_phase (h : RegionRunCore S C entry Fed) (i : Fin N)
    (st : S.State) (hprod : S.Producible st) (hphase : C.Phase i.castSucc st)
    (hrim : RimClean S C.region entry st) (hfed : Fed st) :
    C.Phase i.succ
        (S.attachState st (C.pos i) (C.tile i) (h.step i st hphase hrim hfed)) ∧
      RimClean S C.region entry
        (S.attachState st (C.pos i) (C.tile i) (h.step i st hphase hrim hfed)) ∧
      Fed (S.attachState st (C.pos i) (C.tile i) (h.step i st hphase hrim hfed)) := by
  refine ⟨C.phase_attach i st hphase _, hrim.attach_inside (C.pos_mem i) _, ?_⟩
  exact h.fed_preserved st hprod (C.pos i) (C.tile i) _ hfed
    (fun hc => h.entry_not_mem (hc ▸ C.pos_mem i))

/-! ### 3.4 The forced run -/

/-- The chronology replayed from phase `i` onwards, as a genuine placement
run.  The list is the tail of `C.placements` that has not happened yet. -/
theorem run_from (h : RegionRunCore S C entry Fed) :
    ∀ (k : ℕ) (i : Fin (N + 1)), i.val + k = N → ∀ st : S.State,
      S.Producible st →
      C.Phase i st → RimClean S C.region entry st → Fed st →
      ∃ finish : S.State,
        S.PlacementRun st (C.placements.drop i.val) finish ∧
          C.Phase (Fin.last N) finish ∧
            RimClean S C.region entry finish ∧ Fed finish := by
  intro k
  induction k with
  | zero =>
      intro i hik st _ hphase hrim hfed
      have hi : i = Fin.last N := Fin.ext (by simp only [Fin.val_last]; omega)
      refine ⟨st, ?_, hi ▸ hphase, hrim, hfed⟩
      rw [List.drop_eq_nil_of_le (by simp [hi])]
      exact System.PlacementRun.nil st
  | succ k ih =>
      intro i hik st hprod hphase hrim hfed
      have hlt : i.val < N := by omega
      have hj : i = (⟨i.val, hlt⟩ : Fin N).castSucc := Fin.ext rfl
      have hphase' : C.Phase (⟨i.val, hlt⟩ : Fin N).castSucc st := hj ▸ hphase
      obtain ⟨h1, h2, h3⟩ :=
        h.step_phase ⟨i.val, hlt⟩ st hprod hphase' hrim hfed
      obtain ⟨finish, hrun, hrest⟩ :=
        ih (⟨i.val, hlt⟩ : Fin N).succ (by simp; omega) _
          (producible_attachState _ hprod) h1 h2 h3
      refine ⟨finish, ?_, hrest⟩
      rw [List.drop_eq_getElem_cons (by simpa using hlt),
        C.getElem_placements i.val hlt]
      refine System.PlacementRun.cons
        (placement := { position := C.pos ⟨i.val, hlt⟩, tile := C.tile ⟨i.val, hlt⟩ })
        (h.step ⟨i.val, hlt⟩ st hphase' hrim hfed) ?_
      simpa using hrun

/-- **The whole chronology runs, from phase zero.**  The placement list is the
gadget's own table, in order, and the final state is at the last phase. -/
theorem forcedRun (h : RegionRunCore S C entry Fed) (st : S.State)
    (hprod : S.Producible st)
    (hphase : C.Phase 0 st) (hrim : RimClean S C.region entry st)
    (hfed : Fed st) :
    ∃ finish : S.State,
      S.PlacementRun st C.placements finish ∧ C.Phase (Fin.last N) finish ∧
        RimClean S C.region entry finish ∧ Fed finish := by
  obtain ⟨finish, hrun, hrest⟩ :=
    h.run_from N 0 (by simp) st hprod hphase hrim hfed
  exact ⟨finish, by simpa using hrun, hrest⟩

end RegionRunCore

namespace RegionForced

variable {S : System d Label} {N : ℕ} {C : RegionChronology S N}
  {entry exit : Geometry.Position d} {Fed : S.State → Prop}

/-! ### 3.1 The replay, through the run core -/

/-- A full contract contains the three clauses the replay needs. -/
theorem toRunCore (h : RegionForced S C entry exit Fed) :
    RegionRunCore S C entry Fed :=
  ⟨h.entry_not_mem, h.unique_inside, h.fed_preserved⟩

/-- **The next chronology cell really can attach.** -/
theorem step (h : RegionForced S C entry exit Fed) (i : Fin N) (st : S.State)
    (hphase : C.Phase i.castSucc st) (hrim : RimClean S C.region entry st)
    (hfed : Fed st) : S.CanAttach st (C.pos i) (C.tile i) :=
  h.toRunCore.step i st hphase hrim hfed

/-- **And taking it advances the phase, keeping the rim clean and the entry
fed.** -/
theorem step_phase (h : RegionForced S C entry exit Fed) (i : Fin N)
    (st : S.State) (hprod : S.Producible st) (hphase : C.Phase i.castSucc st)
    (hrim : RimClean S C.region entry st) (hfed : Fed st) :
    C.Phase i.succ
        (S.attachState st (C.pos i) (C.tile i) (h.step i st hphase hrim hfed)) ∧
      RimClean S C.region entry
        (S.attachState st (C.pos i) (C.tile i) (h.step i st hphase hrim hfed)) ∧
      Fed (S.attachState st (C.pos i) (C.tile i) (h.step i st hphase hrim hfed)) :=
  h.toRunCore.step_phase i st hprod hphase hrim hfed

/-- **The whole chronology runs, from phase zero.** -/
theorem forcedRun (h : RegionForced S C entry exit Fed) (st : S.State)
    (hprod : S.Producible st)
    (hphase : C.Phase 0 st) (hrim : RimClean S C.region entry st)
    (hfed : Fed st) :
    ∃ finish : S.State,
      S.PlacementRun st C.placements finish ∧ C.Phase (Fin.last N) finish ∧
        RimClean S C.region entry finish ∧ Fed finish :=
  h.toRunCore.forcedRun st hprod hphase hrim hfed


/-! ### 3.2 One arbitrary legal step -/

/-- **Every legal step from a phase state is either the forced inside one or an
outside one**, and both keep the invariant.  Inside steps other than the forced
one are excluded by the classifier; after the chronology is exhausted every
inside step is excluded by `done_inside`. -/
theorem phase_of_step (h : RegionForced S C entry exit Fed) {i : Fin (N + 1)}
    {st st' : S.State} (hprod : S.Producible st) (hphase : C.Phase i st)
    (hrim : RimClean S C.region entry st) (hfed : Fed st)
    (hstep : S.OneStep st st') :
    (C.Phase i st' ∨ ∃ j : Fin N, i = j.castSucc ∧ C.Phase j.succ st') ∧
      RimClean S C.region entry st' ∧ Fed st' := by
  rw [S.oneStep_iff_exists_canAttach] at hstep
  obtain ⟨p, t, hattach, rfl⟩ := hstep
  by_cases hp : p ∈ C.region
  · by_cases hlast : i.val < N
    · have hj : i = (⟨i.val, hlast⟩ : Fin N).castSucc := Fin.ext rfl
      have hphase' : C.Phase (⟨i.val, hlast⟩ : Fin N).castSucc st := hj ▸ hphase
      obtain ⟨hpp, htt⟩ :=
        (h.unique_inside ⟨i.val, hlast⟩ st hphase' hrim hfed p hp t).mp hattach
      subst hpp
      subst htt
      obtain ⟨h1, h2, h3⟩ :=
        h.step_phase ⟨i.val, hlast⟩ st hprod hphase' hrim hfed
      refine ⟨Or.inr ⟨⟨i.val, hlast⟩, hj, ?_⟩, ?_, ?_⟩
      · rwa [S.attachState_congr hattach (h.step _ st hphase' hrim hfed)]
      · rwa [S.attachState_congr hattach (h.step _ st hphase' hrim hfed)]
      · rwa [S.attachState_congr hattach (h.step _ st hphase' hrim hfed)]
    · have hi : i = Fin.last N := Fin.ext (by simp only [Fin.val_last]; omega)
      exact absurd hattach (h.done_inside st (hi ▸ hphase) hrim hfed p hp t)
  · have hpe : p ≠ entry := by
      intro hc
      exact h.fed_occupied st hfed (hc ▸ hattach.2.1)
    exact ⟨Or.inl (C.phase_outside hphase hattach hp),
      h.rim_preserved st hprod i hphase p t hattach hrim hp,
      h.fed_preserved st hprod p t hattach hfed hpe⟩

/-! ### 3.3 The invariant along a whole production -/

/-- Finite production only ever adds tiles. -/
theorem isSubconfiguration_of_finiteProduces {st st' : S.State}
    (hprod : S.FiniteProduces st st') :
    Configuration.IsSubconfiguration st.1 st'.1 := by
  change Relation.ReflTransGen S.OneStep st st' at hprod
  induction hprod with
  | refl => exact Configuration.isSubconfiguration_refl _
  | tail _ hstep ih => exact ih.trans (hstep.isSubconfiguration S)

/-- **The gadget invariant is preserved by arbitrary finite production.**  The
`ReflTransGen` induction of `phase_of_step`: the phase index may move, but a
phase, a clean rim and a fed entry are always still there. -/
theorem invariant_of_finiteProduces (h : RegionForced S C entry exit Fed)
    {st st' : S.State} (hproducible : S.Producible st)
    (hphase : ∃ i, C.Phase i st)
    (hrim : RimClean S C.region entry st) (hfed : Fed st)
    (hprod : S.FiniteProduces st st') :
    (∃ i', C.Phase i' st') ∧ RimClean S C.region entry st' ∧ Fed st' := by
  change Relation.ReflTransGen S.OneStep st st' at hprod
  induction hprod with
  | refl => exact ⟨hphase, hrim, hfed⟩
  | @tail middle finish hchain hstep ih =>
      obtain ⟨⟨i, hi⟩, hrim', hfed'⟩ := ih
      have hmid : S.Producible middle :=
        producible_finiteProduces hproducible hchain
      obtain ⟨hcase, hrim'', hfed''⟩ :=
        h.phase_of_step hmid hi hrim' hfed' hstep
      refine ⟨?_, hrim'', hfed''⟩
      rcases hcase with hstay | ⟨j, _, hadv⟩
      · exact ⟨i, hstay⟩
      · exact ⟨j.succ, hadv⟩

/-- **The phase index never decreases.**  Placed cells stay placed, and a later
phase would claim one of them vacant. -/
theorem phase_mono {i i' : Fin (N + 1)} {st st' : S.State}
    (hphase : C.Phase i st) (hphase' : C.Phase i' st')
    (hprod : S.FiniteProduces st st') : i.val ≤ i'.val := by
  by_contra hcon
  have hlt : i'.val < i.val := Nat.lt_of_not_le hcon
  have hbound : i'.val < N := lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp i.isLt)
  have hocc : st.1 (C.pos ⟨i'.val, hbound⟩) = some (C.tile ⟨i'.val, hbound⟩) :=
    hphase.1 ⟨i'.val, hbound⟩ hlt
  have hocc' : st'.1 (C.pos ⟨i'.val, hbound⟩) = some (C.tile ⟨i'.val, hbound⟩) :=
    isSubconfiguration_of_finiteProduces hprod _ _ hocc
  have hvac := hphase'.2 ⟨i'.val, hbound⟩ (le_refl _)
  rw [show st'.1 (C.pos ⟨i'.val, hbound⟩) = none from hvac] at hocc'
  simp at hocc'

/-! ## 4. Splitting and merging a rim -/

end RegionForced

/-- **The left half of a merged rim is clean.**  A vacant cell of the left
footprint sees, along each direction, either a cell outside both footprints —
covered by the merged rim — or a cell of the right footprint.  The latter are
killed by `hback`, except the one face the composite cannot ask about: the
left gadget's own exit, which lies in the right footprint and which the left
gadget's last cell publishes into.  `hexit` is that face, and the two ways it
is discharged are `exit_dead_of_vacant` and `exit_dead_of_full` below. -/
theorem RimClean.of_union_left {S : System d Label}
    {r₁ r₂ : Finset (Geometry.Position d)}
    {entry exit₁ : Geometry.Position d} {st : S.State}
    (hback : ∀ p ∈ r₁, ∀ e : Geometry.Direction d, nbr p e ∈ r₂ →
      nbr p e ≠ exit₁ → ∀ t ∈ S.tileSet,
      contribution S.glue.interactionLaw st.1 p t e = 0)
    (hexit : ∀ p ∈ r₁, Configuration.Vacant st.1 p →
      ∀ e : Geometry.Direction d, nbr p e = exit₁ → ∀ t ∈ S.tileSet,
      contribution S.glue.interactionLaw st.1 p t e = 0)
    (hr : RimClean S (r₁ ∪ r₂) entry st) : RimClean S r₁ entry st := by
  intro p hp hvac e hout hentry t ht
  by_cases hx : nbr p e = exit₁
  · exact hexit p hp hvac e hx t ht
  · by_cases hmem : nbr p e ∈ r₂
    · exact hback p hp e hmem hx t ht
    · exact hr p (Finset.mem_union_left _ hp) hvac e
        (fun hc => (Finset.mem_union.mp hc).elim hout hmem) hentry t ht

/-- **The exit face is dead while the exit cell is vacant.**  This is how the
composite discharges `of_union_left` below the seam: the left gadget's exit is
the right gadget's own first cell, so it is vacant at the right gadget's phase
zero. -/
theorem RimClean.exit_dead_of_vacant {S : System d Label}
    {r₁ : Finset (Geometry.Position d)} {exit₁ : Geometry.Position d}
    {st : S.State} (hvac : Configuration.Vacant st.1 exit₁) :
    ∀ p ∈ r₁, Configuration.Vacant st.1 p → ∀ e : Geometry.Direction d,
      nbr p e = exit₁ → ∀ t ∈ S.tileSet,
      contribution S.glue.interactionLaw st.1 p t e = 0 :=
  fun _ _ _ _ he _ _ => contribution_of_vacant_nbr (he ▸ hvac)

/-- **And it is dead when the left footprint has no vacant cell at all.**  This
is how the composite discharges `of_union_left` above the seam: once the first
chronology is exhausted every cell of a covered footprint is occupied, so the
rim asks nothing. -/
theorem RimClean.of_full {S : System d Label} {N : ℕ}
    {C : RegionChronology S N} {entry : Geometry.Position d} {st : S.State}
    (hcovered : ∀ p ∈ C.region, ∃ j : Fin N, C.pos j = p)
    (hphase : C.Phase (Fin.last N) st) : RimClean S C.region entry st := by
  intro p hp hvac e _ _ t _
  obtain ⟨j, hj⟩ := hcovered p hp
  have hv : st.1 p = none := hvac
  rw [← hj, hphase.1 j j.isLt] at hv
  exact absurd hv (by simp)

/-- **The right half of a merged rim is clean**, given that the left half bonds
into it only at the seam cell and that the left entry is not adjacent to it. -/
theorem RimClean.of_union_right {S : System d Label}
    {r₁ r₂ : Finset (Geometry.Position d)}
    {entry₁ entry₂ : Geometry.Position d} {st : S.State}
    (hfwd : ∀ p ∈ r₂, ∀ e : Geometry.Direction d, nbr p e ∈ r₁ →
      nbr p e ≠ entry₂ → ∀ t ∈ S.tileSet,
      contribution S.glue.interactionLaw st.1 p t e = 0)
    (hfar : ∀ p ∈ r₂, ∀ e : Geometry.Direction d, nbr p e ≠ entry₁)
    (hr : RimClean S (r₁ ∪ r₂) entry₁ st) :
    RimClean S r₂ entry₂ st := by
  intro p hp hvac e hout hentry t ht
  by_cases hmem : nbr p e ∈ r₁
  · exact hfwd p hp e hmem hentry t ht
  · exact hr p (Finset.mem_union_right _ hp) hvac e
      (fun hc => (Finset.mem_union.mp hc).elim hmem hout) (hfar p hp e) t ht

/-- **Two clean rims merge**, provided the second gadget's entry cell lies in
the first gadget's footprint — which is what "the seam is the first gadget's
last cell" gives.  Without it a face pointing at the seam from inside the
second region would be uncovered.  Nothing about the exits is needed any
more: the merged predicate names no exit. -/
theorem RimClean.union {S : System d Label}
    {r₁ r₂ : Finset (Geometry.Position d)}
    {entry₁ entry₂ : Geometry.Position d} {st : S.State}
    (hseam : entry₂ ∈ r₁)
    (h₁ : RimClean S r₁ entry₁ st) (h₂ : RimClean S r₂ entry₂ st) :
    RimClean S (r₁ ∪ r₂) entry₁ st := by
  intro p hp hvac e hout hentry t ht
  rcases Finset.mem_union.mp hp with hp₁ | hp₂
  · exact h₁ p hp₁ hvac e (fun hc => hout (Finset.mem_union_left _ hc)) hentry t ht
  · refine h₂ p hp₂ hvac e (fun hc => hout (Finset.mem_union_right _ hc)) ?_ t ht
    intro hc
    exact hout (Finset.mem_union_left _ (by rw [hc]; exact hseam))

/-- **A region whose cells are all vacant and whose entry is vacant is
inert.**  Every face of a footprint cell then looks either at another vacant
footprint cell, or at the vacant entry, or is killed by the rim, so no
placement anywhere in the footprint reaches the temperature.  This is what a
layout discharges `Gadget.Step.dormant` with. -/
theorem not_canAttach_of_rim {S : System d Label} {N : ℕ}
    {C : RegionChronology S N} {entry : Geometry.Position d} {st : S.State}
    (hcovered : ∀ p ∈ C.region, ∃ j : Fin N, C.pos j = p)
    (hphase : C.Phase 0 st) (hrim : RimClean S C.region entry st)
    (hentry : Configuration.Vacant st.1 entry) :
    ∀ p ∈ C.region, ∀ t, ¬S.CanAttach st p t := by
  intro p hp t hatt
  have hzero : attachmentStrength S.glue.interactionLaw st.1 p t = 0 := by
    unfold attachmentStrength
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases hin : nbr p e ∈ C.region
    · obtain ⟨j, hj⟩ := hcovered _ hin
      exact contribution_of_vacant_nbr (hj ▸ hphase.2 j (by simp))
    · by_cases hent : nbr p e = entry
      · exact contribution_of_vacant_nbr (hent ▸ hentry)
      · exact hrim p hp hatt.2.1 e hin hent t hatt.1
  have hstr := hatt.2.2
  rw [hzero] at hstr
  exact absurd hstr (Nat.not_le.mpr S.temperature_pos)

/-! ## 5. Concatenating two chronologies -/

namespace RegionChronology

variable {S : System d Label} {N₁ N₂ : ℕ}

/-- **Two gadgets laid end to end.**  The footprint is the union, the
chronology is the concatenation, and injectivity of the concatenation is
exactly the disjointness of the two footprints. -/
def append (C₁ : RegionChronology S N₁) (C₂ : RegionChronology S N₂)
    (hdisj : Disjoint C₁.region C₂.region) : RegionChronology S (N₁ + N₂) where
  region := C₁.region ∪ C₂.region
  pos := Fin.append C₁.pos C₂.pos
  tile := Fin.append C₁.tile C₂.tile
  pos_mem := by
    intro i
    induction i using Fin.addCases with
    | left j =>
        rw [Fin.append_left]
        exact Finset.mem_union_left _ (C₁.pos_mem j)
    | right j =>
        rw [Fin.append_right]
        exact Finset.mem_union_right _ (C₂.pos_mem j)
  pos_injective := by
    have hcross : ∀ (j : Fin N₁) (j' : Fin N₂), C₁.pos j ≠ C₂.pos j' := by
      intro j j' hc
      exact Finset.disjoint_left.mp hdisj (C₁.pos_mem j)
        (by rw [hc]; exact C₂.pos_mem j')
    intro i i' hii
    induction i using Fin.addCases with
    | left j =>
        induction i' using Fin.addCases with
        | left j' =>
            rw [Fin.append_left, Fin.append_left] at hii
            exact congrArg _ (C₁.pos_injective hii)
        | right j' =>
            rw [Fin.append_left, Fin.append_right] at hii
            exact absurd hii (hcross j j')
    | right j =>
        induction i' using Fin.addCases with
        | left j' =>
            rw [Fin.append_right, Fin.append_left] at hii
            exact absurd hii.symm (hcross j' j)
        | right j' =>
            rw [Fin.append_right, Fin.append_right] at hii
            exact congrArg _ (C₂.pos_injective hii)

@[simp]
theorem append_region (C₁ : RegionChronology S N₁) (C₂ : RegionChronology S N₂)
    (hdisj : Disjoint C₁.region C₂.region) :
    (C₁.append C₂ hdisj).region = C₁.region ∪ C₂.region := rfl

@[simp]
theorem append_pos_left (C₁ : RegionChronology S N₁)
    (C₂ : RegionChronology S N₂) (hdisj : Disjoint C₁.region C₂.region)
    (j : Fin N₁) : (C₁.append C₂ hdisj).pos (Fin.castAdd N₂ j) = C₁.pos j :=
  Fin.append_left _ _ _

@[simp]
theorem append_pos_right (C₁ : RegionChronology S N₁)
    (C₂ : RegionChronology S N₂) (hdisj : Disjoint C₁.region C₂.region)
    (j : Fin N₂) : (C₁.append C₂ hdisj).pos (Fin.natAdd N₁ j) = C₂.pos j :=
  Fin.append_right _ _ _

@[simp]
theorem append_tile_left (C₁ : RegionChronology S N₁)
    (C₂ : RegionChronology S N₂) (hdisj : Disjoint C₁.region C₂.region)
    (j : Fin N₁) : (C₁.append C₂ hdisj).tile (Fin.castAdd N₂ j) = C₁.tile j :=
  Fin.append_left _ _ _

@[simp]
theorem append_tile_right (C₁ : RegionChronology S N₁)
    (C₂ : RegionChronology S N₂) (hdisj : Disjoint C₁.region C₂.region)
    (j : Fin N₂) : (C₁.append C₂ hdisj).tile (Fin.natAdd N₁ j) = C₂.tile j :=
  Fin.append_right _ _ _

/-- **A phase of the concatenation below the seam** is a phase of the first
gadget with the second still untouched. -/
theorem append_phase_left (C₁ : RegionChronology S N₁)
    (C₂ : RegionChronology S N₂) (hdisj : Disjoint C₁.region C₂.region)
    {K : Fin (N₁ + N₂ + 1)} {i : Fin (N₁ + 1)} (hi : i.val = K.val)
    {st : S.State} (h : (C₁.append C₂ hdisj).Phase K st) :
    C₁.Phase i st ∧ C₂.Phase 0 st := by
  refine ⟨⟨fun j hj => ?_, fun j hj => ?_⟩, ⟨fun j hj => absurd hj (by simp), ?_⟩⟩
  · simpa using h.1 (Fin.castAdd N₂ j) (show j.val < K.val by omega)
  · simpa using h.2 (Fin.castAdd N₂ j) (show K.val ≤ j.val by omega)
  · intro j _
    have hK : K.val ≤ N₁ := by omega
    simpa using h.2 (Fin.natAdd N₁ j) (show K.val ≤ N₁ + j.val by omega)

/-- **A phase of the concatenation at or above the seam** has the first gadget
finished and the second at the residual phase. -/
theorem append_phase_right (C₁ : RegionChronology S N₁)
    (C₂ : RegionChronology S N₂) (hdisj : Disjoint C₁.region C₂.region)
    {K : Fin (N₁ + N₂ + 1)} {i : Fin (N₂ + 1)} (hK : N₁ ≤ K.val)
    (hi : N₁ + i.val = K.val) {st : S.State}
    (h : (C₁.append C₂ hdisj).Phase K st) :
    C₁.Phase (Fin.last N₁) st ∧ C₂.Phase i st := by
  refine ⟨⟨fun j hj => ?_, fun j hj => absurd j.isLt (by simp at hj; omega)⟩,
    ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
  · simpa using h.1 (Fin.castAdd N₂ j) (show j.val < K.val by omega)
  · simpa using h.1 (Fin.natAdd N₁ j) (show N₁ + j.val < K.val by omega)
  · simpa using h.2 (Fin.natAdd N₁ j) (show K.val ≤ N₁ + j.val by omega)

/-- **A covered footprint stays covered under concatenation.** -/
theorem append_covered (C₁ : RegionChronology S N₁) (C₂ : RegionChronology S N₂)
    (hdisj : Disjoint C₁.region C₂.region)
    (h₁ : ∀ p ∈ C₁.region, ∃ j : Fin N₁, C₁.pos j = p)
    (h₂ : ∀ p ∈ C₂.region, ∃ j : Fin N₂, C₂.pos j = p) :
    ∀ p ∈ (C₁.append C₂ hdisj).region,
      ∃ j : Fin (N₁ + N₂), (C₁.append C₂ hdisj).pos j = p := by
  intro p hp
  rw [append_region] at hp
  rcases Finset.mem_union.mp hp with hp' | hp'
  · obtain ⟨j, hj⟩ := h₁ p hp'
    exact ⟨Fin.castAdd N₂ j, by rw [append_pos_left]; exact hj⟩
  · obtain ⟨j, hj⟩ := h₂ p hp'
    exact ⟨Fin.natAdd N₁ j, by rw [append_pos_right]; exact hj⟩

end RegionChronology

namespace RegionForced

variable {S : System d Label}

/-! ## 6. Sequential composition -/

/-- **Two gadgets in series are one gadget.**

The seam hypotheses are the ones a layout has to check anyway: the footprints
are disjoint, the second gadget's entry is the first gadget's own last cell
(`hseam`, in the weak form "it lies in the first footprint"), the first
gadget's exit is one of the second gadget's chronology cells (`hexitCell` — in
practice its *first*, the cell the hand-off fills), the first footprint is
covered by its own chronology (`hcovered₁`), and the first entry is neither
inside nor adjacent to the second footprint.

`hback` and `hfwd` are the glue facts that the seam is the only interface:
nothing in the second footprint ever bonds back into the first — except across
the hand-off face itself, which is exempted exactly as `hfwd` exempts the seam
cell — and nothing in the first bonds into the second except at the seam cell.
`hfed₂` says finishing the first gadget feeds the second, and `hdormant` says
the second gadget cannot start before the first has finished.  All of them are
discharged per instance. -/
theorem seq {N₁ N₂ : ℕ} {C₁ : RegionChronology S N₁} {C₂ : RegionChronology S N₂}
    {entry₁ exit₁ entry₂ exit₂ : Geometry.Position d}
    {Fed₁ Fed₂ : S.State → Prop}
    (h₁ : RegionForced S C₁ entry₁ exit₁ Fed₁)
    (h₂ : RegionForced S C₂ entry₂ exit₂ Fed₂)
    (hdisj : Disjoint C₁.region C₂.region)
    (hseam : entry₂ ∈ C₁.region) (hexitCell : ∃ j : Fin N₂, C₂.pos j = exit₁)
    (hcovered₁ : ∀ p ∈ C₁.region, ∃ j : Fin N₁, C₁.pos j = p)
    (hentryMem : entry₁ ∉ C₂.region)
    (hentryFar : ∀ p ∈ C₂.region, ∀ e : Geometry.Direction d, nbr p e ≠ entry₁)
    (hback : ∀ st : S.State, ∀ p ∈ C₁.region, ∀ e : Geometry.Direction d,
      nbr p e ∈ C₂.region → nbr p e ≠ exit₁ → ∀ t ∈ S.tileSet,
      contribution S.glue.interactionLaw st.1 p t e = 0)
    (hfwd : ∀ st : S.State, ∀ p ∈ C₂.region, ∀ e : Geometry.Direction d,
      nbr p e ∈ C₁.region → nbr p e ≠ entry₂ → ∀ t ∈ S.tileSet,
      contribution S.glue.interactionLaw st.1 p t e = 0)
    (hfed₂ : ∀ st : S.State, C₁.Phase (Fin.last N₁) st → Fed₂ st)
    (hdormant : ∀ (j : Fin N₁) (st : S.State), C₁.Phase j.castSucc st →
      RimClean S C₂.region entry₂ st → C₂.Phase 0 st →
      ∀ p ∈ C₂.region, ∀ t, ¬S.CanAttach st p t) :
    RegionForced S (C₁.append C₂ hdisj) entry₁ exit₂ Fed₁ := by
  have hexitMem : exit₁ ∈ C₂.region := by
    obtain ⟨j, hj⟩ := hexitCell
    exact hj ▸ C₂.pos_mem j
  have hvac0 : ∀ st : S.State, C₂.Phase 0 st → Configuration.Vacant st.1 exit₁ := by
    intro st hph
    obtain ⟨j, hj⟩ := hexitCell
    exact hj ▸ hph.2 j (by simp)
  have hleft0 : ∀ st : S.State, C₂.Phase 0 st →
      RimClean S (C₁.region ∪ C₂.region) entry₁ st →
      RimClean S C₁.region entry₁ st :=
    fun st hph hr =>
      RimClean.of_union_left (hback st)
        (RimClean.exit_dead_of_vacant (hvac0 st hph)) hr
  have hleft1 : ∀ st : S.State, C₁.Phase (Fin.last N₁) st →
      RimClean S C₁.region entry₁ st :=
    fun st hph => RimClean.of_full hcovered₁ hph
  have hright : ∀ st : S.State,
      RimClean S (C₁.region ∪ C₂.region) entry₁ st →
      RimClean S C₂.region entry₂ st :=
    fun st hr => RimClean.of_union_right (hfwd st) hentryFar hr
  refine ⟨?_, h₁.fed_occupied, ?_, ?_, ?_, ?_, h₁.fed_preserved⟩
  · rw [RegionChronology.append_region]
    exact fun hc => (Finset.mem_union.mp hc).elim h₁.entry_not_mem hentryMem
  · intro I
    induction I using Fin.addCases with
    | left j =>
        intro st hphase hrim hfed p hp t
        obtain ⟨hp₁, hp₂⟩ :=
          RegionChronology.append_phase_left C₁ C₂ hdisj (i := j.castSucc) rfl hphase
        have hr₁ := hleft0 st hp₂ hrim
        have hr₂ := hright st hrim
        simp only [RegionChronology.append_pos_left,
          RegionChronology.append_tile_left]
        rcases Finset.mem_union.mp hp with hp' | hp'
        · exact h₁.unique_inside j st hp₁ hr₁ hfed p hp' t
        · constructor
          · intro ha
            exact absurd ha (hdormant j st hp₁ hr₂ hp₂ p hp' t)
          · rintro ⟨rfl, -⟩
            exact absurd hp' (Finset.disjoint_left.mp hdisj (C₁.pos_mem j))
    | right k =>
        intro st hphase hrim hfed p hp t
        obtain ⟨hp₁, hp₂⟩ :=
          RegionChronology.append_phase_right C₁ C₂ hdisj (i := k.castSucc)
            (by simp) rfl hphase
        have hr₁ := hleft1 st hp₁
        have hr₂ := hright st hrim
        simp only [RegionChronology.append_pos_right,
          RegionChronology.append_tile_right]
        rcases Finset.mem_union.mp hp with hp' | hp'
        · constructor
          · intro ha
            exact absurd ha (h₁.done_inside st hp₁ hr₁ hfed p hp' t)
          · rintro ⟨rfl, -⟩
            exact absurd (C₂.pos_mem k)
              (Finset.disjoint_left.mp hdisj hp')
        · exact h₂.unique_inside k st hp₂ hr₂ (hfed₂ st hp₁) p hp' t
  · intro st hphase hrim hfed p hp t
    obtain ⟨hp₁, hp₂⟩ :=
      RegionChronology.append_phase_right C₁ C₂ hdisj (i := Fin.last N₂)
        (by simp) (by simp) hphase
    have hr₁ := hleft1 st hp₁
    have hr₂ := hright st hrim
    rcases Finset.mem_union.mp hp with hp' | hp'
    · exact h₁.done_inside st hp₁ hr₁ hfed p hp' t
    · exact h₂.done_inside st hp₂ hr₂ (hfed₂ st hp₁) p hp' t
  · intro I
    induction I using Fin.addCases with
    | left j =>
        intro st hprod h hphase hfed p hp hexit t
        have hp' : p ∉ C₁.region ∧ p ∉ C₂.region := by
          rw [RegionChronology.append_region] at hp
          exact ⟨fun hc => hp (Finset.mem_union_left _ hc),
            fun hc => hp (Finset.mem_union_right _ hc)⟩
        obtain ⟨hp₁, -⟩ :=
          RegionChronology.append_phase_left C₁ C₂ hdisj (i := j.castSucc) rfl hphase
        revert h
        simp only [RegionChronology.append_pos_left,
          RegionChronology.append_tile_left]
        intro h
        exact h₁.outside_frozen j st hprod h hp₁ hfed p hp'.1
          (fun hc => hp'.2 (hc ▸ hexitMem)) t
    | right k =>
        intro st hprod h hphase hfed p hp hexit t
        have hp' : p ∉ C₂.region := by
          rw [RegionChronology.append_region] at hp
          exact fun hc => hp (Finset.mem_union_right _ hc)
        obtain ⟨hp₁, hp₂⟩ :=
          RegionChronology.append_phase_right C₁ C₂ hdisj (i := k.castSucc)
            (by simp) rfl hphase
        revert h
        simp only [RegionChronology.append_pos_right,
          RegionChronology.append_tile_right]
        intro h
        exact h₂.outside_frozen k st hprod h hp₂ (hfed₂ st hp₁) p hp' hexit t
  · intro st hprod K hphase p t h hrim hp
    rw [RegionChronology.append_region] at hp
    rw [RegionChronology.append_region] at hrim ⊢
    have hp₁ : p ∉ C₁.region := fun hc => hp (Finset.mem_union_left _ hc)
    have hp₂ : p ∉ C₂.region := fun hc => hp (Finset.mem_union_right _ hc)
    rcases Nat.lt_or_ge K.val N₁ with hK | hK
    · have hle : K.val < N₁ + 1 := by omega
      obtain ⟨hq₁, hq₂⟩ :=
        RegionChronology.append_phase_left C₁ C₂ hdisj
          (i := (⟨K.val, hle⟩ : Fin (N₁ + 1))) rfl hphase
      exact RimClean.union hseam
        (h₁.rim_preserved st hprod _ hq₁ p t h (hleft0 st hq₂ hrim) hp₁)
        (h₂.rim_preserved st hprod 0 hq₂ p t h (hright st hrim) hp₂)
    · have hlt : K.val - N₁ < N₂ + 1 := by omega
      obtain ⟨hq₁, hq₂⟩ :=
        RegionChronology.append_phase_right C₁ C₂ hdisj
          (i := (⟨K.val - N₁, hlt⟩ : Fin (N₂ + 1))) hK (by simp; omega) hphase
      exact RimClean.union hseam
        (h₁.rim_preserved st hprod (Fin.last N₁) hq₁ p t h (hleft1 st hq₁) hp₁)
        (h₂.rim_preserved st hprod _ hq₂ p t h (hright st hrim) hp₂)

/-! ## 7. Rows -/

end RegionForced

/-- **One link of a row**: a chronology together with the interface it
advertises.  Packaging the four interface data as one record is what lets a row
be a `List`, since consecutive links have different chronology lengths. -/
structure Gadget (S : System d Label) where
  /-- How many cells the link places. -/
  size : ℕ
  /-- The link's chronology and footprint. -/
  chronology : RegionChronology S size
  /-- The cell that feeds the link, from outside its footprint. -/
  entry : Geometry.Position d
  /-- The one cell outside the footprint that the link may change. -/
  exit : Geometry.Position d
  /-- What it means for the entry cell to be fed. -/
  Fed : S.State → Prop

namespace Gadget

variable {S : System d Label}

/-- The link satisfies the gadget contract. -/
def Forced (G : Gadget S) : Prop :=
  RegionForced S G.chronology G.entry G.exit G.Fed

/-- **The seam conditions between one link and the next**, exactly the
hypotheses `RegionForced.seq` consumes, bundled so that a row can carry one per
link. -/
structure Step (A B : Gadget S) : Prop where
  /-- The two footprints do not overlap. -/
  disj : Disjoint A.chronology.region B.chronology.region
  /-- The next link is fed from a cell of this one. -/
  seam : B.entry ∈ A.chronology.region
  /-- This link's exit is one of the next link's chronology cells — in
  practice its first, the cell the hand-off fills. -/
  exitCell : ∃ j : Fin B.size, B.chronology.pos j = A.exit
  /-- This link's footprint is covered by its own chronology. -/
  covered : ∀ p ∈ A.chronology.region, ∃ j : Fin A.size, A.chronology.pos j = p
  /-- This link's own entry is outside the next footprint … -/
  entryMem : A.entry ∉ B.chronology.region
  /-- … and not adjacent to it. -/
  entryFar : ∀ p ∈ B.chronology.region, ∀ e : Geometry.Direction d,
    nbr p e ≠ A.entry
  /-- The next link never bonds back into this one, **except across the
  hand-off face** — dual to `fwd`'s exemption at the seam cell, and forced:
  the seam bond is live in both directions, so an unexempted `back` and a live
  seam are contradictory. -/
  back : ∀ st : S.State, ∀ p ∈ A.chronology.region,
    ∀ e : Geometry.Direction d, nbr p e ∈ B.chronology.region →
    nbr p e ≠ A.exit →
    ∀ t ∈ S.tileSet, contribution S.glue.interactionLaw st.1 p t e = 0
  /-- This link bonds into the next one only at the seam cell. -/
  fwd : ∀ st : S.State, ∀ p ∈ B.chronology.region,
    ∀ e : Geometry.Direction d, nbr p e ∈ A.chronology.region →
    nbr p e ≠ B.entry → ∀ t ∈ S.tileSet,
    contribution S.glue.interactionLaw st.1 p t e = 0
  /-- Finishing this link feeds the next. -/
  fed : ∀ st : S.State, A.chronology.Phase (Fin.last A.size) st → B.Fed st
  /-- And the next link cannot start before this one has finished. -/
  dormant : ∀ (j : Fin A.size) (st : S.State),
    A.chronology.Phase j.castSucc st →
    RimClean S B.chronology.region B.entry st →
    B.chronology.Phase 0 st →
    ∀ p ∈ B.chronology.region, ∀ t, ¬S.CanAttach st p t

/-- Two links welded into one, with the outer interface of the pair. -/
def seq (A B : Gadget S) (h : Step A B) : Gadget S where
  size := A.size + B.size
  chronology := A.chronology.append B.chronology h.disj
  entry := A.entry
  exit := B.exit
  Fed := A.Fed

end Gadget

/-- **A row**: a list of links folded left to right, each welded to the
accumulated prefix.  The seam conditions are carried one per link, which is the
form a layout supplies them in. -/
inductive Row (S : System d Label) :
    Gadget S → List (Gadget S) → Gadget S → Prop
  | nil (A : Gadget S) : Row S A [] A
  | cons {A B : Gadget S} {rest : List (Gadget S)} {R : Gadget S}
      (h : Gadget.Step A B) (tail : Row S (A.seq B h) rest R) :
      Row S A (B :: rest) R

namespace RegionForced

variable {S : System d Label}

/-- **A row of gadgets is a gadget.**  The arbitrary-width induction, done once:
if every link satisfies the contract and consecutive links are seamed, the fold
satisfies the contract with the first link's entry, the last link's exit and the
first link's feeding condition. -/
theorem row {A R : Gadget S} {l : List (Gadget S)} (hrow : Row S A l R) :
    A.Forced → (∀ B ∈ l, B.Forced) → R.Forced := by
  induction hrow with
  | nil A => exact fun hA _ => hA
  | @cons A B rest R h tail ih =>
      intro hA hl
      refine ih ?_ fun G hG => hl G (List.mem_cons_of_mem _ hG)
      exact seq hA (hl B (by simp)) h.disj h.seam h.exitCell h.covered
        h.entryMem h.entryFar h.back h.fwd h.fed h.dormant

/-- **A row extends on the right.**  Welding one more link to the accumulated
gadget of a row lengthens the row; this is the form an arbitrary-width
induction supplies its links in. -/
theorem Row.snoc {S : System d Label} {A B R : Gadget S} {l : List (Gadget S)}
    (hrow : Row S A l R) (h : Gadget.Step R B) :
    Row S A (l ++ [B]) (R.seq B h) := by
  induction hrow with
  | nil A => exact Row.cons h (Row.nil _)
  | @cons A B' rest R h' _ ih => exact Row.cons h' (ih h)

#print axioms row
#print axioms Row.snoc
#print axioms RimClean.of_union_left
#print axioms RimClean.of_union_right
#print axioms RimClean.union
#print axioms RimClean.of_full
#print axioms not_canAttach_of_rim
#print axioms RegionChronology.append_covered

#print axioms producible_oneStep
#print axioms producible_finiteProduces
#print axioms producible_attachState
#print axioms step
#print axioms phase_of_step
#print axioms invariant_of_finiteProduces
#print axioms phase_mono
#print axioms forcedRun
#print axioms toRunCore
#print axioms RegionRunCore.step
#print axioms RegionRunCore.step_phase
#print axioms RegionRunCore.run_from
#print axioms RegionRunCore.forcedRun
#print axioms seq

end RegionForced
end ATAM
end Tile
