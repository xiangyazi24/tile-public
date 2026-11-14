/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Movies.SeededGeneral

/-!
# Corollary 3.4 for finite and infinite assembly sequences

Meunier, Patitz, Summers, Theyssier, Winslow, Woods, *Intrinsic universality
in tile self-assembly requires cooperation* (long edition, p. 17):

> Corollary 3.4. The statement of Lemma 3.3 holds if the window movies
> `M_{α,w}` and `M_{β,w'}` are replaced by their bond-forming submovies
> `B(M_{α,w})` and `B(M_{β,w'})`.

and, just before it,

> we define a restricted form of window movie, called a bond-forming
> submovie, which consists of only those steps of the window movie that place
> glues that eventually form positive-strength bonds in the assembly.

Lemma 3.3 quantifies over assembly sequences of lengths `l, m ∈ ℤ⁺ ∪ {∞}`.
`Splice.lean` proves the finite one-sided form
(`finiteBondWindowSplice_of_bondTrace`).  This module proves the corollary for
all four length combinations at once.

## Method

A `StagedHistory` presents an assembly history by finite stages: stage `n` is
a genuine finite placement run from the anchored seed, and each stage adds at
most one placement.  An omega run is staged by its placement prefixes; a
finite run is staged by `List.take` and stutters after its last placement.
The bond-forming submovie of a history is observed through its stage
prefixes, each filtered against the complete result (`bondPrefix`); two
possibly infinite submovies agree when they have the same finite prefixes
after the window translation (`PrefixAgree`).

The proof synchronizes the two histories at cofinal pairs of stages with
equal bond-movie prefixes (`syncPair`), joins consecutive pairs by the finite
scheduler `finiteSplice_from`, and takes the finite-or-strict-omega limit of
the resulting block chain (`FiniteBlockChain.exists_produces_limit`).  The
finite scheduler filters bonds against the *stage* results, while agreement
is stated against the *complete* results.  `bondTrace_eq_translate_of_later`
bridges the two: under seed-boundary clearance, a face is bonded at a stage
exactly when its mate event occurs in that stage's movie, and the mate event
of an eventually bonded face is itself eventually bonded, so it survives the
filter against the complete result.

As in the finite corollary, the seed-boundary clearance `SeedBondClear` is a
hypothesis: the bond-forming submovie records post-seed placements only.  Both
hybrids are stated in the natural frame of their seed-side source (the
printed second hybrid translates the seed; see
`docs/errata/window-movie-lemma.md`, E1).
-/

namespace Tile
namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## Bond filtering against a later assembly -/

/-- Eventual bonding of an event is monotone in the observed assembly. -/
theorem eventuallyBonded_mono (glue : GluePhysics Label)
    {small large : RawAssembly d (GluePort Label)}
    (hsub : Configuration.IsSubconfiguration small large)
    {event : Event d Label} (hbonded : EventuallyBonded glue small event) :
    EventuallyBonded glue large event := by
  rw [eventuallyBonded_iff] at hbonded ⊢
  refine ⟨hbonded.1.mono hsub, ?_⟩
  have hport := hbonded.2
  cases hsource : small event.source with
  | none => simp [hsource] at hport
  | some tile =>
      simp only [hsource] at hport
      rw [hsub event.source tile hsource]
      exact hport

/-- The bond filter of one batch, written without the local `let`. -/
theorem bondedBatch_eq (glue : GluePhysics Label)
    (final : RawAssembly d (GluePort Label)) (batch : Batch d Label) :
    bondedBatch glue final batch =
      if (bondedEvents glue final batch).isEmpty then none
      else some ⟨batch.position, bondedEvents glue final batch⟩ := rfl

/-- Filtering against a smaller assembly sees only events that also survive
filtering against a larger one. -/
theorem bondedEvents_eq_filter_of_mono (glue : GluePhysics Label)
    {small large : RawAssembly d (GluePort Label)}
    (hsub : Configuration.IsSubconfiguration small large)
    (batch : Batch d Label) :
    bondedEvents glue small batch =
      (bondedEvents glue large batch).filter (eventuallyBondedB glue small) := by
  unfold bondedEvents
  rw [List.filter_filter]
  apply List.filter_congr
  intro event _
  by_cases hsmall : eventuallyBondedB glue small event = true
  · have hlarge : eventuallyBondedB glue large event = true :=
      eventuallyBonded_mono glue hsub (event := event) hsmall
    simp [hsmall, hlarge]
  · simp [hsmall]

/-- Batch form of `bondedEvents_eq_filter_of_mono`. -/
theorem bondedBatch_bind_of_mono (glue : GluePhysics Label)
    {small large : RawAssembly d (GluePort Label)}
    (hsub : Configuration.IsSubconfiguration small large)
    (batch : Batch d Label) :
    (bondedBatch glue large batch).bind (bondedBatch glue small) =
      bondedBatch glue small batch := by
  have hevents := bondedEvents_eq_filter_of_mono glue hsub batch
  rw [bondedBatch_eq glue large]
  by_cases hlarge : (bondedEvents glue large batch).isEmpty = true
  · have hsmall : (bondedEvents glue small batch).isEmpty = true := by
      rw [hevents]
      rw [List.isEmpty_iff] at hlarge ⊢
      simp [hlarge]
    rw [if_pos hlarge, bondedBatch_eq glue small, if_pos hsmall]
    rfl
  · rw [if_neg hlarge]
    show bondedBatch glue small ⟨batch.position, bondedEvents glue large batch⟩ =
      bondedBatch glue small batch
    rw [bondedBatch_eq glue small, bondedBatch_eq glue small]
    have hinner : bondedEvents glue small
        ⟨batch.position, bondedEvents glue large batch⟩ =
          bondedEvents glue small batch := by
      rw [hevents]
      rfl
    simp only [hinner]

/-- Filtering first against a later assembly and then against an earlier one
is the same as filtering against the earlier one. -/
theorem bondTrace_bondTrace_of_mono (glue : GluePhysics Label)
    {small large : RawAssembly d (GluePort Label)}
    (hsub : Configuration.IsSubconfiguration small large)
    (movie : List (Batch d Label)) :
    bondTrace glue small (bondTrace glue large movie) =
      bondTrace glue small movie := by
  unfold bondTrace
  rw [List.filterMap_filterMap]
  congr 1
  funext batch
  exact bondedBatch_bind_of_mono glue hsub batch

/-- An eventually bonded event of a movie survives in its bond trace. -/
theorem exists_mem_bondTrace_of_bonded (glue : GluePhysics Label)
    (final : RawAssembly d (GluePort Label)) {movie : List (Batch d Label)}
    {batch : Batch d Label} (hbatch : batch ∈ movie)
    {event : Event d Label} (hevent : event ∈ batch.events)
    (hbonded : EventuallyBonded glue final event) :
    ∃ filtered ∈ bondTrace glue final movie, event ∈ filtered.events := by
  have hmem : event ∈ bondedEvents glue final batch :=
    List.mem_filter.mpr ⟨hevent, hbonded⟩
  have hne : ¬ (bondedEvents glue final batch).isEmpty = true := by
    intro hempty
    rw [List.isEmpty_iff] at hempty
    rw [hempty] at hmem
    simp at hmem
  refine ⟨⟨batch.position, bondedEvents glue final batch⟩, ?_, hmem⟩
  unfold bondTrace
  rw [List.mem_filterMap]
  refine ⟨batch, hbatch, ?_⟩
  rw [bondedBatch_eq, if_neg hne]

/-- Every event of a bond trace comes from an eventually bonded event of the
unfiltered movie. -/
theorem exists_mem_of_mem_bondTrace (glue : GluePhysics Label)
    (final : RawAssembly d (GluePort Label)) {movie : List (Batch d Label)}
    {filtered : Batch d Label} (hfiltered : filtered ∈ bondTrace glue final movie)
    {event : Event d Label} (hevent : event ∈ filtered.events) :
    ∃ batch ∈ movie, event ∈ batch.events ∧
      EventuallyBonded glue final event := by
  unfold bondTrace at hfiltered
  rcases List.mem_filterMap.mp hfiltered with ⟨batch, hbatch, hsome⟩
  rw [bondedBatch_eq] at hsome
  by_cases hempty : (bondedEvents glue final batch).isEmpty = true
  · rw [if_pos hempty] at hsome
    cases hsome
  · rw [if_neg hempty] at hsome
    cases hsome
    have hmem := List.mem_filter.mp hevent
    exact ⟨batch, hbatch, hmem.1, hmem.2⟩

omit [DecidableEq Label] in
/-- The mate event of a generated event, read in a movie, witnesses that the
mate itself has a mate in that movie. -/
theorem hasMateEvent_of_mate (glue : GluePhysics Label)
    {movie : List (Batch d Label)} {batch : Batch d Label}
    (hbatch : batch ∈ movie) {event : Event d Label}
    (hevent : event ∈ batch.events) (hstrength : 0 < glue.strength event.label)
    {mate : Event d Label}
    (hsource : mate.source = event.face.neighbor)
    (hdirection : mate.direction = event.direction.opposite)
    (hlabel : mate.label = event.label) :
    HasMateEvent glue movie mate := by
  have hface : mate.face = event.face.mate := by
    apply Geometry.Face.ext
    · simp [Event.face, hsource]
    · simp [Event.face, hdirection, Geometry.Face.mate]
  refine ⟨by rw [hlabel]; exact hstrength, batch, hbatch, event, hevent,
    ?_, ?_, hlabel.symm⟩
  · rw [hface, Geometry.Face.mate_neighbor]
    rfl
  · rw [hdirection, Geometry.Direction.opposite_opposite]

/-- Under seed-boundary clearance, the movie-internal mate test is unchanged
when the movie is first filtered against any later assembly. -/
theorem hasMateEvent_bondTrace_iff (S : System d Label) {final : S.State}
    {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements final)
    (window : Geometry.Window d) (hclear : SeedBondClear S final window)
    {later : RawAssembly d (GluePort Label)}
    (hlater : Configuration.IsSubconfiguration final.1 later)
    {batch : Batch d Label} (hbatch : batch ∈ movieOf placements window)
    {event : Event d Label} (hevent : event ∈ batch.events) :
    HasMateEvent S.glue (bondTrace S.glue later (movieOf placements window))
        event ↔
      HasMateEvent S.glue (movieOf placements window) event := by
  constructor
  · rintro ⟨hstrength, filtered, hfiltered, mate, hmate, hsource, hdirection,
      hlabel⟩
    rcases exists_mem_of_mem_bondTrace S.glue later hfiltered hmate with
      ⟨original, horiginal, hmateOriginal, _⟩
    exact ⟨hstrength, original, horiginal, mate, hmateOriginal, hsource,
      hdirection, hlabel⟩
  · rintro ⟨hstrength, mateBatch, hmateBatch, mate, hmate, hsource,
      hdirection, hlabel⟩
    have hmateHas : HasMateEvent S.glue (movieOf placements window) mate :=
      hasMateEvent_of_mate S.glue hbatch hevent hstrength hsource hdirection
        hlabel
    have hmateBonded : EventuallyBonded S.glue final.1 mate :=
      (eventuallyBonded_iff_hasMateEvent S run window hclear hmateBatch
        hmate).mpr hmateHas
    rcases exists_mem_bondTrace_of_bonded S.glue later hmateBatch hmate
        (eventuallyBonded_mono S.glue hlater hmateBonded) with
      ⟨filtered, hfiltered, hmateFiltered⟩
    exact ⟨hstrength, filtered, hfiltered, mate, hmateFiltered, hsource,
      hdirection, hlabel⟩

/-- **Stage bond movies from complete bond movies.**  Two finite runs end at
stage results `leftFinal`, `rightFinal`, which lie below complete results
`leftLater`, `rightLater`.  If the bond movies of the runs, filtered against
the complete results, agree after translation, and so do the filtered movies
of two prefixes, then the movies of those prefixes also agree after filtering
against the stage results.  This is the step from the corollary's hypothesis
(bonds in the final assembly) to the finite scheduler's hypothesis (bonds in
the current stage). -/
theorem bondTrace_eq_translate_of_later (S : System d Label)
    {leftFinal rightFinal : S.State}
    {leftPlacements rightPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (leftWindow rightWindow : Geometry.Window d) (v : Geometry.Position d)
    (hclearLeft : SeedBondClear S leftFinal leftWindow)
    (hclearRight : SeedBondClear S rightFinal rightWindow)
    {leftLater rightLater : RawAssembly d (GluePort Label)}
    (hleftLater : Configuration.IsSubconfiguration leftFinal.1 leftLater)
    (hrightLater : Configuration.IsSubconfiguration rightFinal.1 rightLater)
    (hfull : bondTrace S.glue leftLater (movieOf leftPlacements leftWindow) =
      translate v
        (bondTrace S.glue rightLater (movieOf rightPlacements rightWindow)))
    {leftPrefix rightPrefix : List S.Placement}
    (hleftPrefix : leftPrefix <+: leftPlacements)
    (hrightPrefix : rightPrefix <+: rightPlacements)
    (hprefix : bondTrace S.glue leftLater (movieOf leftPrefix leftWindow) =
      translate v
        (bondTrace S.glue rightLater (movieOf rightPrefix rightWindow))) :
    bondTrace S.glue leftFinal.1 (movieOf leftPrefix leftWindow) =
      translate v
        (bondTrace S.glue rightFinal.1 (movieOf rightPrefix rightWindow)) := by
  have hleftMovie : movieOf leftPrefix leftWindow <+:
      movieOf leftPlacements leftWindow := hleftPrefix.filterMap _
  have hrightMovie : movieOf rightPrefix rightWindow <+:
      movieOf rightPlacements rightWindow := hrightPrefix.filterMap _
  rw [← bondTrace_bondTrace_of_mono S.glue hleftLater
      (movieOf leftPrefix leftWindow),
    ← bondTrace_bondTrace_of_mono S.glue hrightLater
      (movieOf rightPrefix rightWindow),
    hprefix]
  apply bondTrace_eq_translate_of_eventuallyBonded_iff
  intro batch hbatch event hevent
  rcases exists_mem_of_mem_bondTrace S.glue rightLater hbatch hevent with
    ⟨rightBatch, hrightBatch, hrightEvent, _⟩
  have hrightFull : rightBatch ∈ movieOf rightPlacements rightWindow :=
    hrightMovie.sublist.subset hrightBatch
  have hleftFiltered : batch.translate v ∈
      bondTrace S.glue leftLater (movieOf leftPrefix leftWindow) := by
    rw [hprefix]
    exact List.mem_map.mpr ⟨batch, hbatch, rfl⟩
  have hleftEventFiltered : event.translate v ∈ (batch.translate v).events := by
    rw [Batch.translate_events]
    exact List.mem_map.mpr ⟨event, hevent, rfl⟩
  rcases exists_mem_of_mem_bondTrace S.glue leftLater hleftFiltered
      hleftEventFiltered with ⟨leftBatch, hleftBatch, hleftEvent, _⟩
  have hleftFull : leftBatch ∈ movieOf leftPlacements leftWindow :=
    hleftMovie.sublist.subset hleftBatch
  calc
    EventuallyBonded S.glue leftFinal.1 (event.translate v) ↔
        HasMateEvent S.glue (movieOf leftPlacements leftWindow)
          (event.translate v) :=
      eventuallyBonded_iff_hasMateEvent S leftRun leftWindow hclearLeft
        hleftFull hleftEvent
    _ ↔ HasMateEvent S.glue
        (bondTrace S.glue leftLater (movieOf leftPlacements leftWindow))
          (event.translate v) :=
      (hasMateEvent_bondTrace_iff S leftRun leftWindow hclearLeft hleftLater
        hleftFull hleftEvent).symm
    _ ↔ HasMateEvent S.glue (translate v
        (bondTrace S.glue rightLater (movieOf rightPlacements rightWindow)))
          (event.translate v) := by rw [hfull]
    _ ↔ HasMateEvent S.glue
        (bondTrace S.glue rightLater (movieOf rightPlacements rightWindow))
          event :=
      hasMateEvent_translate_iff S.glue v _ event
    _ ↔ HasMateEvent S.glue (movieOf rightPlacements rightWindow) event :=
      hasMateEvent_bondTrace_iff S rightRun rightWindow hclearRight
        hrightLater hrightFull hrightEvent
    _ ↔ EventuallyBonded S.glue rightFinal.1 event :=
      (eventuallyBonded_iff_hasMateEvent S rightRun rightWindow hclearRight
        hrightFull hrightEvent).symm

/-! ## Append laws -/

theorem movieOf_append {S : System d Label} (first second : List S.Placement)
    (window : Geometry.Window d) :
    movieOf (first ++ second) window =
      movieOf first window ++ movieOf second window := by
  simp [movieOf, List.filterMap_append]

theorem bondTrace_append (glue : GluePhysics Label)
    (final : RawAssembly d (GluePort Label))
    (first second : List (Batch d Label)) :
    bondTrace glue final (first ++ second) =
      bondTrace glue final first ++ bondTrace glue final second := by
  simp [bondTrace, List.filterMap_append]

omit [DecidableEq Label] in
theorem translate_append (v : Geometry.Position d)
    (first second : List (Batch d Label)) :
    translate v (first ++ second) = translate v first ++ translate v second := by
  simp [translate, List.map_append]

/-! ## Prefix families -/

/-- A list-valued sequence that starts empty and grows by at most one entry
per step: the shape of the observed prefixes of a staged history. -/
structure StepFamily {α : Type*} (P : ℕ → List α) : Prop where
  zero : P 0 = []
  succ : ∀ n, ∃ next : Option α, P (n + 1) = P n ++ next.toList

namespace StepFamily

variable {α : Type*} {P : ℕ → List α}

theorem mono (hP : StepFamily P) {m n : ℕ} (h : m ≤ n) : P m <+: P n := by
  induction h with
  | refl => exact List.prefix_rfl
  | @step n _ ih =>
      obtain ⟨next, hnext⟩ := hP.succ n
      rw [hnext]
      exact ih.trans (List.prefix_append _ _)

/-- Every finite prefix of some stage is exactly some stage: a step adds at
most one entry, so no stage stops inside a step. -/
theorem exists_eq (hP : StepFamily P) {candidate : List α} {n : ℕ}
    (hn : candidate <+: P n) : ∃ m, P m = candidate := by
  induction n with
  | zero =>
      rw [hP.zero] at hn
      exact ⟨0, by rw [hP.zero]; exact (List.prefix_nil.mp hn).symm⟩
  | succ n ih =>
      obtain ⟨next, hnext⟩ := hP.succ n
      rw [hnext] at hn
      by_cases hlength : candidate.length ≤ (P n).length
      · exact ih ((List.isPrefix_append_of_length hlength).mp hn)
      · cases next with
        | none =>
            simp only [Option.toList_none, List.append_nil] at hn
            exact ih hn
        | some entry =>
            refine ⟨n + 1, ?_⟩
            rw [hnext]
            have hequal : candidate.length =
                (P n ++ (some entry).toList).length := by
              have hupper := hn.length_le
              simp only [Option.toList_some, List.length_append,
                List.length_singleton] at hupper ⊢
              omega
            exact (hn.eq_of_length hequal).symm

/-- A prefix that extends the current stage is reached at a later stage. -/
theorem exists_ge_eq (hP : StepFamily P) (current : ℕ)
    {candidate : List α} (hcurrent : P current <+: candidate)
    (hcandidate : ∃ n, candidate <+: P n) :
    ∃ later, current ≤ later ∧ P later = candidate := by
  obtain ⟨n, hn⟩ := hcandidate
  obtain ⟨witness, hwitness⟩ := hP.exists_eq hn
  rcases le_total current witness with hle | hle
  · exact ⟨witness, hle, hwitness⟩
  · have hback : candidate <+: P current := by
      rw [← hwitness]
      exact hP.mono hle
    have hlength : candidate.length = (P current).length :=
      Nat.le_antisymm hback.length_le hcurrent.length_le
    exact ⟨current, Nat.le_refl _, (hback.eq_of_length hlength).symm⟩

end StepFamily

/-- Two possibly infinite batched movies, observed through their finite
prefixes, agree after translating the left one by `v`. -/
def PrefixAgree (left right : ℕ → List (Batch d Label))
    (v : Geometry.Position d) : Prop :=
  ∀ candidate, (∃ n, candidate <+: left n) ↔
    (∃ n, translate v candidate <+: right n)

omit [DecidableEq Label] in
/-- Prefix agreement is symmetric after reversing the translation. -/
theorem PrefixAgree.symm {left right : ℕ → List (Batch d Label)}
    {v : Geometry.Position d} (hagree : PrefixAgree left right v) :
    PrefixAgree right left (-v) := by
  intro candidate
  have h := hagree (translate (-v) candidate)
  rw [translate_neg_left] at h
  exact h.symm

/-- A synchronized pair of stage indices. -/
def SyncPair (left right : ℕ → List (Batch d Label))
    (v : Geometry.Position d) : Type :=
  {p : ℕ × ℕ // right p.2 = translate v (left p.1)}

omit [DecidableEq Label] in
/-- From a synchronized pair, both histories advance by at least one stage to
a new synchronized pair.  Each search is finite because the target prefix is
already observed at some stage. -/
theorem exists_next_syncPair {left right : ℕ → List (Batch d Label)}
    {v : Geometry.Position d} (hleft : StepFamily left)
    (hright : StepFamily right) (hagree : PrefixAgree left right v)
    (p : SyncPair left right v) :
    ∃ q : SyncPair left right v,
      p.1.1 + 1 ≤ q.1.1 ∧ p.1.2 + 1 ≤ q.1.2 := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  obtain ⟨m, hjm, hm⟩ := hright.exists_ge_eq j
    (candidate := translate v (left (i + 1)))
    (by
      rw [hij]
      simpa [translate] using
        (hleft.mono (Nat.le_succ i)).map (Batch.translate v))
    ((hagree _).mp ⟨i + 1, List.prefix_rfl⟩)
  have hback : left (i + 1) = translate (-v) (right m) := by
    rw [hm, translate_neg]
  obtain ⟨k, hik, hk⟩ := hleft.exists_ge_eq (i + 1)
    (candidate := translate (-v) (right (m + 1)))
    (by
      rw [hback]
      simpa [translate] using
        (hright.mono (Nat.le_succ m)).map (Batch.translate (-v)))
    ((hagree _).mpr ⟨m + 1, by
      simpa only [translate_neg_left] using
        (List.prefix_rfl : right (m + 1) <+: right (m + 1))⟩)
  refine ⟨⟨(k, m + 1), ?_⟩, hik, Nat.succ_le_succ hjm⟩
  change right (m + 1) = translate v (left k)
  rw [hk, translate_neg_left]

/-- The productive synchronization schedule. -/
noncomputable def syncPairs {left right : ℕ → List (Batch d Label)}
    {v : Geometry.Position d} (hleft : StepFamily left)
    (hright : StepFamily right) (hagree : PrefixAgree left right v) :
    ℕ → SyncPair left right v
  | 0 => ⟨(0, 0), by
      change right 0 = translate v (left 0)
      rw [hleft.zero, hright.zero]
      rfl⟩
  | n + 1 => Classical.choose
      (exists_next_syncPair hleft hright hagree
        (syncPairs hleft hright hagree n))

omit [DecidableEq Label] in
theorem syncPairs_succ_lower {left right : ℕ → List (Batch d Label)}
    {v : Geometry.Position d} (hleft : StepFamily left)
    (hright : StepFamily right) (hagree : PrefixAgree left right v) (n : ℕ) :
    (syncPairs hleft hright hagree n).1.1 + 1 ≤
        (syncPairs hleft hright hagree (n + 1)).1.1 ∧
      (syncPairs hleft hright hagree n).1.2 + 1 ≤
        (syncPairs hleft hright hagree (n + 1)).1.2 :=
  Classical.choose_spec
    (exists_next_syncPair hleft hright hagree (syncPairs hleft hright hagree n))

omit [DecidableEq Label] in
theorem syncPairs_lower {left right : ℕ → List (Batch d Label)}
    {v : Geometry.Position d} (hleft : StepFamily left)
    (hright : StepFamily right) (hagree : PrefixAgree left right v) (n : ℕ) :
    n ≤ (syncPairs hleft hright hagree n).1.1 ∧
      n ≤ (syncPairs hleft hright hagree n).1.2 := by
  induction n with
  | zero => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | succ n ih =>
      have h := syncPairs_succ_lower hleft hright hagree n
      exact ⟨(Nat.succ_le_succ ih.1).trans h.1,
        (Nat.succ_le_succ ih.2).trans h.2⟩

/-! ## Staged histories -/

/-- An assembly history from the anchored seed, presented by finite stages.
Stage `n` is a genuine finite placement run, and each stage appends at most
one placement to the previous one. -/
structure StagedHistory (S : System d Label) where
  placements : ℕ → List S.Placement
  state : ℕ → S.State
  run : ∀ n, S.PlacementRun S.seedState (placements n) (state n)
  placements_zero : placements 0 = []
  placements_succ : ∀ n, ∃ next : Option S.Placement,
    placements (n + 1) = placements n ++ next.toList

namespace StagedHistory

variable {S : System d Label} (history : StagedHistory S)

theorem placements_stepFamily : StepFamily history.placements :=
  ⟨history.placements_zero, history.placements_succ⟩

/-- The placements between two stages form a genuine run between them. -/
theorem exists_segment {m n : ℕ} (h : m ≤ n) :
    ∃ segment : List S.Placement,
      history.placements n = history.placements m ++ segment ∧
        S.PlacementRun (history.state m) segment (history.state n) := by
  obtain ⟨segment, hsegment⟩ := history.placements_stepFamily.mono h
  have hrun := history.run n
  rw [← hsegment] at hrun
  obtain ⟨middle, hfirst, hsecond⟩ :=
    System.PlacementRun.splitAppend S _ _ hrun
  have hmiddle : middle = history.state m :=
    System.PlacementRun.final_unique S hfirst (history.run m)
  subst hmiddle
  exact ⟨segment, hsegment.symm, hsecond⟩

theorem state_mono {m n : ℕ} (h : m ≤ n) :
    Configuration.IsSubconfiguration (history.state m).1
      (history.state n).1 := by
  obtain ⟨_, _, hrun⟩ := history.exists_segment h
  exact hrun.isSubconfiguration S

theorem seed_le_state (n : ℕ) :
    Configuration.IsSubconfiguration S.seed (history.state n).1 :=
  (history.run n).isSubconfiguration S

theorem state_zero : history.state 0 = S.seedState := by
  have hrun := history.run 0
  rw [history.placements_zero] at hrun
  exact (System.PlacementRun.final_unique S (System.PlacementRun.nil _)
    hrun).symm

/-- The stage results as an irreversible configuration chain. -/
def toOmegaChain : Configuration.OmegaChain (Geometry.Position d)
    (TileType d (GluePort Label)) where
  state n := (history.state n).1
  mono_succ n := history.state_mono (Nat.le_succ n)

/-- The result of the history: the pointwise union of its stages. -/
noncomputable def limitRaw : RawAssembly d (GluePort Label) :=
  history.toOmegaChain.limit

theorem state_le_limitRaw (n : ℕ) :
    Configuration.IsSubconfiguration (history.state n).1 history.limitRaw :=
  history.toOmegaChain.stage_le_limit n

theorem limitRaw_eq_some_iff (p : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    history.limitRaw p = some tile ↔ ∃ n, (history.state n).1 p = some tile :=
  history.toOmegaChain.limit_eq_some_iff p tile

/-- The bond-forming submovie of the history, observed at stage `n`: the
movie of the first `n` stages filtered against the complete result. -/
noncomputable def bondPrefix (window : Geometry.Window d) (n : ℕ) :
    List (Batch d Label) :=
  bondTrace S.glue history.limitRaw (movieOf (history.placements n) window)

theorem bondPrefix_stepFamily (window : Geometry.Window d) :
    StepFamily (history.bondPrefix window) := by
  constructor
  · simp [bondPrefix, history.placements_zero, movieOf, bondTrace]
  · intro n
    obtain ⟨next, hnext⟩ := history.placements_succ n
    refine ⟨next.bind fun placement =>
      (nonemptyBatchOf window placement.position placement.tile).bind
        (bondedBatch S.glue history.limitRaw), ?_⟩
    unfold bondPrefix
    rw [hnext, movieOf_append, bondTrace_append]
    congr 1
    cases next with
    | none => rfl
    | some placement =>
        show bondTrace S.glue history.limitRaw (movieOf [placement] window) =
          ((nonemptyBatchOf window placement.position placement.tile).bind
            (bondedBatch S.glue history.limitRaw)).toList
        cases hbatch : nonemptyBatchOf window placement.position
            placement.tile with
        | none => simp [movieOf, bondTrace, hbatch]
        | some batch =>
            cases hbonded : bondedBatch S.glue history.limitRaw batch with
            | none => simp [movieOf, bondTrace, hbatch, hbonded]
            | some filtered => simp [movieOf, bondTrace, hbatch, hbonded]

end StagedHistory

/-- The bond-forming submovies of two staged histories agree after the window
translation. -/
def BondPrefixesAgree {S : System d Label} (left right : StagedHistory S)
    (leftWindow rightWindow : Geometry.Window d)
    (translation : Geometry.Position d) : Prop :=
  PrefixAgree (left.bondPrefix leftWindow) (right.bondPrefix rightWindow)
    translation

/-! ## The staged scheduler -/

/-- Cofinal stage hybrids of two histories have the hybrid of the two complete
results as their union. -/
theorem chain_limit_eq_hybridRaw_of_cofinal {S : System d Label}
    (left right : StagedHistory S)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (chain : Configuration.OmegaChain (Geometry.Position d)
      (TileType d (GluePort Label)))
    (leftIndex rightIndex : ℕ → ℕ)
    (hraw : ∀ n, chain.state n =
      hybridRaw window translation (left.state (leftIndex n)).1
        (right.state (rightIndex n)).1)
    (hleftCofinal : ∀ k, ∃ n, k ≤ leftIndex n)
    (hrightCofinal : ∀ k, ∃ n, k ≤ rightIndex n) :
    chain.limit = hybridRaw window translation left.limitRaw right.limitRaw := by
  apply Configuration.IsSubconfiguration.antisymm
  · apply chain.limit_least
    intro n p tile htile
    rw [hraw n] at htile
    cases hside : window p with
    | false =>
        rw [hybridRaw_of_false _ _ _ _ hside] at htile ⊢
        exact left.state_le_limitRaw (leftIndex n) p tile htile
    | true =>
        rw [hybridRaw_of_true _ _ _ _ hside] at htile ⊢
        exact right.state_le_limitRaw (rightIndex n)
          (p - (-translation)) tile htile
  · intro p tile htile
    cases hside : window p with
    | false =>
        rw [hybridRaw_of_false _ _ _ _ hside] at htile
        rcases (left.limitRaw_eq_some_iff p tile).mp htile with ⟨k, hk⟩
        rcases hleftCofinal k with ⟨n, hn⟩
        apply chain.stage_le_limit n p tile
        rw [hraw n, hybridRaw_of_false _ _ _ _ hside]
        exact left.state_mono hn p tile hk
    | true =>
        rw [hybridRaw_of_true _ _ _ _ hside] at htile
        rcases (right.limitRaw_eq_some_iff (p - (-translation)) tile).mp
            htile with ⟨k, hk⟩
        rcases hrightCofinal k with ⟨n, hn⟩
        apply chain.stage_le_limit n p tile
        rw [hraw n, hybridRaw_of_true _ _ _ _ hside]
        exact right.state_mono hn (p - (-translation)) tile hk

/-- Seed-boundary clearance of a complete result descends to every stage. -/
theorem StagedHistory.seedBondClear_state {S : System d Label}
    (history : StagedHistory S) {window : Geometry.Window d}
    (hclear : ∀ face, face ∈ window.boundary →
      PositiveBond S.glue.interactionLaw history.limitRaw face →
        S.seed face.cell = none) (n : ℕ) :
    SeedBondClear S (history.state n) window := by
  intro face hboundary hpositive
  exact hclear face hboundary (hpositive.mono (history.state_le_limitRaw n))

/-- One finite splice block between two synchronized stage pairs. -/
theorem stagedSplice_step {S : System d Label} (left right : StagedHistory S)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (hclearLeft : ∀ face, face ∈ window.boundary →
      PositiveBond S.glue.interactionLaw left.limitRaw face →
        S.seed face.cell = none)
    (hclearRight : ∀ face, face ∈ (window.translate translation).boundary →
      PositiveBond S.glue.interactionLaw right.limitRaw face →
        S.seed face.cell = none)
    {i j i' j' : ℕ} (hi : i ≤ i') (hj : j ≤ j')
    (hearlier : left.bondPrefix window i = translate (-translation)
      (right.bondPrefix (window.translate translation) j))
    (hlater : left.bondPrefix window i' = translate (-translation)
      (right.bondPrefix (window.translate translation) j'))
    {hybrid : S.State}
    (hhybrid : hybrid.1 = hybridRaw window translation (left.state i).1
      (right.state j).1) :
    ∃ finish : S.State, S.FiniteProduces hybrid finish ∧
      finish.1 = hybridRaw window translation (left.state i').1
        (right.state j').1 := by
  obtain ⟨leftSegment, hleftSplit, leftSuffix⟩ := left.exists_segment hi
  obtain ⟨rightSegment, hrightSplit, rightSuffix⟩ := right.exists_segment hj
  have hclearLeft' := left.seedBondClear_state hclearLeft i'
  have hclearRight' := right.seedBondClear_state hclearRight j'
  have hfull := bondTrace_eq_translate_of_later S (left.run i') (right.run j')
    window (window.translate translation) (-translation) hclearLeft'
    hclearRight' (left.state_le_limitRaw i') (right.state_le_limitRaw j')
    hlater List.prefix_rfl List.prefix_rfl hlater
  have hprefix := bondTrace_eq_translate_of_later S (left.run i')
    (right.run j') window (window.translate translation) (-translation)
    hclearLeft' hclearRight' (left.state_le_limitRaw i')
    (right.state_le_limitRaw j') hlater
    (left.placements_stepFamily.mono hi) (right.placements_stepFamily.mono hj)
    hearlier
  have hglobal : bondMovieOf S.glue (left.state i').1 window
      (left.placements i') =
        normalizedBondMovie S.glue (right.state j').1 window translation
          (right.placements j') := by
    unfold normalizedBondMovie
    rw [bondMovieOf_eq_bondTrace_movieOf, bondMovieOf_eq_bondTrace_movieOf]
    exact hfull
  have hremaining : bondMovieOf S.glue (left.state i').1 window leftSegment =
      normalizedBondMovie S.glue (right.state j').1 window translation
        rightSegment := by
    unfold normalizedBondMovie
    rw [bondMovieOf_eq_bondTrace_movieOf, bondMovieOf_eq_bondTrace_movieOf]
    rw [hleftSplit, hrightSplit, movieOf_append, movieOf_append,
      bondTrace_append, bondTrace_append, translate_append, hprefix] at hfull
    exact List.append_cancel_left hfull
  exact finiteSplice_from S window translation (left.run i') (right.run j')
    leftSuffix rightSuffix hglobal hremaining hclearLeft' hclearRight'
    (left.seed_le_state i) (right.seed_le_state j) hhybrid

/-- Legal hybrids along a schedule of stage pairs, each reached from the
previous one by a finite splice block. -/
noncomputable def scheduleCursor {S : System d Label}
    (left right : StagedHistory S)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (leftIndex rightIndex : ℕ → ℕ)
    (hzero : leftIndex 0 = 0 ∧ rightIndex 0 = 0)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆ (window.translate translation).shore false)
    (hstep : ∀ n {hybrid : S.State},
      hybrid.1 = hybridRaw window translation (left.state (leftIndex n)).1
        (right.state (rightIndex n)).1 →
      ∃ finish : S.State, S.FiniteProduces hybrid finish ∧
        finish.1 = hybridRaw window translation
          (left.state (leftIndex (n + 1))).1
          (right.state (rightIndex (n + 1))).1) :
    (n : ℕ) → {hybrid : S.State // hybrid.1 = hybridRaw window translation
      (left.state (leftIndex n)).1 (right.state (rightIndex n)).1}
  | 0 => ⟨S.seedState, by
      rw [hzero.1, hzero.2, left.state_zero, right.state_zero]
      change S.seed = hybridRaw window translation S.seed S.seed
      exact (hybridRaw_seed window translation S.seed hseedLeft
        hseedRight).symm⟩
  | n + 1 =>
      let cursor := scheduleCursor left right window translation leftIndex
        rightIndex hzero hseedLeft hseedRight hstep n
      ⟨Classical.choose (hstep n cursor.2),
        (Classical.choose_spec (hstep n cursor.2)).2⟩

/-- A cofinal schedule of finite splice blocks produces the hybrid of the two
complete results, as a finite or strict omega production. -/
theorem produces_hybrid_of_schedule {S : System d Label}
    (left right : StagedHistory S)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (leftIndex rightIndex : ℕ → ℕ)
    (hzero : leftIndex 0 = 0 ∧ rightIndex 0 = 0)
    (hleftCofinal : ∀ k, ∃ n, k ≤ leftIndex n)
    (hrightCofinal : ∀ k, ∃ n, k ≤ rightIndex n)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆ (window.translate translation).shore false)
    (hstep : ∀ n {hybrid : S.State},
      hybrid.1 = hybridRaw window translation (left.state (leftIndex n)).1
        (right.state (rightIndex n)).1 →
      ∃ finish : S.State, S.FiniteProduces hybrid finish ∧
        finish.1 = hybridRaw window translation
          (left.state (leftIndex (n + 1))).1
          (right.state (rightIndex (n + 1))).1) :
    ∃ finish : S.State, S.Produces S.seedState finish ∧
      finish.1 = hybridRaw window translation left.limitRaw right.limitRaw := by
  let cursor := scheduleCursor left right window translation leftIndex
    rightIndex hzero hseedLeft hseedRight hstep
  let chain : S.FiniteBlockChain S.seedState :=
    { boundary := fun n => (cursor n).1
      boundary_zero := rfl
      block := fun n =>
        (Classical.choose_spec (hstep n (cursor n).2)).1 }
  rcases chain.exists_produces_limit with ⟨finish, hproduces, hlimit⟩
  refine ⟨finish, hproduces, hlimit.trans ?_⟩
  exact chain_limit_eq_hybridRaw_of_cofinal left right window translation
    chain.toOmegaChain leftIndex rightIndex (fun n => (cursor n).2)
    hleftCofinal hrightCofinal

/-- The synchronized scheduler, parametrized by its finite splice step: if
every pair of synchronized stages (equal bond-submovie prefixes) can be
joined by a finite splice block, the hybrid of the two complete results is
produced.  The clearance form (`stagedBondWindowSplice`) and the seeded form
(`SeededBondGeneral`) supply different steps. -/
theorem stagedSplice_of_sync {S : System d Label}
    (left right : StagedHistory S)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆ (window.translate translation).shore false)
    (hagree : BondPrefixesAgree left right window
      (window.translate translation) translation)
    (hstep : ∀ {i j i' j' : ℕ}, i ≤ i' → j ≤ j' →
      left.bondPrefix window i = translate (-translation)
        (right.bondPrefix (window.translate translation) j) →
      left.bondPrefix window i' = translate (-translation)
        (right.bondPrefix (window.translate translation) j') →
      ∀ {hybrid : S.State},
        hybrid.1 = hybridRaw window translation (left.state i).1
          (right.state j).1 →
        ∃ finish : S.State, S.FiniteProduces hybrid finish ∧
          finish.1 = hybridRaw window translation (left.state i').1
            (right.state j').1) :
    ∃ finish : S.State, S.Produces S.seedState finish ∧
      finish.1 = hybridRaw window translation left.limitRaw right.limitRaw := by
  have hleftFamily := left.bondPrefix_stepFamily window
  have hrightFamily := right.bondPrefix_stepFamily (window.translate translation)
  let pairs := syncPairs hleftFamily hrightFamily hagree
  have hsync : ∀ n, left.bondPrefix window (pairs n).1.1 =
      translate (-translation)
        (right.bondPrefix (window.translate translation) (pairs n).1.2) := by
    intro n
    rw [(pairs n).2, translate_neg]
  apply produces_hybrid_of_schedule left right window translation
    (fun n => (pairs n).1.1) (fun n => (pairs n).1.2) ⟨rfl, rfl⟩
    (fun k => ⟨k, (syncPairs_lower hleftFamily hrightFamily hagree k).1⟩)
    (fun k => ⟨k, (syncPairs_lower hleftFamily hrightFamily hagree k).2⟩)
    hseedLeft hseedRight
  intro n hybrid hhybrid
  have hlower := syncPairs_succ_lower hleftFamily hrightFamily hagree n
  exact hstep ((Nat.le_succ _).trans hlower.1) ((Nat.le_succ _).trans hlower.2)
    (hsync n) (hsync (n + 1)) hhybrid

/-- **Corollary 3.4 for staged histories, first hybrid.** -/
theorem stagedBondWindowSplice {S : System d Label}
    (left right : StagedHistory S)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆ (window.translate translation).shore false)
    (hclearLeft : ∀ face, face ∈ window.boundary →
      PositiveBond S.glue.interactionLaw left.limitRaw face →
        S.seed face.cell = none)
    (hclearRight : ∀ face, face ∈ (window.translate translation).boundary →
      PositiveBond S.glue.interactionLaw right.limitRaw face →
        S.seed face.cell = none)
    (hagree : BondPrefixesAgree left right window
      (window.translate translation) translation) :
    ∃ finish : S.State, S.Produces S.seedState finish ∧
      finish.1 = hybridRaw window translation left.limitRaw right.limitRaw :=
  stagedSplice_of_sync left right window translation hseedLeft hseedRight
    hagree (by
      intro i j i' j' hi hj hearlier hlater hybrid hhybrid
      exact stagedSplice_step left right window translation hclearLeft
        hclearRight hi hj hearlier hlater hhybrid)

/-- **Corollary 3.4 for staged histories, both hybrids**, each in the natural
frame of its seed-side source. -/
theorem stagedBondWindowMovieLemma {S : System d Label}
    (left right : StagedHistory S)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆ (window.translate translation).shore false)
    (hclearLeft : ∀ face, face ∈ window.boundary →
      PositiveBond S.glue.interactionLaw left.limitRaw face →
        S.seed face.cell = none)
    (hclearRight : ∀ face, face ∈ (window.translate translation).boundary →
      PositiveBond S.glue.interactionLaw right.limitRaw face →
        S.seed face.cell = none)
    (hagree : BondPrefixesAgree left right window
      (window.translate translation) translation) :
    (∃ first : S.State, S.Produces S.seedState first ∧
      first.1 = hybridRaw window translation left.limitRaw right.limitRaw) ∧
    (∃ second : S.State, S.Produces S.seedState second ∧
      second.1 = hybridRaw (window.translate translation) (-translation)
        right.limitRaw left.limitRaw) := by
  refine ⟨stagedBondWindowSplice left right window translation hseedLeft
    hseedRight hclearLeft hclearRight hagree, ?_⟩
  have hwindow : (window.translate translation).translate (-translation) =
      window := by
    ext p
    simp [Geometry.Window.translate]
  have hagreeMirror : BondPrefixesAgree right left
      (window.translate translation)
      ((window.translate translation).translate (-translation))
      (-translation) := by
    rw [hwindow]
    exact PrefixAgree.symm hagree
  have hseedMirror : S.seed.support ⊆
      ((window.translate translation).translate (-translation)).shore false := by
    rw [hwindow]
    exact hseedLeft
  have hclearMirror : ∀ face,
      face ∈ ((window.translate translation).translate (-translation)).boundary →
        PositiveBond S.glue.interactionLaw left.limitRaw face →
          S.seed face.cell = none := by
    rw [hwindow]
    exact hclearLeft
  exact stagedBondWindowSplice right left (window.translate translation)
    (-translation) hseedRight hseedMirror hclearRight hclearMirror hagreeMirror

/-! ## Finite and omega sources -/

/-- An omega run, staged by its placement prefixes. -/
def StagedHistory.ofOmega {S : System d Label}
    (run : S.OmegaSequence S.seedState) : StagedHistory S where
  placements := omegaPlacementPrefix S run
  state := run.state
  run := omegaPlacementPrefix_isRun S run
  placements_zero := rfl
  placements_succ n := ⟨some (omegaPlacementAt S run n), rfl⟩

@[simp]
theorem StagedHistory.ofOmega_limitRaw {S : System d Label}
    (run : S.OmegaSequence S.seedState) :
    (StagedHistory.ofOmega run).limitRaw = run.limitRaw S := rfl

theorem exists_state_take {S : System d Label} {final : S.State}
    {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements final) (n : ℕ) :
    ∃ middle : S.State,
      S.PlacementRun S.seedState (placements.take n) middle := by
  by_cases hn : n ≤ placements.length
  · obtain ⟨middle, hmiddle, _⟩ := System.PlacementRun.splitAt S run n hn
    exact ⟨middle, hmiddle⟩
  · rw [List.take_of_length_le (by omega)]
    exact ⟨final, run⟩

/-- A finite run, staged by its prefixes; it stutters after its last
placement. -/
noncomputable def StagedHistory.ofFinite {S : System d Label} {final : S.State}
    {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements final) : StagedHistory S where
  placements n := placements.take n
  state n := Classical.choose (exists_state_take run n)
  run n := Classical.choose_spec (exists_state_take run n)
  placements_zero := List.take_zero
  placements_succ n := ⟨placements[n]?, List.take_add_one⟩

/-- The staged result of a finite run is its final assembly. -/
theorem StagedHistory.ofFinite_limitRaw {S : System d Label} {final : S.State}
    {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements final) :
    (StagedHistory.ofFinite run).limitRaw = final.1 := by
  let history := StagedHistory.ofFinite run
  have hlast : history.state placements.length = final := by
    have hrun := history.run placements.length
    change S.PlacementRun S.seedState (placements.take placements.length) _
      at hrun
    rw [List.take_length] at hrun
    exact System.PlacementRun.final_unique S hrun run
  apply Configuration.IsSubconfiguration.antisymm
  · apply history.toOmegaChain.limit_least
    intro n
    change Configuration.IsSubconfiguration (history.state n).1 final.1
    have hrun := run
    rw [← List.take_append_drop n placements] at hrun
    obtain ⟨middle, hfirst, hsecond⟩ :=
      System.PlacementRun.splitAppend S _ _ hrun
    have hmiddle : middle = history.state n :=
      System.PlacementRun.final_unique S hfirst (history.run n)
    subst hmiddle
    exact hsecond.isSubconfiguration S
  · have hle := history.state_le_limitRaw placements.length
    rw [hlast] at hle
    exact hle

/-- Stage view of a finite-or-omega source history. -/
noncomputable def SeededSource.staged {S : System d Label} :
    SeededSource S → StagedHistory S
  | .finite _ _ run => StagedHistory.ofFinite run
  | .omega run => StagedHistory.ofOmega run

@[simp]
theorem SeededSource.staged_limitRaw {S : System d Label}
    (source : SeededSource S) :
    source.staged.limitRaw = source.resultRaw S := by
  cases source with
  | finite final placements run => exact StagedHistory.ofFinite_limitRaw run
  | omega run => rfl

/-- **Bond-forming submovie agreement for finite-or-omega histories.**  The
bond-forming submovies `B(M_{α,w})` and `B(M_{β,w+c})` (each filtered
against its own complete result) have the same finite prefixes after
translating the first by `c`.  For two finite histories this is ordinary
equality (`bondMoviesAgree_of_finite`). -/
def BondMoviesAgreeUpToTranslation (S : System d Label)
    (left right : SeededSource S) (window : Geometry.Window d)
    (translation : Geometry.Position d) : Prop :=
  BondPrefixesAgree left.staged right.staged window
    (window.translate translation) translation

/-- Finite prefixes of a finite run's staged bond submovie are the prefixes of
its whole bond submovie. -/
theorem ofFinite_bondPrefix_iff {S : System d Label} {final : S.State}
    {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements final)
    (window : Geometry.Window d) (candidate : List (Batch d Label)) :
    (∃ n, candidate <+: (StagedHistory.ofFinite run).bondPrefix window n) ↔
      candidate <+: bondTrace S.glue final.1 (movieOf placements window) := by
  unfold StagedHistory.bondPrefix
  rw [StagedHistory.ofFinite_limitRaw]
  constructor
  · rintro ⟨n, hn⟩
    have htake : placements.take n <+: placements := List.take_prefix n _
    exact hn.trans ((htake.filterMap _).filterMap _)
  · intro h
    refine ⟨placements.length, ?_⟩
    change candidate <+: bondTrace S.glue final.1
      (movieOf (placements.take placements.length) window)
    rw [List.take_length]
    exact h

/-- For two finite histories, bond-submovie agreement is implied by the
literal equation used in `finiteBondWindowSplice_of_bondTrace`. -/
theorem bondMoviesAgree_of_finite (S : System d Label)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    {leftFinal rightFinal : S.State}
    {leftPlacements rightPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (hmovie : bondTrace S.glue leftFinal.1 (movieOf leftPlacements window) =
      translate (-translation) (bondTrace S.glue rightFinal.1
        (movieOf rightPlacements (window.translate translation)))) :
    BondMoviesAgreeUpToTranslation S
      (.finite leftFinal leftPlacements leftRun)
      (.finite rightFinal rightPlacements rightRun) window translation := by
  intro candidate
  change (∃ n, candidate <+: (StagedHistory.ofFinite leftRun).bondPrefix
      window n) ↔
    (∃ n, translate translation candidate <+:
      (StagedHistory.ofFinite rightRun).bondPrefix
        (window.translate translation) n)
  rw [ofFinite_bondPrefix_iff, ofFinite_bondPrefix_iff, hmovie]
  constructor
  · intro h
    have hmap := h.map (Batch.translate translation)
    change translate translation candidate <+:
      translate translation (translate (-translation) _) at hmap
    rwa [translate_neg_left] at hmap
  · intro h
    have hmap := h.map (Batch.translate (-translation))
    change translate (-translation) (translate translation candidate) <+:
      translate (-translation) _ at hmap
    rwa [translate_neg] at hmap

omit [DecidableEq Label] in
/-- Translating a batched movie by zero changes nothing. -/
theorem translate_zero_movie (movie : List (Batch d Label)) :
    translate 0 movie = movie := by
  have hbatch : (Batch.translate (0 : Geometry.Position d) :
      Batch d Label → Batch d Label) = id := by
    funext batch
    apply Batch.ext
    · simp [Batch.translate, Geometry.Position.translate]
    · show List.map (Event.translate 0) batch.events = batch.events
      generalize batch.events = events
      induction events with
      | nil => rfl
      | cons event rest ih => simp [ih]
  simp [translate, hbatch]

/-- Sanity check on the agreement hypothesis: every finite or omega history
agrees with itself under the zero translation, so `bondWindowMovieLemma` has
satisfiable hypotheses for every source whose seed lies on the retained shore
and whose result has a clear seed boundary. -/
theorem bondMoviesAgree_refl (S : System d Label) (source : SeededSource S)
    (window : Geometry.Window d) :
    BondMoviesAgreeUpToTranslation S source source window 0 := by
  have hwindow : window.translate 0 = window := by
    ext p
    simp [Geometry.Window.translate]
  intro candidate
  rw [hwindow, translate_zero_movie]

/-! ## Source-facing Corollary 3.4 -/

/-- **Corollary 3.4 (bond-forming submovies), all sequence lengths.**

Long edition p. 17: "The statement of Lemma 3.3 holds if the window movies
`M_{α,w}` and `M_{β,w'}` are replaced by their bond-forming submovies."
Here `left` and `right` are finite or infinite assembly sequences from the
anchored seed (Lemma 3.3: `l, m ∈ ℤ⁺ ∪ {∞}`), `window + translation` is the
translated window `w' = w + c`, and `hagrees` says the bond-forming submovies
agree after translation.  Both hybrids `α_L ∪ β'_R` and `β_L ∪ α'_R` are
producible (finitely or as an omega production), each written in the natural
frame of its seed-side source.  Repairs relative to the printed statement:
the whole seed lies on the retained shore of both windows, and the seed
boundary carries no positive bond (`SeedBondClear`), since the bond-forming
submovie records post-seed placements only. -/
theorem bondWindowMovieLemma (S : System d Label)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (left right : SeededSource S)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hclearLeft : SeedBondClear S (left.resultState S) window)
    (hclearRight : SeedBondClear S (right.resultState S)
      (window.translate translation))
    (hagrees : BondMoviesAgreeUpToTranslation S left right window
      translation) :
    (∃ first : S.State,
        S.Produces S.seedState first ∧
          first.1 = hybridRaw window translation
            (left.resultRaw S) (right.resultRaw S)) ∧
      ∃ second : S.State,
        S.Produces S.seedState second ∧
          second.1 = hybridRaw (window.translate translation) (-translation)
            (right.resultRaw S) (left.resultRaw S) := by
  have hclearLeft' : ∀ face, face ∈ window.boundary →
      PositiveBond S.glue.interactionLaw left.staged.limitRaw face →
        S.seed face.cell = none := by
    intro face hboundary hpositive
    rw [SeededSource.staged_limitRaw] at hpositive
    exact hclearLeft face hboundary
      (by rw [SeededSource.resultState_val]; exact hpositive)
  have hclearRight' : ∀ face, face ∈ (window.translate translation).boundary →
      PositiveBond S.glue.interactionLaw right.staged.limitRaw face →
        S.seed face.cell = none := by
    intro face hboundary hpositive
    rw [SeededSource.staged_limitRaw] at hpositive
    exact hclearRight face hboundary
      (by rw [SeededSource.resultState_val]; exact hpositive)
  have h := stagedBondWindowMovieLemma left.staged right.staged window
    translation hseedLeft hseedRight hclearLeft' hclearRight' hagrees
  rw [SeededSource.staged_limitRaw, SeededSource.staged_limitRaw] at h
  exact h

/-- **Corollary 3.4 for two infinite assembly sequences.**  The bond-forming
submovies of two omega runs, each filtered against its own omega result,
have the same finite prefixes after translation. -/
theorem omegaBondWindowMovieLemma (S : System d Label)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (left right : S.OmegaSequence S.seedState)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hclearLeft : SeedBondClear S (left.limitState S) window)
    (hclearRight : SeedBondClear S (right.limitState S)
      (window.translate translation))
    (hagrees : ∀ candidate : List (Batch d Label),
      (∃ n, candidate <+: bondTrace S.glue (left.limitRaw S)
        (omegaMoviePrefix S left window n)) ↔
      (∃ n, translate translation candidate <+:
        bondTrace S.glue (right.limitRaw S)
          (omegaMoviePrefix S right (window.translate translation) n))) :
    (∃ first : S.State,
        S.Produces S.seedState first ∧
          first.1 = hybridRaw window translation
            (left.limitRaw S) (right.limitRaw S)) ∧
      ∃ second : S.State,
        S.Produces S.seedState second ∧
          second.1 = hybridRaw (window.translate translation) (-translation)
            (right.limitRaw S) (left.limitRaw S) :=
  bondWindowMovieLemma S window translation (.omega left) (.omega right)
    hseedLeft hseedRight hclearLeft hclearRight hagrees

/-- **Corollary 3.4 for two finite assembly sequences, both hybrids.**  The
two-sided companion of `finiteBondWindowSplice_of_bondTrace`, with finite
productions. -/
theorem finiteBondWindowMovieLemma (S : System d Label)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    {leftFinal rightFinal : S.State}
    {leftPlacements rightPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hclearLeft : SeedBondClear S leftFinal window)
    (hclearRight : SeedBondClear S rightFinal (window.translate translation))
    (hmovie : bondTrace S.glue leftFinal.1 (movieOf leftPlacements window) =
      translate (-translation) (bondTrace S.glue rightFinal.1
        (movieOf rightPlacements (window.translate translation)))) :
    (∃ first : S.State,
        S.FiniteProduces S.seedState first ∧
          first.1 = hybridRaw window translation leftFinal.1 rightFinal.1) ∧
      ∃ second : S.State,
        S.FiniteProduces S.seedState second ∧
          second.1 = hybridRaw (window.translate translation) (-translation)
            rightFinal.1 leftFinal.1 := by
  refine ⟨finiteBondWindowSplice_of_bondTrace S window translation leftRun
    rightRun hseedLeft hseedRight hclearLeft hclearRight hmovie, ?_⟩
  have hwindow : (window.translate translation).translate (-translation) =
      window := by
    ext p
    simp [Geometry.Window.translate]
  have hinverse : bondTrace S.glue rightFinal.1
      (movieOf rightPlacements (window.translate translation)) =
        translate (-(-translation)) (bondTrace S.glue leftFinal.1
          (movieOf leftPlacements
            ((window.translate translation).translate (-translation)))) := by
    rw [hwindow, hmovie, neg_neg, translate_neg_left]
  have hseedMirror : S.seed.support ⊆
      ((window.translate translation).translate (-translation)).shore false := by
    rw [hwindow]
    exact hseedLeft
  have hclearMirror : SeedBondClear S leftFinal
      ((window.translate translation).translate (-translation)) := by
    rw [hwindow]
    exact hclearLeft
  exact finiteBondWindowSplice_of_bondTrace S (window.translate translation)
    (-translation) rightRun leftRun hseedRight hseedMirror hclearRight
    hclearMirror hinverse

end

end Movies
end Tile
