/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Movies.Trace

@[expose] public section


/-!
# Seed-aware window movies

The printed Window Movie Lemma initializes its interface with events already
exposed by the seed.  A multi-tile seed has no chronological placement order,
so those time-zero events must not be encoded by converting the finite seed
support to a list.  This module records them as a `Finset`; only events caused
by later placements retain the chronological `List (Batch ...)` structure of
`movieOf`.

This is an observation layer only.  It neither schedules attachments nor
changes the existing finite and omega splice relations.
-/

namespace Tile
namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*}

/-! ## Translation facts used by the unordered seed interface -/

/-- Translation of events is injective because inverse translation recovers
the original physical source while direction and label are unchanged. -/
theorem Event.translate_injective (v : Geometry.Position d) :
    Function.Injective (Event.translate v : Event d Label → Event d Label) := by
  intro first second heq
  have hinverse := congrArg (Event.translate (-v)) heq
  simpa using hinverse

/-- Translation of atomic batches is injective, with inverse translation
recovering both the owner position and the ordered within-batch event list. -/
theorem Batch.translate_injective (v : Geometry.Position d) :
    Function.Injective (Batch.translate v : Batch d Label → Batch d Label) := by
  intro first second heq
  have hinverse := congrArg (Batch.translate (-v)) heq
  simpa using hinverse

/-- Translating a configuration preserves finiteness of its support.  The
support is the image of the original support under the bijective lattice
translation. -/
theorem finite_support_translate
    (seed : RawAssembly d (GluePort Label))
    (hfinite : seed.support.Finite) (v : Geometry.Position d) :
    (seed.translate v).support.Finite := by
  have hsupport : (seed.translate v).support =
      Geometry.Position.translate v '' seed.support := by
    ext p
    constructor
    · intro hp
      let q := p - v
      refine ⟨q, ?_, ?_⟩
      · exact hp
      · simp [q, Geometry.Position.translate]
    · rintro ⟨q, hq, rfl⟩
      change seed.translate v (Geometry.Position.translate v q) ≠ none
      rw [Configuration.translate_apply]
      exact hq
  rw [hsupport]
  exact hfinite.image (Geometry.Position.translate v)

/-! ## Unordered time-zero seed events -/

/-- All nonblank seed glues lying on a window boundary, as an unordered
finite set.

The finite-support proof is used only to form a `Finset` of occupied cells.
No conversion to an ordered list occurs, so the definition invents no chronology among
distinct seed tiles.  Within a single tile, `eventsOf` merely enumerates its
finitely many oriented faces before duplicate removal by `toFinset`. -/
noncomputable def seedEvents
    (seed : RawAssembly d (GluePort Label))
    (hfinite : seed.support.Finite) (window : Geometry.Window d) :
    Finset (Event d Label) := by
  classical
  exact hfinite.toFinset.biUnion fun position =>
    match seed position with
    | none => ∅
    | some tile => (eventsOf window position tile).toFinset

/-- Exact provenance of an unordered seed event: it is owned by the seed tile
at its source, carries that tile's actual glue in its stated direction, and
its oriented face lies on the derived window boundary. -/
theorem mem_seedEvents_iff
    (seed : RawAssembly d (GluePort Label))
    (hfinite : seed.support.Finite) (window : Geometry.Window d)
    (event : Event d Label) :
    event ∈ seedEvents seed hfinite window ↔
      ∃ tile, seed event.source = some tile ∧
        tile event.direction = some event.label ∧
          event.face ∈ window.boundary := by
  classical
  constructor
  · intro hmem
    rw [seedEvents, Finset.mem_biUnion] at hmem
    rcases hmem with ⟨position, _hposition, hevent⟩
    cases hseed : seed position with
    | none => simp [hseed] at hevent
    | some tile =>
        have hevents : event ∈ eventsOf window position tile := by
          simpa [hseed] using hevent
        have hdata := (mem_eventsOf_iff window position tile event).mp hevents
        refine ⟨tile, ?_, hdata.1, hdata.2.2⟩
        rw [hdata.2.1]
        exact hseed
  · rintro ⟨tile, hseed, hport, hboundary⟩
    rw [seedEvents, Finset.mem_biUnion]
    refine ⟨event.source, ?_, ?_⟩
    · have hsupport : event.source ∈ seed.support := by
        change seed event.source ≠ none
        simp [hseed]
      simpa using hsupport
    · rw [hseed]
      simp only [List.mem_toFinset]
      exact (mem_eventsOf_iff window event.source tile event).mpr
        ⟨hport, rfl, hboundary⟩

/-- Soundness projection for time-zero events.  Membership cannot arise from
the finiteness witness alone; it exposes a concrete owning seed tile and
boundary glue. -/
theorem seedEvent_sound
    (seed : RawAssembly d (GluePort Label))
    (hfinite : seed.support.Finite) (window : Geometry.Window d)
    {event : Event d Label} (hmem : event ∈ seedEvents seed hfinite window) :
    ∃ tile, seed event.source = some tile ∧
      tile event.direction = some event.label ∧
        event.face ∈ window.boundary :=
  (mem_seedEvents_iff seed hfinite window event).mp hmem

/-- Completeness projection for time-zero events.  Every actual nonblank seed
port on the derived boundary occurs in the unordered seed-event set. -/
theorem seedEvent_complete
    (seed : RawAssembly d (GluePort Label))
    (hfinite : seed.support.Finite) (window : Geometry.Window d)
    (event : Event d Label) (tile : TileType d (GluePort Label))
    (hseed : seed event.source = some tile)
    (hport : tile event.direction = some event.label)
    (hboundary : event.face ∈ window.boundary) :
    event ∈ seedEvents seed hfinite window :=
  (mem_seedEvents_iff seed hfinite window event).mpr
    ⟨tile, hseed, hport, hboundary⟩

/-- Seed-event formation is covariant under simultaneous translation of the
seed and window.  The target is a `Finset.image`, so this statement preserves
the intended lack of order at time zero. -/
theorem seedEvents_translate
    (seed : RawAssembly d (GluePort Label))
    (hfinite : seed.support.Finite) (window : Geometry.Window d)
    (v : Geometry.Position d) :
    seedEvents (seed.translate v) (finite_support_translate seed hfinite v)
        (window.translate v) =
      (seedEvents seed hfinite window).image (Event.translate v) := by
  classical
  ext event
  constructor
  · intro hmem
    rcases seedEvent_sound (seed.translate v)
        (finite_support_translate seed hfinite v) (window.translate v) hmem with
      ⟨tile, hseed, hport, hboundary⟩
    let original := event.translate (-v)
    have horiginalSeed : seed original.source = some tile := by
      simpa [original, Event.translate, Configuration.translate,
        Geometry.Position.translate, sub_eq_add_neg, add_comm] using hseed
    have horiginalBoundary : original.face ∈ window.boundary := by
      have htranslated : (original.translate v).face ∈
          (window.translate v).boundary := by
        simpa [original] using hboundary
      exact (Geometry.Window.translate_face_mem_boundary_iff v window
        original.face).mp (by simpa using htranslated)
    have horiginal : original ∈ seedEvents seed hfinite window :=
      seedEvent_complete seed hfinite window original tile horiginalSeed
        (by simpa [original] using hport) horiginalBoundary
    apply Finset.mem_image.mpr
    exact ⟨original, horiginal, by simp [original]⟩
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨original, horiginal, rfl⟩
    rcases seedEvent_sound seed hfinite window horiginal with
      ⟨tile, hseed, hport, hboundary⟩
    apply seedEvent_complete (seed.translate v)
      (finite_support_translate seed hfinite v) (window.translate v)
      (original.translate v) tile
    · change seed.translate v
        (Geometry.Position.translate v original.source) = some tile
      rw [Configuration.translate_apply]
      exact hseed
    · simpa using hport
    · exact (Geometry.Window.translate_face_mem_boundary_iff v window
        original.face).mpr hboundary

/-- Equality of two normalized seed interfaces is exactly pointwise
translation of their located events.  Thus the seed component of a complete
movie agreement is a substantive geometric premise: every boundary event at
`event` in the first window must occur at `event.translate translation` in
the second window.  No placement history appears because time-zero events
depend only on the anchored seed and the two windows. -/
theorem seedEvents_eq_iff
    (seed : RawAssembly d (GluePort Label))
    (hfinite : seed.support.Finite)
    (leftWindow rightWindow : Geometry.Window d)
    (translation : Geometry.Position d) :
    seedEvents seed hfinite leftWindow =
        (seedEvents seed hfinite rightWindow).image
          (Event.translate (-translation)) ↔
      ∀ event, event ∈ seedEvents seed hfinite leftWindow ↔
        event.translate translation ∈ seedEvents seed hfinite rightWindow := by
  constructor
  · intro heq event
    rw [heq]
    constructor
    · intro hmem
      rcases Finset.mem_image.mp hmem with
        ⟨translatedEvent, htranslated, hnormalizes⟩
      have hdenormalizes :=
        congrArg (Event.translate translation) hnormalizes
      have hevent : translatedEvent = event.translate translation := by
        simpa using hdenormalizes
      simpa [hevent] using htranslated
    · intro htranslated
      exact Finset.mem_image.mpr
        ⟨event.translate translation, htranslated,
          Event.translate_neg translation event⟩
  · intro hevents
    ext event
    rw [hevents event]
    constructor
    · intro htranslated
      exact Finset.mem_image.mpr
        ⟨event.translate translation, htranslated,
          Event.translate_neg translation event⟩
    · intro hmem
      rcases Finset.mem_image.mp hmem with
        ⟨translatedEvent, htranslated, hnormalizes⟩
      have hdenormalizes :=
        congrArg (Event.translate translation) hnormalizes
      have hevent : translatedEvent = event.translate translation := by
        simpa using hdenormalizes
      simpa [hevent] using htranslated

/-- A normalized seed-event equality read in the opposite coordinate frame.
This is the set-level symmetry used by mirror splices; it translates the
observation, never the anchored seed assembly or a completed production. -/
theorem seedEvents_image_translate_symm
    (seed : RawAssembly d (GluePort Label)) (hfinite : seed.support.Finite)
    (firstWindow secondWindow : Geometry.Window d)
    (translation : Geometry.Position d)
    (h : seedEvents seed hfinite firstWindow =
      (seedEvents seed hfinite secondWindow).image
        (Event.translate (-translation))) :
    seedEvents seed hfinite secondWindow =
      (seedEvents seed hfinite firstWindow).image
        (Event.translate translation) := by
  rw [h, Finset.image_image]
  ext event
  simp [Function.comp_def]

/-! ## Seeded movies and exact provenance -/

/-- A window movie with an unordered time-zero seed interface and a
chronological list of later placement batches.  The two fields intentionally
use different containers because only the latter has a physical time order.
-/
@[ext]
structure SeededMovie (d : ℕ) (Label : Type*) where
  seed : Finset (Event d Label)
  placements : List (Batch d Label)

namespace SeededMovie

/-- Translate both components of a seeded movie without imposing an order on
the seed events. -/
noncomputable def translate (v : Geometry.Position d)
    (movie : SeededMovie d Label) : SeededMovie d Label := by
  classical
  exact
    { seed := movie.seed.image (Event.translate v)
      placements := Movies.translate v movie.placements }

/-- The seed component of a translated movie is the unordered image of its
time-zero events. -/
@[simp]
theorem translate_seed (v : Geometry.Position d)
    (movie : SeededMovie d Label) :
    (movie.translate v).seed = movie.seed.image (Event.translate v) := rfl

/-- The placement component retains its chronological order under the
existing batchwise movie translation. -/
@[simp]
theorem translate_placements (v : Geometry.Position d)
    (movie : SeededMovie d Label) :
    (movie.translate v).placements = Movies.translate v movie.placements := rfl

/-- Translating a complete seeded movie by the zero vector changes neither
the unordered seed interface nor the chronological placement batches. -/
@[simp]
theorem translate_zero (movie : SeededMovie d Label) :
    movie.translate 0 = movie := by
  classical
  refine SeededMovie.ext ?_ ?_
  · have htranslate :
        (Event.translate (0 : Geometry.Position d) : Event d Label → Event d Label) =
          id := by
        funext event
        exact Event.translate_zero event
    change movie.seed.image (Event.translate 0) = movie.seed
    rw [htranslate]
    exact Finset.image_id
  · change List.map (Batch.translate 0) movie.placements = movie.placements
    induction movie.placements with
    | nil => rfl
    | cons batch rest ih =>
        simp only [List.map_cons]
        rw [show Batch.translate 0 batch = batch by
          ext <;> simp [Batch.translate]]
        rw [ih]

/-- Translating and then translating back recovers both the unordered seed
interface and the chronological placement movie. -/
@[simp]
theorem translate_neg (v : Geometry.Position d)
    (movie : SeededMovie d Label) :
    (movie.translate v).translate (-v) = movie := by
  classical
  ext
  · simp [translate, Finset.image_image, Function.comp_def]
  · simp [translate]

/-- Inverse translation also cancels in the opposite order. -/
@[simp]
theorem translate_neg_left (v : Geometry.Position d)
    (movie : SeededMovie d Label) :
    (movie.translate (-v)).translate v = movie := by
  simpa using translate_neg (-v) movie

/-- An event occurs in a seeded movie if it is exposed at time zero by the
seed or belongs to one of the later chronological placement batches. -/
def HasEvent (movie : SeededMovie d Label) (event : Event d Label) : Prop :=
  event ∈ movie.seed ∨
    ∃ batch ∈ movie.placements, event ∈ batch.events

/-- Event occurrence is invariant under translating the entire seeded movie
and the queried physical event together. -/
theorem hasEvent_translate_iff (v : Geometry.Position d)
    (movie : SeededMovie d Label) (event : Event d Label) :
    (movie.translate v).HasEvent (event.translate v) ↔
      movie.HasEvent event := by
  classical
  constructor
  · rintro (hseed | ⟨batch, hbatch, hevent⟩)
    · rcases Finset.mem_image.mp hseed with ⟨original, horiginal, heq⟩
      exact Or.inl ((Event.translate_injective v heq).symm ▸ horiginal)
    · rw [translate_placements] at hbatch
      unfold Movies.translate at hbatch
      rcases List.mem_map.mp hbatch with ⟨original, horiginal, rfl⟩
      rw [Batch.translate_events] at hevent
      rcases List.mem_map.mp hevent with ⟨sourceEvent, hsourceEvent, heq⟩
      have hsourceEq : sourceEvent = event :=
        Event.translate_injective v heq
      subst sourceEvent
      exact Or.inr ⟨original, horiginal, hsourceEvent⟩
  · rintro (hseed | ⟨batch, hbatch, hevent⟩)
    · exact Or.inl (Finset.mem_image.mpr ⟨event, hseed, rfl⟩)
    · refine Or.inr ⟨batch.translate v, ?_, ?_⟩
      · rw [translate_placements]
        unfold Movies.translate
        exact List.mem_map.mpr ⟨batch, hbatch, rfl⟩
      · rw [Batch.translate_events]
        exact List.mem_map.mpr ⟨event, hevent, rfl⟩

end SeededMovie

variable [DecidableEq Label]

/-- Seed-aware movie generated from a standard aTAM system and a later
placement history.  System seed finiteness supplies the unordered initial
interface; `movieOf` supplies the ordered placement component. -/
noncomputable def seededMovieOf (S : System d Label)
    (placements : List S.Placement) (window : Geometry.Window d) :
    SeededMovie d Label where
  seed := seedEvents S.seed S.seed_finite window
  placements := movieOf placements window

/-- Seed-field provenance in a generated seeded movie is exactly ownership by
an actual seed tile together with its nonblank boundary port. -/
theorem mem_seededMovieOf_seed_iff (S : System d Label)
    (placements : List S.Placement) (window : Geometry.Window d)
    (event : Event d Label) :
    event ∈ (seededMovieOf S placements window).seed ↔
      ∃ tile, S.seed event.source = some tile ∧
        tile event.direction = some event.label ∧
          event.face ∈ window.boundary := by
  exact mem_seedEvents_iff S.seed S.seed_finite window event

/-- Placement-field provenance in a generated seeded movie is exactly
generation by one advertised later placement.  This statement keeps the
placement chronology outside the event itself while retaining an explicit
source witness. -/
theorem mem_seededMovieOf_placements_iff (S : System d Label)
    (placements : List S.Placement) (window : Geometry.Window d)
    (event : Event d Label) :
    (∃ batch ∈ (seededMovieOf S placements window).placements,
        event ∈ batch.events) ↔
      ∃ placement ∈ placements,
        event ∈ eventsOf window placement.position placement.tile := by
  constructor
  · rintro ⟨batch, hbatch, hevent⟩
    rcases (mem_movieOf_iff placements window batch).mp hbatch with
      ⟨placement, hplacement, hgenerated⟩
    exact ⟨placement, hplacement,
      event_of_nonemptyBatchOf_eq_some window placement.position
        placement.tile hgenerated hevent⟩
  · rintro ⟨placement, hplacement, hevent⟩
    exact exists_movieBatch_of_event placements window hplacement hevent

/-- Complete seed-or-placement provenance for every event in a generated
seeded movie.  At this raw-list interface the disjunction is not asserted to
be exclusive, because `seededMovieOf` accepts an arbitrary placement list.
When that list is certified by a run from `S.seedState`, placement vacancy and
seed persistence separate the two ownership routes; this theorem needs only
their exhaustive union. -/
theorem seededMovieOf_hasEvent_iff (S : System d Label)
    (placements : List S.Placement) (window : Geometry.Window d)
    (event : Event d Label) :
    (seededMovieOf S placements window).HasEvent event ↔
      (∃ tile, S.seed event.source = some tile ∧
        tile event.direction = some event.label ∧
          event.face ∈ window.boundary) ∨
      (∃ placement ∈ placements,
        event ∈ eventsOf window placement.position placement.tile) := by
  unfold SeededMovie.HasEvent
  rw [mem_seededMovieOf_seed_iff,
    mem_seededMovieOf_placements_iff]

end

end Movies
end Tile
