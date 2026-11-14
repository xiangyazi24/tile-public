/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.FlatMovie
public import Tile.Negative.ThreeD.FlatInterface

@[expose] public section


/-!
# Finite signatures for confined flat-arm bond movies, three-dimensional simulator

This is the three-dimensional counterpart of `Tile.Negative.FlatMovie`.  The
target system is still the planar temperature-two witness; only the simulator
lives in `ℤ³`, so the chronological bond movie of a run is a list of
`Movies.Batch 3 Label` and the geometric carrier of one flat cut is the
five-block transverse cross `flatArmFaces3` of
`Tile.Negative.ThreeD.FlatInterface` rather than the planar three-row carrier.

Two things change relative to the planar file and one thing must be checked
rather than assumed.

* **The carrier is bigger.**  A cut orthogonal to the arm is now a *plane*
  `x = m · cut`, it meets each of the five cross macroblocks in `m²` physical
  cells, and each crossing is observable from two owner orientations.  The
  slot type is `ArmSlot3` with `10 m²` elements, so the padded signature has
  `10 m²` chronological positions instead of `6 m`.
* **The normalizing shift is three-dimensional.**  Moving the macroblock cut
  by `delta` translates the carrier by `m · (delta, 0, 0)`; the transverse
  `y` and `z` coordinates are untouched, which is exactly why the slot index
  is invariant and the signature can be compared across two sampled cuts.

* **Singleton batches survive.**  The signature is a *list of single events*
  only because a single tile placement can contribute at most one crossing
  face of the cut.  In two dimensions this is the statement that a vertical
  line meets a unit cell in at most one owner face; in three dimensions the
  cut is a plane, so the claim is a priori weaker-looking and is *verified*,
  not assumed: `bondBatch3_events_singleton_of_flat` proves it from the fact
  that every carrier face is orthogonal to the arm (axis `0`) and that the
  owner sign is determined by the cell's `x` coordinate, so two carrier events
  of one placement share both source and direction and are therefore equal.
  The extra transverse degree of freedom `z` plays no role in that argument —
  it enlarges the carrier, not the number of faces one tile can contribute.

Everything in `Tile.Movies.**` is dimension-generic and is reused verbatim; no
movie algebra is re-proved here.  Likewise `padMovieEntries`,
`repeated_every_third` and `sampledCut` are dimension-free and are reused from
the planar development rather than restated.
-/

namespace Tile
namespace Negative
namespace ThreeD

variable {Label : Type*} [DecidableEq Label]

/-- Every event of a movie lies in the exact physical carrier of one flat
bottom-arm cut of the three-dimensional simulator.  This is the hypothesis the
confinement layer supplies: it is *proved* from clean-map semantics upstream,
never read off the planar picture. -/
def MovieConfined3 (scale : ℕ+) (cut : ℤ)
    (movie : List (Movies.Batch 3 Label)) : Prop :=
  ∀ batch ∈ movie, ∀ event ∈ batch.events,
    event.face ∈ flatArmFaces3 scale cut

namespace MovieConfined3

omit [DecidableEq Label] in
/-- Confinement stated for the flattened chronological event list, which is
the form the signature layer consumes. -/
theorem event_of_mem_eventsOfMovie {scale : ℕ+} {cut : ℤ}
    {movie : List (Movies.Batch 3 Label)}
    (hconfined : MovieConfined3 scale cut movie)
    {event : Movies.Event 3 Label}
    (hevent : event ∈ Movies.eventsOfMovie movie) :
    event.face ∈ flatArmFaces3 scale cut := by
  rcases List.mem_flatMap.mp hevent with ⟨batch, hbatch, heventBatch⟩
  exact hconfined batch hbatch event heventBatch

end MovieConfined3

/-- A confined genuine bond movie has at most one event per carrier slot, so
its chronological event list has length at most `10 m²`.  Duplicate-freedom
comes from the run (one oriented owner face is created at most once), and
confinement puts every face in a carrier of exactly `Fintype.card (ArmSlot3 m)`
elements.  This is the bound that makes the padded signature finite in three
dimensions; the planar `6 m` bound is *not* available and is never used. -/
theorem eventsOfMovie_length_le_card_armSlot3
    (scale : ℕ+) (cut : ℤ) (glue : ATAM.GluePhysics Label)
    (window : Geometry.Window 3) {S : ATAM.System 3 Label}
    {start final : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements final)
    (hconfined : MovieConfined3 scale cut
      (Movies.bondMovieOf glue final.1 window placements)) :
    (Movies.eventsOfMovie
      (Movies.bondMovieOf glue final.1 window placements)).length ≤
        Fintype.card (ArmSlot3 scale) := by
  let movie := Movies.bondMovieOf glue final.1 window placements
  have hnodup : (Movies.facesOfMovie movie).Nodup :=
    Movies.facesOfMovie_bondMovieOf_nodup glue window run
  have hsubset : (Movies.facesOfMovie movie).toFinset ⊆
      flatArmFaces3 scale cut := by
    intro face hface
    have hfaceList : face ∈ Movies.facesOfMovie movie :=
      List.mem_toFinset.mp hface
    rw [Movies.facesOfMovie_eq_map_face] at hfaceList
    rcases List.mem_map.mp hfaceList with ⟨event, hevent, rfl⟩
    exact hconfined.event_of_mem_eventsOfMovie hevent
  calc
    (Movies.eventsOfMovie movie).length =
        (Movies.facesOfMovie movie).length := by
      rw [Movies.facesOfMovie_eq_map_face]
      simp
    _ = (Movies.facesOfMovie movie).toFinset.card :=
      (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (flatArmFaces3 scale cut).card := Finset.card_le_card hsubset
    _ = Fintype.card (ArmSlot3 scale) := by
      rw [card_flatArmFaces3, card_armSlot3]

/-! ## Singleton batches

A `Movies.Batch` records everything one tile placement contributes at once.
The signature below is a list of *single* events, so we must know that a
confined batch never contains two events.  In three dimensions the cut is a
plane rather than a line, so this is verified rather than inherited: a carrier
face is orthogonal to the arm and its owner sign is fixed by the cell's `x`
coordinate, hence two carrier events of one placement have the same source and
the same direction, and the placement's own direction-injectivity collapses
them.  This is `bondBatch3_events_singleton_of_flat`, proved in the carrier
module; here it is only lifted from a batch to a whole movie. -/

/-- Under flat confinement, every surviving genuine bonded batch is the
canonical singleton batch of its unique event. -/
theorem bondMovie3_batch_eq_ofEvent_of_confined
    (scale : ℕ+) (cut : ℤ) (glue : ATAM.GluePhysics Label)
    (final : ATAM.RawAssembly 3 (ATAM.GluePort Label))
    (window : Geometry.Window 3) {S : ATAM.System 3 Label}
    (placements : List S.Placement)
    (hconfined : MovieConfined3 scale cut
      (Movies.bondMovieOf glue final window placements))
    {batch : Movies.Batch 3 Label}
    (hbatch : batch ∈ Movies.bondMovieOf glue final window placements) :
    ∃ event, batch = Movies.Batch.ofEvent event := by
  rcases (Movies.mem_bondMovieOf_iff glue final window placements batch).mp
      hbatch with ⟨placement, hplacement, hplacementBatch⟩
  have hflat : ∀ event ∈ batch.events,
      event.face ∈ flatArmFaces3 scale cut := by
    intro event hevent
    exact hconfined batch hbatch event hevent
  rcases bondBatch3_events_singleton_of_flat scale cut glue final window
      hplacementBatch hflat with ⟨event, hevents⟩
  have hevent : event ∈ batch.events := by simp [hevents]
  refine ⟨event, ?_⟩
  apply Movies.Batch.ext
  · exact Movies.bondBatch_position_eq_event_source glue final window
      hplacementBatch hevent
  · exact hevents

/-- Reconstruct a confined genuine bond movie from its chronological flat
event list.  Together with the length bound this says the movie is faithfully
described by a list of at most `10 m²` single events. -/
theorem bondMovie3_eq_map_ofEvent_of_confined
    (scale : ℕ+) (cut : ℤ) (glue : ATAM.GluePhysics Label)
    (final : ATAM.RawAssembly 3 (ATAM.GluePort Label))
    (window : Geometry.Window 3) {S : ATAM.System 3 Label}
    (placements : List S.Placement)
    (hconfined : MovieConfined3 scale cut
      (Movies.bondMovieOf glue final window placements)) :
    Movies.bondMovieOf glue final window placements =
      (Movies.eventsOfMovie
        (Movies.bondMovieOf glue final window placements)).map
          Movies.Batch.ofEvent := by
  apply Movies.movie_eq_map_ofEvent
  intro batch hbatch
  exact bondMovie3_batch_eq_ofEvent_of_confined scale cut glue final window
    placements hconfined hbatch

/-! ## The finite signature

The signature of a movie is its chronological list of `(slot, glue)` codes,
padded with `none` up to the carrier capacity.  In three dimensions the
capacity is `Fintype.card (ArmSlot3 m) = 10 m²`; the alphabet of signatures is
finite as soon as the glue alphabet is, which is what feeds the pigeonhole. -/

/-- The finite chronological signature used for pigeonhole selection. -/
noncomputable def flatMovieSignature3 (scale : ℕ+) (cut : ℤ)
    (movie : List (Movies.Batch 3 Label)) :
    PaddedFlatMovieCode (Fintype.card (ArmSlot3 scale)) Label :=
  padMovieEntries
    ((Movies.eventsOfMovie movie).map (flatEventCode3 scale cut))

omit [DecidableEq Label] in
/-- Pointwise code equality recovers equal event lists when both lists lie in
the same carrier.  The code forgets the cut, so this is where carrier
membership is spent: `flatEventCode3_injective_on` turns a normalized slot back
into a physical oriented face. -/
theorem eventList_eq_of_flatEventCode3_eq
    (scale : ℕ+) (cut : ℤ)
    {first second : List (Movies.Event 3 Label)}
    (hfirst : ∀ event ∈ first,
      event.face ∈ flatArmFaces3 scale cut)
    (hsecond : ∀ event ∈ second,
      event.face ∈ flatArmFaces3 scale cut)
    (heq : first.map (flatEventCode3 scale cut) =
      second.map (flatEventCode3 scale cut)) :
    first = second := by
  induction first generalizing second with
  | nil =>
      cases second with
      | nil => rfl
      | cons event rest => simp at heq
  | cons firstEvent firstRest ih =>
      cases second with
      | nil => simp at heq
      | cons secondEvent secondRest =>
          simp only [List.map_cons, List.cons.injEq] at heq
          have hevent : firstEvent = secondEvent :=
            flatEventCode3_injective_on scale cut
              (hfirst firstEvent (by simp))
              (hsecond secondEvent (by simp)) heq.1
          subst secondEvent
          congr
          apply ih
          · intro event heventRest
            exact hfirst event (by simp [heventRest])
          · intro event heventRest
            exact hsecond event (by simp [heventRest])
          · exact heq.2

omit [DecidableEq Label] in
/-- Translating an event at the later cut back by the scale-aligned shift puts
its face in the earlier carrier.  The shift is purely along the arm axis, so
the transverse cross — and hence legality of the macro-height `z ∈ {-1,0,1}` —
is preserved. -/
theorem translated_event3_mem_flatArmFaces3
    (scale : ℕ+) (cut delta : ℤ)
    {event : Movies.Event 3 Label}
    (hface : event.face ∈ flatArmFaces3 scale (cut + delta)) :
    (event.translate
      (-Blocks.scaleVector scale ![delta, 0, 0])).face ∈
        flatArmFaces3 scale cut := by
  let shift := Blocks.scaleVector scale (![delta, 0, 0] : Geometry.Position 3)
  apply (mem_flatArmFaces3_add_cut_iff scale cut delta
    (event.translate (-shift)).face).mp
  simpa [shift] using hface

omit [DecidableEq Label] in
/-- The normalized event code of a later-cut event is the code of that event
translated back into the earlier coordinate frame. -/
theorem flatEventCode3_eq_translated_back
    (scale : ℕ+) (cut delta : ℤ)
    {event : Movies.Event 3 Label}
    (hface : event.face ∈ flatArmFaces3 scale (cut + delta)) :
    flatEventCode3 scale (cut + delta) event =
      flatEventCode3 scale cut
        (event.translate
          (-Blocks.scaleVector scale ![delta, 0, 0])) := by
  let shift := Blocks.scaleVector scale (![delta, 0, 0] : Geometry.Position 3)
  have hback : (event.translate (-shift)).face ∈
      flatArmFaces3 scale cut := by
    simpa [shift] using
      translated_event3_mem_flatArmFaces3 scale cut delta hface
  simpa [shift] using
    flatEventCode3_add_cut scale cut delta (event := event.translate (-shift))
      hback

/-- Equality of finite flat signatures is not merely a collision in an
overapproximation: for genuine confined runs it yields the exact translated
bond-movie equality consumed by the finite splicing theorem.  The proof spends
the length bound (padding is injective only up to capacity `10 m²`), the
carrier membership on both sides, and the singleton-batch reconstruction; the
translation is along the arm axis only, so the two sampled cuts are compared in
a genuinely common frame. -/
theorem flatMovieSignature3_eq_implies_translated_bondMovie_eq
    (scale : ℕ+) (cut delta : ℤ) (glue : ATAM.GluePhysics Label)
    {S : ATAM.System 3 Label}
    {leftStart leftFinal rightStart rightFinal : S.State}
    {leftPlacements rightPlacements : List S.Placement}
    (leftRun : S.PlacementRun leftStart leftPlacements leftFinal)
    (rightRun : S.PlacementRun rightStart rightPlacements rightFinal)
    (leftWindow rightWindow : Geometry.Window 3)
    (hleft : MovieConfined3 scale cut
      (Movies.bondMovieOf glue leftFinal.1 leftWindow leftPlacements))
    (hright : MovieConfined3 scale (cut + delta)
      (Movies.bondMovieOf glue rightFinal.1 rightWindow rightPlacements))
    (hsignature : flatMovieSignature3 scale cut
        (Movies.bondMovieOf glue leftFinal.1 leftWindow leftPlacements) =
      flatMovieSignature3 scale (cut + delta)
        (Movies.bondMovieOf glue rightFinal.1 rightWindow rightPlacements)) :
    Movies.bondMovieOf glue leftFinal.1 leftWindow leftPlacements =
      Movies.translate (-Blocks.scaleVector scale ![delta, 0, 0])
        (Movies.bondMovieOf glue rightFinal.1 rightWindow rightPlacements) := by
  let leftMovie :=
    Movies.bondMovieOf glue leftFinal.1 leftWindow leftPlacements
  let rightMovie :=
    Movies.bondMovieOf glue rightFinal.1 rightWindow rightPlacements
  let leftEvents := Movies.eventsOfMovie leftMovie
  let rightEvents := Movies.eventsOfMovie rightMovie
  let shift := Blocks.scaleVector scale (![delta, 0, 0] : Geometry.Position 3)
  have hleftLength :
      (leftEvents.map (flatEventCode3 scale cut)).length ≤
        Fintype.card (ArmSlot3 scale) := by
    simpa [leftEvents, leftMovie] using
      eventsOfMovie_length_le_card_armSlot3 scale cut glue leftWindow
        leftRun hleft
  have hrightLength :
      (rightEvents.map (flatEventCode3 scale (cut + delta))).length ≤
        Fintype.card (ArmSlot3 scale) := by
    simpa [rightEvents, rightMovie] using
      eventsOfMovie_length_le_card_armSlot3 scale (cut + delta) glue
        rightWindow rightRun hright
  have hentries :
      leftEvents.map (flatEventCode3 scale cut) =
        rightEvents.map (flatEventCode3 scale (cut + delta)) := by
    apply padMovieEntries_injective_of_length_le hleftLength hrightLength
    simpa [flatMovieSignature3, leftEvents, rightEvents,
      leftMovie, rightMovie] using hsignature
  have hleftCarrier : ∀ event ∈ leftEvents,
      event.face ∈ flatArmFaces3 scale cut := by
    intro event hevent
    exact hleft.event_of_mem_eventsOfMovie hevent
  have hrightCarrier : ∀ event ∈ rightEvents,
      event.face ∈ flatArmFaces3 scale (cut + delta) := by
    intro event hevent
    exact hright.event_of_mem_eventsOfMovie hevent
  have hbackCarrier :
      ∀ event ∈ rightEvents.map (Movies.Event.translate (-shift)),
        event.face ∈ flatArmFaces3 scale cut := by
    intro event hevent
    rcases List.mem_map.mp hevent with ⟨source, hsource, rfl⟩
    simpa [shift] using translated_event3_mem_flatArmFaces3 scale cut delta
      (hrightCarrier source hsource)
  have hrightCodes :
      rightEvents.map (flatEventCode3 scale (cut + delta)) =
        (rightEvents.map (Movies.Event.translate (-shift))).map
          (flatEventCode3 scale cut) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro event hevent
    simpa [Function.comp_apply, shift] using
      flatEventCode3_eq_translated_back scale cut delta
        (hrightCarrier event hevent)
  have hevents : leftEvents =
      rightEvents.map (Movies.Event.translate (-shift)) := by
    apply eventList_eq_of_flatEventCode3_eq scale cut
      hleftCarrier hbackCarrier
    exact hentries.trans hrightCodes
  have hleftMovie : leftMovie = leftEvents.map Movies.Batch.ofEvent := by
    simpa [leftMovie, leftEvents] using
      bondMovie3_eq_map_ofEvent_of_confined scale cut glue leftFinal.1
        leftWindow leftPlacements hleft
  have hrightMovie : rightMovie = rightEvents.map Movies.Batch.ofEvent := by
    simpa [rightMovie, rightEvents] using
      bondMovie3_eq_map_ofEvent_of_confined scale (cut + delta) glue
        rightFinal.1 rightWindow rightPlacements hright
  change leftMovie = Movies.translate (-shift) rightMovie
  rw [hleftMovie, hrightMovie]
  unfold Movies.translate
  calc
    leftEvents.map Movies.Batch.ofEvent =
        (rightEvents.map (Movies.Event.translate (-shift))).map
          Movies.Batch.ofEvent :=
      congrArg (List.map Movies.Batch.ofEvent) hevents
    _ = (rightEvents.map Movies.Batch.ofEvent).map
        (Movies.Batch.translate (-shift)) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro event _hevent
      simp [Function.comp_apply]

/-! ## Sampling cuts and pigeonhole

`Negative.sampledCut base i = base + 3 * i` places the sampled macroblock cuts
three macroblocks apart.  It mentions no dimension at all, so it is reused
verbatim rather than restated here; the margin `3` is what the later
double-window construction needs on both sides of a cut, and that requirement
is the same in three dimensions because the cut plane is still orthogonal to
the arm and the windows are still separated along the arm axis. -/

/-- Finite signature alphabet for a scale-`m` flat cut of the three-dimensional
simulator.  Its chronological length is the dimension-three capacity `10 m²`,
not the planar `6 m`. -/
abbrev FlatMovieSignatureCode3 (scale : ℕ+) (Label : Type*) :=
  PaddedFlatMovieCode (Fintype.card (ArmSlot3 scale)) Label

/-!
The pigeonhole selection over this alphabet is deliberately NOT stated here.
Counting against `Fintype.card (FlatMovieSignatureCode3 scale Label)` would
require a finiteness assumption on the ambient glue-label type, which for a
negative theorem is a proper weakening: it would leave simulators over an
infinite label type unrefuted.  The selection step therefore lives in
`Tile.Negative.ThreeD.FiniteAlphabet`, which draws its finite alphabet from the
system's own `tileSet` instead, and it is that version — never an ambient
`Fintype` one — which the reachable chain uses.
-/

end ThreeD
end Negative
end Tile
