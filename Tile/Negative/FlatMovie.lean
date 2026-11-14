/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.FlatInterface

@[expose] public section


/-!
# Finite signatures for confined flat-arm bond movies

This module connects the geometric `6m` carrier to the chronological bond
movie used by the splicing theorem.  The connection is proof-producing:
confinement puts every event in the explicit carrier, genuine placement runs
make the oriented faces duplicate-free, and flatness makes every surviving
batch a singleton.  The resulting padded signature is therefore injective on
the movies that occur in the negative construction.
-/

namespace Tile
namespace Negative

open Witness.T18

variable {Label : Type*} [DecidableEq Label]

/-- Every event of a movie lies in the exact physical carrier of one flat
bottom-arm cut. -/
def MovieConfined (scale : ℕ+) (cut : ℤ)
    (movie : List (Movies.Batch 2 Label)) : Prop :=
  ∀ batch ∈ movie, ∀ event ∈ batch.events,
    event.face ∈ flatArmFaces scale cut

namespace MovieConfined

omit [DecidableEq Label] in
theorem event_of_mem_eventsOfMovie {scale : ℕ+} {cut : ℤ}
    {movie : List (Movies.Batch 2 Label)}
    (hconfined : MovieConfined scale cut movie)
    {event : Movies.Event 2 Label}
    (hevent : event ∈ Movies.eventsOfMovie movie) :
    event.face ∈ flatArmFaces scale cut := by
  rcases List.mem_flatMap.mp hevent with ⟨batch, hbatch, heventBatch⟩
  exact hconfined batch hbatch event heventBatch

end MovieConfined

/-- A confined genuine bond movie has at most one event per carrier slot. -/
theorem eventsOfMovie_length_le_card_armSlot2
    (scale : ℕ+) (cut : ℤ) (glue : ATAM.GluePhysics Label)
    (window : Geometry.Window 2) {S : ATAM.System 2 Label}
    {start final : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements final)
    (hconfined : MovieConfined scale cut
      (Movies.bondMovieOf glue final.1 window placements)) :
    (Movies.eventsOfMovie
      (Movies.bondMovieOf glue final.1 window placements)).length ≤
        Fintype.card (ArmSlot2 scale) := by
  let movie := Movies.bondMovieOf glue final.1 window placements
  have hnodup : (Movies.facesOfMovie movie).Nodup := by
    exact Movies.facesOfMovie_bondMovieOf_nodup glue window run
  have hsubset : (Movies.facesOfMovie movie).toFinset ⊆
      flatArmFaces scale cut := by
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
    _ = (Movies.facesOfMovie movie).toFinset.card := by
      exact (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (flatArmFaces scale cut).card := Finset.card_le_card hsubset
    _ = Fintype.card (ArmSlot2 scale) := by
      rw [card_flatArmFaces, card_armSlot2]

/-- Under flat confinement, every surviving genuine bonded batch is the
canonical singleton batch of its unique event. -/
theorem bondMovie_batch_eq_ofEvent_of_confined
    (scale : ℕ+) (cut : ℤ) (glue : ATAM.GluePhysics Label)
    (final : ATAM.RawAssembly 2 (ATAM.GluePort Label))
    (window : Geometry.Window 2) {S : ATAM.System 2 Label}
    (placements : List S.Placement)
    (hconfined : MovieConfined scale cut
      (Movies.bondMovieOf glue final window placements))
    {batch : Movies.Batch 2 Label}
    (hbatch : batch ∈ Movies.bondMovieOf glue final window placements) :
    ∃ event, batch = Movies.Batch.ofEvent event := by
  rcases (Movies.mem_bondMovieOf_iff glue final window placements batch).mp
      hbatch with ⟨placement, hplacement, hplacementBatch⟩
  have hflat : ∀ event ∈ batch.events,
      event.face ∈ flatArmFaces scale cut := by
    intro event hevent
    exact hconfined batch hbatch event hevent
  rcases bondBatch_events_singleton_of_flat scale cut glue final window
      hplacementBatch hflat with ⟨event, hevents⟩
  have hevent : event ∈ batch.events := by simp [hevents]
  refine ⟨event, ?_⟩
  apply Movies.Batch.ext
  · exact Movies.bondBatch_position_eq_event_source glue final window
      hplacementBatch hevent
  · exact hevents

/-- Reconstruct a confined genuine bond movie from its chronological flat
event list. -/
theorem bondMovie_eq_map_ofEvent_of_confined
    (scale : ℕ+) (cut : ℤ) (glue : ATAM.GluePhysics Label)
    (final : ATAM.RawAssembly 2 (ATAM.GluePort Label))
    (window : Geometry.Window 2) {S : ATAM.System 2 Label}
    (placements : List S.Placement)
    (hconfined : MovieConfined scale cut
      (Movies.bondMovieOf glue final window placements)) :
    Movies.bondMovieOf glue final window placements =
      (Movies.eventsOfMovie
        (Movies.bondMovieOf glue final window placements)).map
          Movies.Batch.ofEvent := by
  apply Movies.movie_eq_map_ofEvent
  intro batch hbatch
  exact bondMovie_batch_eq_ofEvent_of_confined scale cut glue final window
    placements hconfined hbatch

/-- The finite chronological signature used for pigeonhole selection. -/
noncomputable def flatMovieSignature (scale : ℕ+) (cut : ℤ)
    (movie : List (Movies.Batch 2 Label)) :
    PaddedFlatMovieCode (Fintype.card (ArmSlot2 scale)) Label :=
  padMovieEntries
    ((Movies.eventsOfMovie movie).map (flatEventCode scale cut))

omit [DecidableEq Label] in
/-- Pointwise code equality recovers equal event lists when both lists lie in
the same carrier. -/
theorem eventList_eq_of_flatEventCode_eq
    (scale : ℕ+) (cut : ℤ)
    {first second : List (Movies.Event 2 Label)}
    (hfirst : ∀ event ∈ first,
      event.face ∈ flatArmFaces scale cut)
    (hsecond : ∀ event ∈ second,
      event.face ∈ flatArmFaces scale cut)
    (heq : first.map (flatEventCode scale cut) =
      second.map (flatEventCode scale cut)) :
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
            flatEventCode_injective_on scale cut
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
/-- Translating an event at the later cut back by the scale-aligned shift
puts its face in the earlier carrier. -/
theorem translated_event_mem_flatArmFaces
    (scale : ℕ+) (cut delta : ℤ)
    {event : Movies.Event 2 Label}
    (hface : event.face ∈ flatArmFaces scale (cut + delta)) :
    (event.translate
      (-Blocks.scaleVector scale (point delta 0))).face ∈
        flatArmFaces scale cut := by
  let shift := Blocks.scaleVector scale (point delta 0)
  apply (mem_flatArmFaces_add_cut_iff scale cut delta
    (event.translate (-shift)).face).mp
  simpa [shift] using hface

omit [DecidableEq Label] in
/-- The normalized event code of a later-cut event is the code of that event
translated back into the earlier coordinate frame. -/
theorem flatEventCode_eq_translated_back
    (scale : ℕ+) (cut delta : ℤ)
    {event : Movies.Event 2 Label}
    (hface : event.face ∈ flatArmFaces scale (cut + delta)) :
    flatEventCode scale (cut + delta) event =
      flatEventCode scale cut
        (event.translate
          (-Blocks.scaleVector scale (point delta 0))) := by
  let shift := Blocks.scaleVector scale (point delta 0)
  have hback : (event.translate (-shift)).face ∈
      flatArmFaces scale cut := by
    simpa [shift] using
      translated_event_mem_flatArmFaces scale cut delta hface
  simpa [shift] using
    flatEventCode_add_cut scale cut delta (event := event.translate (-shift))
      hback

/-- Equality of finite flat signatures is not merely a collision in an
overapproximation: for genuine confined runs it yields the exact translated
bond-movie equality consumed by the finite splicing theorem. -/
theorem flatMovieSignature_eq_implies_translated_bondMovie_eq
    (scale : ℕ+) (cut delta : ℤ) (glue : ATAM.GluePhysics Label)
    {S : ATAM.System 2 Label}
    {leftStart leftFinal rightStart rightFinal : S.State}
    {leftPlacements rightPlacements : List S.Placement}
    (leftRun : S.PlacementRun leftStart leftPlacements leftFinal)
    (rightRun : S.PlacementRun rightStart rightPlacements rightFinal)
    (leftWindow rightWindow : Geometry.Window 2)
    (hleft : MovieConfined scale cut
      (Movies.bondMovieOf glue leftFinal.1 leftWindow leftPlacements))
    (hright : MovieConfined scale (cut + delta)
      (Movies.bondMovieOf glue rightFinal.1 rightWindow rightPlacements))
    (hsignature : flatMovieSignature scale cut
        (Movies.bondMovieOf glue leftFinal.1 leftWindow leftPlacements) =
      flatMovieSignature scale (cut + delta)
        (Movies.bondMovieOf glue rightFinal.1 rightWindow rightPlacements)) :
    Movies.bondMovieOf glue leftFinal.1 leftWindow leftPlacements =
      Movies.translate (-Blocks.scaleVector scale (point delta 0))
        (Movies.bondMovieOf glue rightFinal.1 rightWindow rightPlacements) := by
  let leftMovie :=
    Movies.bondMovieOf glue leftFinal.1 leftWindow leftPlacements
  let rightMovie :=
    Movies.bondMovieOf glue rightFinal.1 rightWindow rightPlacements
  let leftEvents := Movies.eventsOfMovie leftMovie
  let rightEvents := Movies.eventsOfMovie rightMovie
  let shift := Blocks.scaleVector scale (point delta 0)
  have hleftLength :
      (leftEvents.map (flatEventCode scale cut)).length ≤
        Fintype.card (ArmSlot2 scale) := by
    simpa [leftEvents, leftMovie] using
      eventsOfMovie_length_le_card_armSlot2 scale cut glue leftWindow
        leftRun hleft
  have hrightLength :
      (rightEvents.map (flatEventCode scale (cut + delta))).length ≤
        Fintype.card (ArmSlot2 scale) := by
    simpa [rightEvents, rightMovie] using
      eventsOfMovie_length_le_card_armSlot2 scale (cut + delta) glue
        rightWindow rightRun hright
  have hentries :
      leftEvents.map (flatEventCode scale cut) =
        rightEvents.map (flatEventCode scale (cut + delta)) := by
    apply padMovieEntries_injective_of_length_le hleftLength hrightLength
    simpa [flatMovieSignature, leftEvents, rightEvents,
      leftMovie, rightMovie] using hsignature
  have hleftCarrier : ∀ event ∈ leftEvents,
      event.face ∈ flatArmFaces scale cut := by
    intro event hevent
    exact hleft.event_of_mem_eventsOfMovie hevent
  have hrightCarrier : ∀ event ∈ rightEvents,
      event.face ∈ flatArmFaces scale (cut + delta) := by
    intro event hevent
    exact hright.event_of_mem_eventsOfMovie hevent
  have hbackCarrier :
      ∀ event ∈ rightEvents.map (Movies.Event.translate (-shift)),
        event.face ∈ flatArmFaces scale cut := by
    intro event hevent
    rcases List.mem_map.mp hevent with ⟨source, hsource, rfl⟩
    simpa [shift] using translated_event_mem_flatArmFaces scale cut delta
      (hrightCarrier source hsource)
  have hrightCodes :
      rightEvents.map (flatEventCode scale (cut + delta)) =
        (rightEvents.map (Movies.Event.translate (-shift))).map
          (flatEventCode scale cut) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro event hevent
    simpa [Function.comp_apply, shift] using
      flatEventCode_eq_translated_back scale cut delta
        (hrightCarrier event hevent)
  have hevents : leftEvents =
      rightEvents.map (Movies.Event.translate (-shift)) := by
    apply eventList_eq_of_flatEventCode_eq scale cut
      hleftCarrier hbackCarrier
    exact hentries.trans hrightCodes
  have hleftMovie : leftMovie = leftEvents.map Movies.Batch.ofEvent := by
    simpa [leftMovie, leftEvents] using
      bondMovie_eq_map_ofEvent_of_confined scale cut glue leftFinal.1
        leftWindow leftPlacements hleft
  have hrightMovie : rightMovie = rightEvents.map Movies.Batch.ofEvent := by
    simpa [rightMovie, rightEvents] using
      bondMovie_eq_map_ofEvent_of_confined scale (cut + delta) glue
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

/-- Macroblock cut sampled in one fixed residue class. -/
def sampledCut (base : ℤ) (index : ℕ) : ℤ :=
  base + 3 * index

/-- Finite signature alphabet for a scale-`m` flat cut. -/
abbrev FlatMovieSignatureCode (scale : ℕ+) (Label : Type*) :=
  PaddedFlatMovieCode (Fintype.card (ArmSlot2 scale)) Label

/-- Among one more sampled cuts than there are finite signatures, two genuine
confined bond movies agree after normalizing the later cut back to the earlier
one.  Sampling every third cut supplies the geometric separation required by
the later double-window construction. -/
theorem exists_repeated_translated_flatBondMovie
    [Fintype Label] (scale : ℕ+) (base : ℤ)
    (glue : ATAM.GluePhysics Label) {S : ATAM.System 2 Label}
    {start final : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements final)
    (windows : Fin
      (Fintype.card (FlatMovieSignatureCode scale Label) + 1) →
        Geometry.Window 2)
    (hconfined : ∀ index : Fin
        (Fintype.card (FlatMovieSignatureCode scale Label) + 1),
      MovieConfined scale (sampledCut base index)
        (Movies.bondMovieOf glue final.1 (windows index) placements)) :
    ∃ first second : Fin
        (Fintype.card (FlatMovieSignatureCode scale Label) + 1),
      first < second ∧
        3 ≤ sampledCut base second - sampledCut base first ∧
          sampledCut base second - sampledCut base first =
            3 * ((second : ℕ) - (first : ℕ)) ∧
          Movies.bondMovieOf glue final.1 (windows first) placements =
            Movies.translate
              (-Blocks.scaleVector scale
                (point
                  (sampledCut base second - sampledCut base first) 0))
              (Movies.bondMovieOf glue final.1 (windows second) placements) := by
  let signature : Fin
      (Fintype.card (FlatMovieSignatureCode scale Label) + 1) →
        FlatMovieSignatureCode scale Label :=
    fun index => flatMovieSignature scale (sampledCut base index)
      (Movies.bondMovieOf glue final.1 (windows index) placements)
  rcases repeated_every_third signature base with
    ⟨first, second, hlt, hsignature, hgap, hdelta⟩
  let delta := sampledCut base second - sampledCut base first
  have hcut : sampledCut base first + delta = sampledCut base second := by
    simp [delta]
  have hright : MovieConfined scale (sampledCut base first + delta)
      (Movies.bondMovieOf glue final.1 (windows second) placements) := by
    rw [hcut]
    exact hconfined second
  have hmovie := flatMovieSignature_eq_implies_translated_bondMovie_eq
    scale (sampledCut base first) delta glue run run
    (windows first) (windows second) (hconfined first) hright
    (by simpa [signature, hcut] using hsignature)
  exact ⟨first, second, hlt, by simpa [sampledCut] using hgap,
    by simpa [sampledCut] using hdelta, by simpa [delta] using hmovie⟩

end Negative
end Tile
