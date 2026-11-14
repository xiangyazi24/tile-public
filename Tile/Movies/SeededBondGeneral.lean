/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Movies.BondGeneral

/-!
# Corollary 3.4 without seed-boundary clearance

`BondGeneral` proves Corollary 3.4 of Meunier et al. (long edition, p. 17,
"The statement of Lemma 3.3 holds if the window movies `M_{α,w}` and
`M_{β,w'}` are replaced by their bond-forming submovies") for finite and
infinite assembly sequences, under the seed-boundary clearance
`SeedBondClear` used by the finite corollary in `Splice.lean`.  The printed
corollary has no such premise.  This module removes it, in the same way that
`SeededSplice` removes it from Lemma 3.3: the movie also records, at time
zero, the glues of seed tiles on the window, filtered here to those that
eventually form positive bonds (`bondedSeedEvents`).

The bond-forming submovie of a history is thus the pair (bonded time-zero seed
glues, bonded placement batches), each filtered against the history's
complete result.  `SeededBondAgree` asks that the two seed parts agree after
translation and that the placement parts have the same finite prefixes after
translation.  Then both natural-frame hybrids are producible, for every
combination of finite and infinite sequences (`seededBondWindowMovieLemma`).

The stage argument is the seeded form of `bondTrace_eq_translate_of_later`:
a face is bonded at a stage exactly when its mate event is a seed event or a
placement event of that stage (`eventuallyBonded_iff_seededMovie_hasMateEvent`),
and a mate of an eventually bonded event is itself eventually bonded, so it
survives the filter against the complete result.
-/

namespace Tile
namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## Mates of bonded events -/

/-- The mate of an eventually bonded event is eventually bonded once its own
tile carries the matching glue. -/
theorem eventuallyBonded_of_mate (glue : GluePhysics Label)
    {final : RawAssembly d (GluePort Label)} {event mate : Event d Label}
    (hbonded : EventuallyBonded glue final event)
    (hsource : mate.source = event.face.neighbor)
    (hdirection : mate.direction = event.direction.opposite)
    (htile : ∃ tile, final mate.source = some tile ∧
      tile mate.direction = some mate.label) :
    EventuallyBonded glue final mate := by
  rw [eventuallyBonded_iff] at hbonded ⊢
  have hface : mate.face = event.face.mate := by
    apply Geometry.Face.ext
    · simp [Event.face, hsource]
    · simp [Event.face, hdirection, Geometry.Face.mate]
  refine ⟨?_, ?_⟩
  · show 0 < faceStrength glue.interactionLaw final mate.face
    rw [hface, faceStrength_mate]
    exact hbonded.1
  · obtain ⟨tile, hfinal, hport⟩ := htile
    rw [hfinal]
    exact hport

/-- A generated placement event carries the final tile's glue. -/
theorem final_port_of_mem_movieOf (S : System d Label)
    {start final : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements final)
    (window : Geometry.Window d)
    {batch : Batch d Label} (hbatch : batch ∈ movieOf placements window)
    {event : Event d Label} (hevent : event ∈ batch.events) :
    ∃ tile, final.1 event.source = some tile ∧
      tile event.direction = some event.label := by
  rcases (mem_movieOf_iff placements window batch).mp hbatch with
    ⟨placement, hplacement, hgenerated⟩
  have hdata := (mem_eventsOf_iff window placement.position placement.tile
    event).mp (event_of_nonemptyBatchOf_eq_some window placement.position
      placement.tile hgenerated hevent)
  refine ⟨placement.tile, ?_, hdata.1⟩
  rw [hdata.2.1]
  exact run.final_value_of_mem S hplacement

/-! ## Seed mates -/

/-- A positive mate of `event` among a finite set of time-zero seed events. -/
def SeedMate (glue : GluePhysics Label) (seedSet : Finset (Event d Label))
    (event : Event d Label) : Prop :=
  0 < glue.strength event.label ∧
    ∃ mate ∈ seedSet, mate.source = event.face.neighbor ∧
      mate.direction = event.direction.opposite ∧ mate.label = event.label

omit [DecidableEq Label] in
/-- The seeded mate test splits into a seed mate or a placement mate. -/
theorem seededHasMateEvent_iff (glue : GluePhysics Label)
    (seedSet : Finset (Event d Label)) (movie : List (Batch d Label))
    (event : Event d Label) :
    SeededMovie.HasMateEvent glue ⟨seedSet, movie⟩ event ↔
      SeedMate glue seedSet event ∨ HasMateEvent glue movie event := by
  constructor
  · rintro ⟨hstrength, mate, hmate, hsource, hdirection, hlabel⟩
    rcases hmate with hseed | ⟨batch, hbatch, hmateBatch⟩
    · exact Or.inl ⟨hstrength, mate, hseed, hsource, hdirection, hlabel⟩
    · exact Or.inr ⟨hstrength, batch, hbatch, mate, hmateBatch, hsource,
        hdirection, hlabel⟩
  · rintro (⟨hstrength, mate, hseed, hsource, hdirection, hlabel⟩ |
      ⟨hstrength, batch, hbatch, mate, hmateBatch, hsource, hdirection,
        hlabel⟩)
    · exact ⟨hstrength, mate, Or.inl hseed, hsource, hdirection, hlabel⟩
    · exact ⟨hstrength, mate, Or.inr ⟨batch, hbatch, hmateBatch⟩, hsource,
        hdirection, hlabel⟩

/-- Clearance-free stage characterization of bonding, split by mate kind. -/
theorem eventuallyBonded_iff_seedMate_or_hasMate (S : System d Label)
    {final : S.State} {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements final)
    (window : Geometry.Window d)
    {batch : Batch d Label} (hbatch : batch ∈ movieOf placements window)
    {event : Event d Label} (hevent : event ∈ batch.events) :
    EventuallyBonded S.glue final.1 event ↔
      SeedMate S.glue (seedEvents S.seed S.seed_finite window) event ∨
        HasMateEvent S.glue (movieOf placements window) event :=
  (eventuallyBonded_iff_seededMovie_hasMateEvent S run window hbatch
    hevent).trans (seededHasMateEvent_iff S.glue
      (seedEvents S.seed S.seed_finite window) (movieOf placements window)
      event)

omit [DecidableEq Label] in
/-- Translating a seed set and the queried event together. -/
theorem seedMate_translate_iff (glue : GluePhysics Label)
    (v : Geometry.Position d) {first second : Finset (Event d Label)}
    (hsets : ∀ x : Event d Label, x.translate v ∈ first ↔ x ∈ second)
    (event : Event d Label) :
    SeedMate glue first (event.translate v) ↔ SeedMate glue second event := by
  constructor
  · rintro ⟨hstrength, mate, hmate, hsource, hdirection, hlabel⟩
    have hback : (mate.translate (-v)).translate v = mate :=
      Event.translate_neg_left v mate
    refine ⟨by simpa using hstrength, mate.translate (-v),
      (hsets _).mp (by rw [hback]; exact hmate), ?_, ?_, ?_⟩
    · have hsrc : ((mate.translate (-v)).translate v).source =
          (event.translate v).face.neighbor := by
        rw [hback]
        exact hsource
      rw [Event.translate_source, Event.face_translate,
        Geometry.Face.translate_neighbor] at hsrc
      have h := congrArg (Geometry.Position.translate (-v)) hsrc
      simpa using h
    · rw [Event.translate_direction, hdirection, Event.translate_direction]
    · rw [Event.translate_label, hlabel, Event.translate_label]
  · rintro ⟨hstrength, mate, hmate, hsource, hdirection, hlabel⟩
    refine ⟨by simpa using hstrength, mate.translate v, (hsets mate).mpr hmate,
      ?_, ?_, ?_⟩
    · rw [Event.translate_source, hsource, Event.face_translate,
        Geometry.Face.translate_neighbor]
    · rw [Event.translate_direction, hdirection, Event.translate_direction]
    · rw [Event.translate_label, hlabel, Event.translate_label]

/-! ## Bonded time-zero seed events -/

/-- The time-zero seed glues on a window that eventually form positive bonds
in `final`: the seed part of the bond-forming submovie. -/
noncomputable def bondedSeedEvents (S : System d Label)
    (final : RawAssembly d (GluePort Label)) (window : Geometry.Window d) :
    Finset (Event d Label) :=
  (seedEvents S.seed S.seed_finite window).filter
    (fun event => eventuallyBondedB S.glue final event = true)

theorem mem_bondedSeedEvents_iff (S : System d Label)
    (final : RawAssembly d (GluePort Label)) (window : Geometry.Window d)
    (event : Event d Label) :
    event ∈ bondedSeedEvents S final window ↔
      event ∈ seedEvents S.seed S.seed_finite window ∧
        EventuallyBonded S.glue final event := by
  unfold bondedSeedEvents
  rw [Finset.mem_filter]
  rfl

/-- Filtering the seed events against a later assembly keeps every seed mate
of a placement event. -/
theorem seedMate_bondedSeedEvents_iff (S : System d Label)
    {final : S.State} {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements final)
    (window : Geometry.Window d) {later : RawAssembly d (GluePort Label)}
    (hlater : Configuration.IsSubconfiguration final.1 later)
    {batch : Batch d Label} (hbatch : batch ∈ movieOf placements window)
    {event : Event d Label} (hevent : event ∈ batch.events) :
    SeedMate S.glue (bondedSeedEvents S later window) event ↔
      SeedMate S.glue (seedEvents S.seed S.seed_finite window) event := by
  constructor
  · rintro ⟨hstrength, mate, hmate, hsource, hdirection, hlabel⟩
    exact ⟨hstrength, mate, ((mem_bondedSeedEvents_iff S later window
      mate).mp hmate).1, hsource, hdirection, hlabel⟩
  · rintro ⟨hstrength, mate, hmate, hsource, hdirection, hlabel⟩
    have hbonded : EventuallyBonded S.glue final.1 event :=
      (eventuallyBonded_iff_seedMate_or_hasMate S run window hbatch
        hevent).mpr (Or.inl ⟨hstrength, mate, hmate, hsource, hdirection,
          hlabel⟩)
    obtain ⟨tile, hseedTile, hport, _⟩ :=
      seedEvent_sound S.seed S.seed_finite window hmate
    have hseedFinal : Configuration.IsSubconfiguration S.seed final.1 :=
      run.isSubconfiguration S
    have hmateBonded : EventuallyBonded S.glue later mate :=
      eventuallyBonded_of_mate S.glue
        (eventuallyBonded_mono S.glue hlater hbonded) hsource hdirection
        ⟨tile, hlater _ _ (hseedFinal _ _ hseedTile), hport⟩
    exact ⟨hstrength, mate,
      (mem_bondedSeedEvents_iff S later window mate).mpr ⟨hmate, hmateBonded⟩,
      hsource, hdirection, hlabel⟩

/-- Clearance-free form of `hasMateEvent_bondTrace_iff`. -/
theorem hasMateEvent_bondTrace_iff_of_seeded (S : System d Label)
    {final : S.State} {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements final)
    (window : Geometry.Window d) {later : RawAssembly d (GluePort Label)}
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
    have hbonded : EventuallyBonded S.glue final.1 event :=
      (eventuallyBonded_iff_seedMate_or_hasMate S run window hbatch
        hevent).mpr (Or.inr ⟨hstrength, mateBatch, hmateBatch, mate, hmate,
          hsource, hdirection, hlabel⟩)
    obtain ⟨tile, hfinal, hport⟩ :=
      final_port_of_mem_movieOf S run window hmateBatch hmate
    have hmateBonded : EventuallyBonded S.glue later mate :=
      eventuallyBonded_of_mate S.glue
        (eventuallyBonded_mono S.glue hlater hbonded) hsource hdirection
        ⟨tile, hlater _ _ hfinal, hport⟩
    rcases exists_mem_bondTrace_of_bonded S.glue later hmateBatch hmate
        hmateBonded with ⟨filtered, hfiltered, hmateFiltered⟩
    exact ⟨hstrength, filtered, hfiltered, mate, hmateFiltered, hsource,
      hdirection, hlabel⟩

/-- **Seeded stage bond movies from complete bond movies.**  The
clearance-free form of `bondTrace_eq_translate_of_later`: the bonded seed
parts (against the complete results) also agree after translation. -/
theorem bondTrace_eq_translate_of_later_seeded (S : System d Label)
    {leftFinal rightFinal : S.State}
    {leftPlacements rightPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (leftWindow rightWindow : Geometry.Window d) (v : Geometry.Position d)
    {leftLater rightLater : RawAssembly d (GluePort Label)}
    (hleftLater : Configuration.IsSubconfiguration leftFinal.1 leftLater)
    (hrightLater : Configuration.IsSubconfiguration rightFinal.1 rightLater)
    (hseed : ∀ x : Event d Label,
      x.translate v ∈ bondedSeedEvents S leftLater leftWindow ↔
        x ∈ bondedSeedEvents S rightLater rightWindow)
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
        SeedMate S.glue (seedEvents S.seed S.seed_finite leftWindow)
            (event.translate v) ∨
          HasMateEvent S.glue (movieOf leftPlacements leftWindow)
            (event.translate v) :=
      eventuallyBonded_iff_seedMate_or_hasMate S leftRun leftWindow hleftFull
        hleftEvent
    _ ↔ SeedMate S.glue (bondedSeedEvents S leftLater leftWindow)
            (event.translate v) ∨
          HasMateEvent S.glue
            (bondTrace S.glue leftLater (movieOf leftPlacements leftWindow))
            (event.translate v) :=
      or_congr
        (seedMate_bondedSeedEvents_iff S leftRun leftWindow hleftLater
          hleftFull hleftEvent).symm
        (hasMateEvent_bondTrace_iff_of_seeded S leftRun leftWindow hleftLater
          hleftFull hleftEvent).symm
    _ ↔ SeedMate S.glue (bondedSeedEvents S rightLater rightWindow) event ∨
          HasMateEvent S.glue
            (bondTrace S.glue rightLater (movieOf rightPlacements rightWindow))
            event := by
      rw [hfull]
      exact or_congr (seedMate_translate_iff S.glue v hseed event)
        (hasMateEvent_translate_iff S.glue v _ event)
    _ ↔ SeedMate S.glue (seedEvents S.seed S.seed_finite rightWindow) event ∨
          HasMateEvent S.glue (movieOf rightPlacements rightWindow) event :=
      or_congr
        (seedMate_bondedSeedEvents_iff S rightRun rightWindow hrightLater
          hrightFull hrightEvent)
        (hasMateEvent_bondTrace_iff_of_seeded S rightRun rightWindow
          hrightLater hrightFull hrightEvent)
    _ ↔ EventuallyBonded S.glue rightFinal.1 event :=
      (eventuallyBonded_iff_seedMate_or_hasMate S rightRun rightWindow
        hrightFull hrightEvent).symm

/-- A bonded source-seed endpoint whose translate is a target seed event is
matched in the sense of the finite scheduler. -/
theorem seedEndpointMatch_of_bondedSeedEvents (S : System d Label)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (sourceFinal : S.State) {later : RawAssembly d (GluePort Label)}
    (hlater : Configuration.IsSubconfiguration sourceFinal.1 later)
    (hseed : ∀ event, event ∈ bondedSeedEvents S later window →
      event.translate translation ∈
        seedEvents S.seed S.seed_finite (window.translate translation)) :
    SeedEndpointMatch S window translation sourceFinal := by
  intro q sourceTile direction hsourceFinal hboundary hpositive hsourceSeed
  rcases exists_label_of_positiveBond S.glue sourceFinal.1
      (Geometry.Face.based q direction) hpositive with
    ⟨observedSource, _neighborTile, label, hobservedSource, _hneighbor,
      hsourcePort, _hneighborPort, _hstrength⟩
  have hobservedAtQ : sourceFinal.1 q = some observedSource := by
    simpa using hobservedSource
  have hsourceTile : observedSource = sourceTile :=
    Configuration.value_unique hobservedAtQ hsourceFinal
  subst observedSource
  let sourceEvent : Event d Label := ⟨q, direction, label⟩
  have hsourceEvent : sourceEvent ∈
      seedEvents S.seed S.seed_finite window := by
    apply seedEvent_complete S.seed S.seed_finite window sourceEvent
      sourceTile hsourceSeed hsourcePort
    simpa [sourceEvent, Event.face] using hboundary
  have hsourceBonded : EventuallyBonded S.glue later sourceEvent := by
    rw [eventuallyBonded_iff]
    refine ⟨hpositive.mono hlater, ?_⟩
    have hlaterSource : later sourceEvent.source = some sourceTile :=
      hlater q sourceTile hsourceFinal
    rw [hlaterSource]
    exact hsourcePort
  have htarget := hseed sourceEvent
    ((mem_bondedSeedEvents_iff S later window sourceEvent).mpr
      ⟨hsourceEvent, hsourceBonded⟩)
  rcases seedEvent_sound S.seed S.seed_finite
      (window.translate translation) htarget with
    ⟨targetTile, htargetSeed, htargetPort, _htargetBoundary⟩
  exact ⟨targetTile, htargetSeed, htargetPort.trans hsourcePort.symm⟩

/-! ## The seeded staged scheduler -/

/-- Agreement of the seeded bond-forming submovies of two staged histories:
the bonded time-zero seed glues agree after translation, and the bonded
placement batches have the same finite prefixes after translation. -/
structure SeededBondAgree {S : System d Label} (left right : StagedHistory S)
    (window : Geometry.Window d) (translation : Geometry.Position d) :
    Prop where
  seed : ∀ x : Event d Label,
    x.translate (-translation) ∈ bondedSeedEvents S left.limitRaw window ↔
      x ∈ bondedSeedEvents S right.limitRaw (window.translate translation)
  placements : BondPrefixesAgree left right window
    (window.translate translation) translation

/-- One clearance-free finite splice block between synchronized stages. -/
theorem seededStagedSplice_step {S : System d Label}
    (left right : StagedHistory S)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (hagree : SeededBondAgree left right window translation)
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
  have hfull := bondTrace_eq_translate_of_later_seeded S (left.run i')
    (right.run j') window (window.translate translation) (-translation)
    (left.state_le_limitRaw i') (right.state_le_limitRaw j') hagree.seed
    hlater List.prefix_rfl List.prefix_rfl hlater
  have hprefix := bondTrace_eq_translate_of_later_seeded S (left.run i')
    (right.run j') window (window.translate translation) (-translation)
    (left.state_le_limitRaw i') (right.state_le_limitRaw j') hagree.seed
    hlater (left.placements_stepFamily.mono hi)
    (right.placements_stepFamily.mono hj) hearlier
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
  have hwindow : (window.translate translation).translate (-translation) =
      window := by
    ext p
    simp [Geometry.Window.translate]
  have hmatchLeft : SeedEndpointMatch S window translation (left.state i') :=
    seedEndpointMatch_of_bondedSeedEvents S window translation (left.state i')
      (left.state_le_limitRaw i') (by
        intro event hevent
        have h := (hagree.seed (event.translate translation)).mp
          (by rw [Event.translate_neg]; exact hevent)
        exact ((mem_bondedSeedEvents_iff S _ _ _).mp h).1)
  have hmatchRight : SeedEndpointMatch S (window.translate translation)
      (-translation) (right.state j') :=
    seedEndpointMatch_of_bondedSeedEvents S (window.translate translation)
      (-translation) (right.state j') (right.state_le_limitRaw j') (by
        intro event hevent
        rw [hwindow]
        have h := (hagree.seed event).mpr hevent
        exact ((mem_bondedSeedEvents_iff S _ _ _).mp h).1)
  exact finiteSplice_from_with_seedInterface S window translation
    (left.run i') (right.run j') leftSuffix rightSuffix hglobal hremaining
    hmatchLeft hmatchRight
    (fun {_} hseed => seedEndpointTransfer_of_targetSeed S window translation
      (left.state i') _ hseed)
    (fun {_} hseed => seedEndpointTransfer_of_targetSeed S
      (window.translate translation) (-translation) (right.state j') _ hseed)
    (left.seed_le_state i) (right.seed_le_state j) hhybrid

/-- Seeded bond-submovie agreement is symmetric after reversing the
translation, in the second history's frame. -/
theorem SeededBondAgree.symm {S : System d Label}
    {left right : StagedHistory S} {window : Geometry.Window d}
    {translation : Geometry.Position d}
    (hagree : SeededBondAgree left right window translation) :
    SeededBondAgree right left (window.translate translation)
      (-translation) := by
  have hwindow : (window.translate translation).translate (-translation) =
      window := by
    ext p
    simp [Geometry.Window.translate]
  refine ⟨?_, ?_⟩
  · intro x
    rw [hwindow, neg_neg]
    have h := hagree.seed (x.translate translation)
    rw [Event.translate_neg] at h
    exact h.symm
  · rw [hwindow]
    exact PrefixAgree.symm hagree.placements

/-- **Corollary 3.4 for staged histories without seed clearance, both
hybrids.** -/
theorem seededStagedBondWindowMovieLemma {S : System d Label}
    (left right : StagedHistory S)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆ (window.translate translation).shore false)
    (hagree : SeededBondAgree left right window translation) :
    (∃ first : S.State, S.Produces S.seedState first ∧
      first.1 = hybridRaw window translation left.limitRaw right.limitRaw) ∧
    (∃ second : S.State, S.Produces S.seedState second ∧
      second.1 = hybridRaw (window.translate translation) (-translation)
        right.limitRaw left.limitRaw) := by
  have hwindow : (window.translate translation).translate (-translation) =
      window := by
    ext p
    simp [Geometry.Window.translate]
  refine ⟨?_, ?_⟩
  · apply stagedSplice_of_sync left right window translation hseedLeft
      hseedRight hagree.placements
    intro i j i' j' hi hj hearlier hlater hybrid hhybrid
    exact seededStagedSplice_step left right window translation hagree hi hj
      hearlier hlater hhybrid
  · have hseedMirror : S.seed.support ⊆
        ((window.translate translation).translate (-translation)).shore
          false := by
      rw [hwindow]
      exact hseedLeft
    have hmirror := hagree.symm
    apply stagedSplice_of_sync right left (window.translate translation)
      (-translation) hseedRight hseedMirror hmirror.placements
    intro i j i' j' hi hj hearlier hlater hybrid hhybrid
    exact seededStagedSplice_step right left (window.translate translation)
      (-translation) hmirror hi hj hearlier hlater hhybrid

/-! ## Source-facing clearance-free Corollary 3.4 -/

/-- Seeded bond-forming submovie agreement for finite-or-omega histories. -/
def SeededBondMoviesAgreeUpToTranslation (S : System d Label)
    (left right : SeededSource S) (window : Geometry.Window d)
    (translation : Geometry.Position d) : Prop :=
  SeededBondAgree left.staged right.staged window translation

/-- **Corollary 3.4, all sequence lengths, without seed-boundary clearance.**

Long edition p. 17: "The statement of Lemma 3.3 holds if the window movies
`M_{α,w}` and `M_{β,w'}` are replaced by their bond-forming submovies."
`left` and `right` are finite or infinite assembly sequences from the
anchored seed (`l, m ∈ ℤ⁺ ∪ {∞}`).  The bond-forming submovie of each consists
of its time-zero seed glues on the window and its placement batches on the
window, both restricted to glues that form positive bonds in its result;
`hagrees` says the two agree after translating by `w' = w + c`.  Both hybrids
`α_L ∪ β'_R` and `β_L ∪ α'_R` are producible, each in the natural frame of its
seed-side source.  The only premise added to the printed statement is that the
whole seed lies on the retained shore of both windows. -/
theorem seededBondWindowMovieLemma (S : System d Label)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (left right : SeededSource S)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hagrees : SeededBondMoviesAgreeUpToTranslation S left right window
      translation) :
    (∃ first : S.State,
        S.Produces S.seedState first ∧
          first.1 = hybridRaw window translation
            (left.resultRaw S) (right.resultRaw S)) ∧
      ∃ second : S.State,
        S.Produces S.seedState second ∧
          second.1 = hybridRaw (window.translate translation) (-translation)
            (right.resultRaw S) (left.resultRaw S) := by
  have h := seededStagedBondWindowMovieLemma left.staged right.staged window
    translation hseedLeft hseedRight hagrees
  rw [SeededSource.staged_limitRaw, SeededSource.staged_limitRaw] at h
  exact h

/-- Sanity check: every finite or omega history satisfies the seeded
agreement with itself under the zero translation. -/
theorem seededBondMoviesAgree_refl (S : System d Label)
    (source : SeededSource S) (window : Geometry.Window d) :
    SeededBondMoviesAgreeUpToTranslation S source source window 0 := by
  have hwindow : window.translate 0 = window := by
    ext p
    simp [Geometry.Window.translate]
  refine ⟨?_, bondMoviesAgree_refl S source window⟩
  intro x
  rw [hwindow, neg_zero, Event.translate_zero]

end

end Movies
end Tile
