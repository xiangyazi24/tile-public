/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Movies.Event

@[expose] public section


/-!
# Finite batched window movies

One placement contributes a single atomic batch containing every nonblank
face of that tile lying on the derived window boundary.  The finite direction
enumeration gives one canonical within-batch order.  Empty batches are omitted
from the movie, while the original placement list remains available to the
splice scheduler.
-/

namespace Tile
namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*}

/-- Canonical enumeration shared by every batch in dimension `d`. -/
def directions (d : ℕ) : List (Geometry.Direction d) :=
  (Finset.univ : Finset (Geometry.Direction d)).toList

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  simp [directions]

theorem directions_nodup (d : ℕ) : (directions d).Nodup := by
  exact Finset.nodup_toList _

/-- The optional event exposed by one oriented face of one placement. -/
def eventAt (window : Geometry.Window d) (position : Geometry.Position d)
    (tile : TileType d (GluePort Label))
    (direction : Geometry.Direction d) : Option (Event d Label) :=
  match tile direction with
  | none => none
  | some label =>
      if window position =
          window (Geometry.Position.translate direction.step position) then
        none
      else
        some ⟨position, direction, label⟩

/-- All simultaneous nonblank boundary events of one tile placement. -/
def eventsOf (window : Geometry.Window d)
    (position : Geometry.Position d)
    (tile : TileType d (GluePort Label)) : List (Event d Label) :=
  (directions d).filterMap (eventAt window position tile)

/-- Deterministic atomic batch of one placement. -/
def batchOf (window : Geometry.Window d)
    (position : Geometry.Position d)
    (tile : TileType d (GluePort Label)) : Batch d Label where
  position := position
  events := eventsOf window position tile

/-- Omit a placement exactly when it exposes no nonblank window face. -/
def nonemptyBatchOf (window : Geometry.Window d)
    (position : Geometry.Position d)
    (tile : TileType d (GluePort Label)) : Option (Batch d Label) :=
  let batch := batchOf window position tile
  if batch.events.isEmpty then none else some batch

/-- Batched finite movie in placement order. -/
def movieOf [DecidableEq Label] {S : System d Label}
    (placements : List S.Placement) (window : Geometry.Window d) :
    List (Batch d Label) :=
  placements.filterMap fun placement =>
    nonemptyBatchOf window placement.position placement.tile

@[simp]
theorem mem_movieOf_iff [DecidableEq Label] {S : System d Label}
    (placements : List S.Placement) (window : Geometry.Window d)
    (batch : Batch d Label) :
    batch ∈ movieOf placements window ↔
      ∃ placement ∈ placements,
        nonemptyBatchOf window placement.position placement.tile = some batch := by
  simp [movieOf]

/-- A surviving full batch retains its source placement and all generated
events. -/
theorem event_of_nonemptyBatchOf_eq_some
    (window : Geometry.Window d)
    (position : Geometry.Position d)
    (tile : TileType d (GluePort Label))
    {batch : Batch d Label}
    (hbatch : nonemptyBatchOf window position tile = some batch)
    {event : Event d Label} (hevent : event ∈ batch.events) :
    event ∈ eventsOf window position tile := by
  unfold nonemptyBatchOf at hbatch
  let source := batchOf window position tile
  change (if source.events.isEmpty then none else some source) =
    some batch at hbatch
  by_cases hempty : source.events.isEmpty
  · simp [hempty] at hbatch
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq] at hbatch
    subst batch
    exact hevent

/-- Every generated event makes its placement batch observable in the full
movie. -/
theorem exists_movieBatch_of_event [DecidableEq Label] {S : System d Label}
    (placements : List S.Placement) (window : Geometry.Window d)
    {placement : S.Placement} (hplacement : placement ∈ placements)
    {event : Event d Label}
    (hevent : event ∈ eventsOf window placement.position placement.tile) :
    ∃ batch ∈ movieOf placements window, event ∈ batch.events := by
  let batch := batchOf window placement.position placement.tile
  have hnonempty : batch.events.isEmpty = false :=
    List.isEmpty_eq_false_iff_exists_mem.mpr ⟨event, hevent⟩
  have hbatch : nonemptyBatchOf window placement.position placement.tile =
      some batch := by
    simp [nonemptyBatchOf, batch, hnonempty]
  exact ⟨batch, (mem_movieOf_iff placements window batch).mpr
    ⟨placement, hplacement, hbatch⟩, hevent⟩

/-- Translate every physical batch coordinate in a movie. -/
def translate (v : Geometry.Position d) (movie : List (Batch d Label)) :
    List (Batch d Label) :=
  movie.map (Batch.translate v)

@[simp]
theorem translate_neg (v : Geometry.Position d)
    (movie : List (Batch d Label)) :
    translate (-v) (translate v movie) = movie := by
  unfold translate
  rw [List.map_map]
  induction movie with
  | nil => rfl
  | cons batch rest ih => simp [Function.comp_apply, ih]

@[simp]
theorem translate_neg_left (v : Geometry.Position d)
    (movie : List (Batch d Label)) :
    translate v (translate (-v) movie) = movie := by
  simpa using translate_neg (-v) movie

@[simp]
theorem eventAt_eq_some_iff (window : Geometry.Window d)
    (position : Geometry.Position d)
    (tile : TileType d (GluePort Label))
    (direction : Geometry.Direction d) (event : Event d Label) :
    eventAt window position tile direction = some event ↔
      tile direction = some event.label ∧
        event.source = position ∧ event.direction = direction ∧
          event.face ∈ window.boundary := by
  unfold eventAt Event.face
  cases hport : tile direction with
  | none => simp
  | some label =>
      by_cases hside : window position =
          window (Geometry.Position.translate direction.step position)
      · simp only [if_pos hside]
        constructor
        · intro himpossible
          contradiction
        · rintro ⟨_hlabel, hsource, hdirection, hboundary⟩
          have hcross : window position ≠
              window (Geometry.Position.translate direction.step position) := by
            simpa [hsource, hdirection] using hboundary
          exact (hcross hside).elim
      · simp only [if_neg hside, Option.some.injEq]
        constructor
        · intro heq
          cases heq
          exact ⟨rfl, rfl, rfl, hside⟩
        · rintro ⟨hlabel, hsource, hdirection, hboundary⟩
          apply Event.ext
          · exact hsource.symm
          · exact hdirection.symm
          · exact hlabel

/-- Every generated event is owned by the placement, reads its actual glue,
and lies on the exact derived boundary. -/
theorem mem_eventsOf_iff (window : Geometry.Window d)
    (position : Geometry.Position d)
    (tile : TileType d (GluePort Label)) (event : Event d Label) :
    event ∈ eventsOf window position tile ↔
      tile event.direction = some event.label ∧
        event.source = position ∧ event.face ∈ window.boundary := by
  simp only [eventsOf, List.mem_filterMap]
  constructor
  · rintro ⟨direction, _hdirection, hevent⟩
    have h := (eventAt_eq_some_iff window position tile direction event).mp
      hevent
    rcases h with ⟨hport, hsource, hdirection, hboundary⟩
    subst direction
    exact ⟨hport, hsource, hboundary⟩
  · rintro ⟨hport, hsource, hboundary⟩
    refine ⟨event.direction, mem_directions event.direction, ?_⟩
    apply (eventAt_eq_some_iff window position tile event.direction event).mpr
    exact ⟨hport, hsource, rfl, hboundary⟩

theorem mem_eventsOf_source (window : Geometry.Window d)
    (position : Geometry.Position d)
    (tile : TileType d (GluePort Label)) {event : Event d Label}
    (hmem : event ∈ eventsOf window position tile) :
    event.source = position :=
  (mem_eventsOf_iff window position tile event).mp hmem |>.2.1

theorem mem_eventsOf_boundary (window : Geometry.Window d)
    (position : Geometry.Position d)
    (tile : TileType d (GluePort Label)) {event : Event d Label}
    (hmem : event ∈ eventsOf window position tile) :
    event.face ∈ window.boundary :=
  (mem_eventsOf_iff window position tile event).mp hmem |>.2.2

/-- A placement cannot emit the same oriented event twice.  This follows
from the duplicate-free direction enumeration, not from a finite search over
tile types. -/
theorem eventsOf_nodup (window : Geometry.Window d)
    (position : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    (eventsOf window position tile).Nodup := by
  unfold eventsOf
  apply (directions_nodup d).filterMap
  intro first second event hfirst hsecond
  simp only [Option.mem_def] at hfirst hsecond
  have hf := (eventAt_eq_some_iff window position tile first event).mp hfirst
  have hs := (eventAt_eq_some_iff window position tile second event).mp hsecond
  exact hf.2.2.1.symm.trans hs.2.2.1

/-- Within one placement batch, direction—and hence oriented face—is unique. -/
theorem eventsOf_direction_injective (window : Geometry.Window d)
    (position : Geometry.Position d)
    (tile : TileType d (GluePort Label))
    {first second : Event d Label}
    (hfirst : first ∈ eventsOf window position tile)
    (hsecond : second ∈ eventsOf window position tile)
    (hdirection : first.direction = second.direction) : first = second := by
  have hf := (mem_eventsOf_iff window position tile first).mp hfirst
  have hs := (mem_eventsOf_iff window position tile second).mp hsecond
  apply Event.ext
  · exact hf.2.1.trans hs.2.1.symm
  · exact hdirection
  · have hports : some first.label = some second.label := by
      calc
        some first.label = tile first.direction := hf.1.symm
        _ = tile second.direction := congrArg tile hdirection
        _ = some second.label := hs.1
    exact Option.some.inj hports

/-- Event generation is covariant when both the placement and its window are
translated. -/
theorem eventAt_translate (v : Geometry.Position d)
    (window : Geometry.Window d) (position : Geometry.Position d)
    (tile : TileType d (GluePort Label))
    (direction : Geometry.Direction d) :
    eventAt (window.translate v) (Geometry.Position.translate v position)
        tile direction =
      (eventAt window position tile direction).map (Event.translate v) := by
  have hneighbor :
      Geometry.Position.translate direction.step
          (Geometry.Position.translate v position) =
        Geometry.Position.translate v
          (Geometry.Position.translate direction.step position) :=
    Geometry.Position.translate_commute direction.step v position
  unfold eventAt
  cases hport : tile direction with
  | none => rfl
  | some label =>
      rw [hneighbor, Geometry.Window.translate_apply,
        Geometry.Window.translate_apply]
      by_cases hside : window position =
          window (Geometry.Position.translate direction.step position)
      · simp [hside]
      · simp [hside, Event.translate]

theorem eventsOf_translate (v : Geometry.Position d)
    (window : Geometry.Window d) (position : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    eventsOf (window.translate v) (Geometry.Position.translate v position) tile =
      (eventsOf window position tile).map (Event.translate v) := by
  unfold eventsOf
  induction directions d with
  | nil => rfl
  | cons direction rest ih =>
      simp only [List.filterMap_cons]
      rw [eventAt_translate]
      cases hevent : eventAt window position tile direction <;>
        simp [ih]

end
end Movies
end Tile
