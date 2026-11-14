/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.FiniteRun
public import Tile.Geometry.Window

@[expose] public section


/-!
# Oriented atomic window events

A movie event remembers the physical owner cell, the oriented face, and the
glue identity exposed there.  Glue strength is not duplicated: in a standard
aTAM system it is a fixed function of the identity.  Events from one tile
placement are kept together in a `Batch`.
-/

namespace Tile
namespace Movies

open ATAM

variable {d : ℕ} {Label : Type*}

/-- One nonblank glue appearance on an oriented window face. -/
@[ext]
structure Event (d : ℕ) (Label : Type*) where
  source : Geometry.Position d
  direction : Geometry.Direction d
  label : Label

namespace Event

/-- Classical equality for fully located movie events.  Seed-aware movie
modules share this one instance so translated `Finset` interfaces have a
stable elaborated representation across independently imported modules.
Computable developments may override it with a local instance. -/
noncomputable instance (priority := low) classicalDecidableEq :
    DecidableEq (Event d Label) :=
  Classical.decEq _

/-- The actual oriented grid face named by an event. -/
def face (event : Event d Label) : Geometry.Face d :=
  Geometry.Face.based event.source event.direction

/-- Translate the physical face while preserving its orientation and glue. -/
def translate (v : Geometry.Position d) (event : Event d Label) :
    Event d Label :=
  ⟨Geometry.Position.translate v event.source, event.direction, event.label⟩

@[simp]
theorem translate_source (v : Geometry.Position d) (event : Event d Label) :
    (event.translate v).source =
      Geometry.Position.translate v event.source := rfl

@[simp]
theorem translate_direction (v : Geometry.Position d)
    (event : Event d Label) :
    (event.translate v).direction = event.direction := rfl

@[simp]
theorem translate_label (v : Geometry.Position d) (event : Event d Label) :
    (event.translate v).label = event.label := rfl

@[simp]
theorem face_translate (v : Geometry.Position d) (event : Event d Label) :
    (event.translate v).face = event.face.translate v := rfl

@[simp]
theorem translate_zero (event : Event d Label) :
    event.translate 0 = event := by
  ext <;> simp [translate, Geometry.Position.translate]

@[simp]
theorem translate_neg (v : Geometry.Position d) (event : Event d Label) :
    (event.translate v).translate (-v) = event := by
  ext <;> simp [translate]

@[simp]
theorem translate_neg_left (v : Geometry.Position d) (event : Event d Label) :
    (event.translate (-v)).translate v = event := by
  simpa using translate_neg (-v) event

end Event

/-- All simultaneous window events caused by one chronological placement.
The placement's tile type is deliberately not part of the observation:
Definition 3.2 records positions and glues, while the source run separately
retains the concrete placement used for replay. -/
@[ext]
structure Batch (d : ℕ) (Label : Type*) where
  position : Geometry.Position d
  events : List (Event d Label)

namespace Batch

/-- Translate the physical coordinates without changing glue labels or face
orientations. -/
def translate (v : Geometry.Position d) (batch : Batch d Label) :
    Batch d Label where
  position := Geometry.Position.translate v batch.position
  events := batch.events.map (Event.translate v)

@[simp]
theorem translate_events (v : Geometry.Position d) (batch : Batch d Label) :
    (batch.translate v).events = batch.events.map (Event.translate v) := rfl

@[simp]
theorem translate_position (v : Geometry.Position d)
    (batch : Batch d Label) :
    (batch.translate v).position =
      Geometry.Position.translate v batch.position := rfl

@[simp]
theorem translate_neg (v : Geometry.Position d) (batch : Batch d Label) :
    (batch.translate v).translate (-v) = batch := by
  ext
  · simp [translate]
  · simp [translate]

@[simp]
theorem translate_neg_left (v : Geometry.Position d) (batch : Batch d Label) :
    (batch.translate (-v)).translate v = batch := by
  simpa using translate_neg (-v) batch

end Batch

end Movies
end Tile
