/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.ContactFrontier

@[expose] public section


/-!
# Exact occupied-face door policies

`ContactFrontier` reduces whole-lattice temperature-one attachment to a finite
union over the faces of actual occupants.  Equality of the resulting physical
move set is not enough to identify its causes: the same placement can be
supported by both an intended face and an unintended second face.

This file retains the face partition.  `expectedDoors` independently computes
one entry for every vacant occupied face whose physical receiver fiber is
nonempty.  An untrusted door table is accepted only when it is literally that
finite set.  Consequently every declared door has the exact physical receiver
fiber, and every undeclared vacant face has no receiver in the system carrier.

No definition calls `CanAttach`, mentions logical roles, or assumes a route.
-/

namespace Tile
namespace Checker
namespace ContactPolicy

open Tile.ATAM
open ContactFrontier

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable [DecidableEq (Geometry.Position d)]
variable [DecidableEq (TileType d (GluePort Label))]

/-- A declared opening is keyed by an oriented geometric face and contains
exactly the physical tiles admitted across that face. -/
structure VacantDoor (d : ℕ) (Label : Type*) where
  face : Geometry.Face d
  receivers : Finset (TileType d (GluePort Label))
  deriving DecidableEq

/-- The physical moves denoted by a door table.  `Finset` semantics
automatically deduplicate a placement supported by more than one face. -/
def doorMoves (doors : Finset (VacantDoor d Label)) :
    Finset (PhysicalMove d Label) :=
  doors.biUnion fun door =>
    door.receivers.image fun tile => (door.face.neighbor, tile)

/-- The exact physical receiver fiber of one actual occupied face. -/
def faceReceivers (S : System d Label) (atlas : PositiveBondAtlas S)
    (face : OccupiedFace d Label) :
    Finset (TileType d (GluePort Label)) :=
  receiverFiber S atlas face.ownerTile face.direction

/-- The canonical door represented by one occupied face. -/
def doorOfFace (S : System d Label) (atlas : PositiveBondAtlas S)
    (face : OccupiedFace d Label) : VacantDoor d Label where
  face := face.geometricFace
  receivers := faceReceivers S atlas face

/-- Independently computed nonempty receiver fibers on vacant faces of actual
occupants.  Closed and already-occupied faces are omitted. -/
def expectedDoors (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (atlas : PositiveBondAtlas S) : Finset (VacantDoor d Label) :=
  ((occupiedFaces S before carrier).filter fun
      (face : OccupiedFace d Label) =>
      (before.1 (OccupiedFace.target face)).isNone = true ∧
        (faceReceivers S atlas face).Nonempty).image fun face =>
    doorOfFace S atlas face

/-- Accept a proposed door table only when the underlying physical atlas is
accepted and the table is literally the independently computed face table. -/
def checkFacePolicy (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (atlas : PositiveBondAtlas S)
    (doors : Finset (VacantDoor d Label)) : Bool :=
  checkPositiveBondAtlas S atlas &&
    decide (doors = expectedDoors S before carrier atlas)

omit [DecidableEq (Geometry.Position d)] in
theorem checkFacePolicy_atlas (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (atlas : PositiveBondAtlas S)
    (doors : Finset (VacantDoor d Label))
    (hcheck : checkFacePolicy S before carrier atlas doors = true) :
    checkPositiveBondAtlas S atlas = true := by
  exact (Bool.and_eq_true_iff.mp hcheck).1

omit [DecidableEq (Geometry.Position d)] in
theorem checkFacePolicy_eq_expected (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (atlas : PositiveBondAtlas S)
    (doors : Finset (VacantDoor d Label))
    (hcheck : checkFacePolicy S before carrier atlas doors = true) :
    doors = expectedDoors S before carrier atlas := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hcheck).2

omit [DecidableEq (Geometry.Position d)] in
/-- Every actual vacant face with a nonempty physical fiber contributes its
canonical door. -/
theorem doorOfFace_mem_expectedDoors (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (atlas : PositiveBondAtlas S)
    {face : OccupiedFace d Label}
    (hface : face ∈ occupiedFaces S before carrier)
    (hvacant : Configuration.Vacant before.1 face.target)
    (hnonempty : (faceReceivers S atlas face).Nonempty) :
    doorOfFace S atlas face ∈ expectedDoors S before carrier atlas := by
  unfold expectedDoors
  apply Finset.mem_image.mpr
  exact ⟨face, Finset.mem_filter.mpr
    ⟨hface, (isNone_iff_vacant before.1 face.target).2 hvacant,
      hnonempty⟩, rfl⟩

omit [DecidableEq (Geometry.Position d)] in
/-- Every accepted declared door comes from an actual vacant occupied face and
is its exact nonempty physical receiver fiber. -/
theorem exists_face_of_mem_doors (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (atlas : PositiveBondAtlas S)
    (doors : Finset (VacantDoor d Label))
    (hcheck : checkFacePolicy S before carrier atlas doors = true)
    {door : VacantDoor d Label} (hdoor : door ∈ doors) :
    ∃ face ∈ occupiedFaces S before carrier,
      Configuration.Vacant before.1 face.target ∧
        (faceReceivers S atlas face).Nonempty ∧
        doorOfFace S atlas face = door := by
  rw [checkFacePolicy_eq_expected S before carrier atlas doors hcheck] at hdoor
  unfold expectedDoors at hdoor
  rcases Finset.mem_image.mp hdoor with ⟨face, hface, heq⟩
  have hfiltered := Finset.mem_filter.mp hface
  exact ⟨face, hfiltered.1,
    (isNone_iff_vacant before.1 face.target).1 hfiltered.2.1,
    hfiltered.2.2, heq⟩

omit [DecidableEq (Geometry.Position d)] in
/-- An occupied-face entry always carries a tile from the actual physical
system inventory. -/
theorem ownerTile_mem_of_mem_occupiedFaces (S : System d Label)
    (before : S.State) (carrier : Finset (Geometry.Position d))
    {face : OccupiedFace d Label}
    (hface : face ∈ occupiedFaces S before carrier) :
    face.ownerTile ∈ S.tileSet := by
  unfold occupiedFaces at hface
  rcases Finset.mem_image.mp hface with
    ⟨⟨⟨ownerPosition, ownerTile⟩, direction⟩, hentry, rfl⟩
  have hsite : (ownerPosition, ownerTile) ∈ occupiedSites S before carrier :=
    (Finset.mem_product.mp hentry).1
  exact ((mem_occupiedSites_iff S before carrier ownerPosition ownerTile).mp
    hsite).2.1

omit [DecidableEq (Geometry.Position d)] in
/-- Every canonical door admitted by an accepted policy is present in the
proposed table. -/
theorem doorOfFace_mem_doors (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (atlas : PositiveBondAtlas S)
    (doors : Finset (VacantDoor d Label))
    (hcheck : checkFacePolicy S before carrier atlas doors = true)
    {face : OccupiedFace d Label}
    (hface : face ∈ occupiedFaces S before carrier)
    (hvacant : Configuration.Vacant before.1 face.target)
    (hnonempty : (faceReceivers S atlas face).Nonempty) :
    doorOfFace S atlas face ∈ doors := by
  rw [checkFacePolicy_eq_expected S before carrier atlas doors hcheck]
  exact doorOfFace_mem_expectedDoors S before carrier atlas hface hvacant
    hnonempty

omit [DecidableEq (Geometry.Position d)] in
/-- A policy that omits any live vacant physical face is rejected, even when
the same `(position, tile)` move is already supplied by a different face and
would therefore be hidden by global move-set deduplication. -/
theorem checkFacePolicy_eq_false_of_missing_live_face
    (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (atlas : PositiveBondAtlas S)
    (doors : Finset (VacantDoor d Label))
    {face : OccupiedFace d Label}
    (hface : face ∈ occupiedFaces S before carrier)
    (hvacant : Configuration.Vacant before.1 face.target)
    (hnonempty : (faceReceivers S atlas face).Nonempty)
    (hmissing : doorOfFace S atlas face ∉ doors) :
    checkFacePolicy S before carrier atlas doors = false := by
  cases hcheck : checkFacePolicy S before carrier atlas doors with
  | false => rfl
  | true =>
      exfalso
      exact hmissing (doorOfFace_mem_doors S before carrier atlas doors hcheck
        hface hvacant hnonempty)

omit [DecidableEq (Geometry.Position d)] in
/-- A physical fiber on an actual occupied face is exact once the underlying
bond atlas is accepted. -/
theorem face_exactReceivers (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (atlas : PositiveBondAtlas S)
    (doors : Finset (VacantDoor d Label))
    (hcheck : checkFacePolicy S before carrier atlas doors = true)
    {face : OccupiedFace d Label}
    (hface : face ∈ occupiedFaces S before carrier) :
    ExactReceivers S face.ownerTile face.direction
      (faceReceivers S atlas face) := by
  apply exactReceivers_of_receiverFiber_eq S atlas
    (checkFacePolicy_atlas S before carrier atlas doors hcheck)
    (ownerTile_mem_of_mem_occupiedFaces S before carrier hface)
    face.direction
  rfl

omit [DecidableEq (Geometry.Position d)] in
/-- If an actual vacant face has no canonical door in an accepted table, its
physical receiver fiber is empty. -/
theorem faceReceivers_eq_empty_of_not_mem (S : System d Label)
    (before : S.State) (carrier : Finset (Geometry.Position d))
    (atlas : PositiveBondAtlas S)
    (doors : Finset (VacantDoor d Label))
    (hcheck : checkFacePolicy S before carrier atlas doors = true)
    {face : OccupiedFace d Label}
    (hface : face ∈ occupiedFaces S before carrier)
    (hvacant : Configuration.Vacant before.1 face.target)
    (hclosed : doorOfFace S atlas face ∉ doors) :
    faceReceivers S atlas face = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  intro hnonempty
  exact hclosed (doorOfFace_mem_doors S before carrier atlas doors hcheck
    hface hvacant hnonempty)

omit [DecidableEq (Geometry.Position d)] in
/-- An undeclared actual vacant face has no positive receiver anywhere in the
physical system carrier. -/
theorem closedFace_noReceiver (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (atlas : PositiveBondAtlas S)
    (doors : Finset (VacantDoor d Label))
    (hcheck : checkFacePolicy S before carrier atlas doors = true)
    {face : OccupiedFace d Label}
    (hface : face ∈ occupiedFaces S before carrier)
    (hvacant : Configuration.Vacant before.1 face.target)
    (hclosed : doorOfFace S atlas face ∉ doors) :
    NoReceiver S face.ownerTile face.direction := by
  apply noReceiver_of_exact_empty S
  have hexact := face_exactReceivers S before carrier atlas doors hcheck hface
  simpa [faceReceivers_eq_empty_of_not_mem S before carrier atlas doors hcheck
    hface hvacant hclosed] using hexact

/-! ## Door moves and the global physical frontier -/

/-- The canonical door table denotes exactly the atlas-generated contact
frontier.  This is a finite-set identity and does not require the atlas to have
been accepted yet. -/
theorem doorMoves_expectedDoors (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (atlas : PositiveBondAtlas S) :
    doorMoves (expectedDoors S before carrier atlas) =
      atlasContactMoves S before carrier atlas := by
  ext move
  constructor
  · intro hmove
    rcases Finset.mem_biUnion.mp hmove with ⟨door, hdoor, hdoorMove⟩
    unfold expectedDoors at hdoor
    rcases Finset.mem_image.mp hdoor with ⟨face, hface, rfl⟩
    rcases Finset.mem_image.mp hdoorMove with ⟨tile, htile, rfl⟩
    have hfiltered := Finset.mem_filter.mp hface
    unfold atlasContactMoves
    apply Finset.mem_biUnion.mpr
    refine ⟨(face.ownerPosition, face.ownerTile),
      (mem_occupiedFaces_iff S before carrier face).mp hfiltered.1, ?_⟩
    unfold atlasNewMoves
    apply Finset.mem_biUnion.mpr
    refine ⟨face.direction, ?_, ?_⟩
    · exact mem_vacantOutDirs.mpr
        ((isNone_iff_vacant before.1 face.target).mp hfiltered.2.1)
    · apply Finset.mem_image.mpr
      exact ⟨tile, htile, rfl⟩
  · intro hmove
    unfold atlasContactMoves at hmove
    rcases Finset.mem_biUnion.mp hmove with
      ⟨⟨ownerPosition, ownerTile⟩, hsite, hnew⟩
    unfold atlasNewMoves at hnew
    rcases Finset.mem_biUnion.mp hnew with ⟨direction, hvacant, hreceiver⟩
    rcases Finset.mem_image.mp hreceiver with ⟨tile, htile, hmoveEq⟩
    let face : OccupiedFace d Label :=
      ⟨ownerPosition, ownerTile, direction⟩
    have hface : face ∈ occupiedFaces S before carrier :=
      (mem_occupiedFaces_iff S before carrier face).2 hsite
    have hfaceVacant : Configuration.Vacant before.1 face.target :=
      mem_vacantOutDirs.mp hvacant
    have hdoor : doorOfFace S atlas face ∈
        expectedDoors S before carrier atlas :=
      doorOfFace_mem_expectedDoors S before carrier atlas hface hfaceVacant
        ⟨tile, htile⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨doorOfFace S atlas face, hdoor, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨tile, htile, ?_⟩
    simpa [face, doorOfFace, OccupiedFace.geometricFace,
      OccupiedFace.target, Geometry.Face.neighbor, nbr] using hmoveEq

/-- An accepted face policy denotes exactly the direct occupied-site contact
frontier. -/
theorem doorMoves_eq_contactMoves (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (atlas : PositiveBondAtlas S)
    (doors : Finset (VacantDoor d Label))
    (hcheck : checkFacePolicy S before carrier atlas doors = true) :
    doorMoves doors = contactMoves S before carrier := by
  calc
    doorMoves doors = doorMoves (expectedDoors S before carrier atlas) := by
      rw [checkFacePolicy_eq_expected S before carrier atlas doors hcheck]
    _ = atlasContactMoves S before carrier atlas :=
      doorMoves_expectedDoors S before carrier atlas
    _ = contactMoves S before carrier :=
      atlasContactMoves_eq_contactMoves S before carrier atlas
        (checkFacePolicy_atlas S before carrier atlas doors hcheck)

/-- The accepted per-face door table has exact whole-lattice attachment
semantics at temperature one. -/
theorem mem_doorMoves_iff_canAttach (S : System d Label)
    (htemperature : S.temperature = 1) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (atlas : PositiveBondAtlas S)
    (doors : Finset (VacantDoor d Label))
    (hcheck : checkFacePolicy S before carrier atlas doors = true)
    (hconfined : ∀ position ∈ before.1.support, position ∈ carrier)
    (position : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    (position, tile) ∈ doorMoves doors ↔ S.CanAttach before position tile := by
  rw [doorMoves_eq_contactMoves S before carrier atlas doors hcheck]
  exact mem_contactMoves_iff_canAttach S htemperature before carrier hconfined
    position tile

end ContactPolicy
end Checker
end Tile
