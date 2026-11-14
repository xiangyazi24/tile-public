/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSeedInitialFrontier

@[expose] public section


/-!
# Extensional finite-key bridge for complete seed boundaries

A finite key enumeration gives the canonical complete boundary once every
generated row is canonical and every canonical row occurs. The bridge does not
require key, target, face, or row injectivity; list-level face uniqueness for a
checked `BoundaryProposal` remains a separate obligation.
-/

set_option autoImplicit false

namespace Tile.Checker.FiniteSeed.InitialFrontier

open Tile.ATAM ContactFrontier ContactPolicy

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Extract only the carrier and state-value facts from an occupied face.
Keeping this projection generic prevents concrete generated inventories from
being unfolded by downstream elaboration. -/
theorem occupiedFace_mem_carrier_and_value
    (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (face : OccupiedFace d Label)
    (hface : face ∈ occupiedFaces S before carrier) :
    face.ownerPosition ∈ carrier ∧
      before.1 face.ownerPosition = some face.ownerTile := by
  have hsite :=
    (mem_occupiedFaces_iff S before carrier face).1 hface
  have hdata :=
    (mem_occupiedSites_iff S before carrier
      face.ownerPosition face.ownerTile).1 hsite
  exact ⟨hdata.1, hdata.2.2⟩

/-- Build an oriented occupied face from an actual state value and a confined
carrier, without exposing the concrete inventory to downstream tactics. -/
theorem occupiedFace_mem_of_value
    (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (hconfined : ∀ position ∈ before.1.support, position ∈ carrier)
    (position : Geometry.Position d) (tile : PhysicalTile d Label)
    (direction : Geometry.Direction d)
    (hvalue : before.1 position = some tile) :
    ({ ownerPosition := position
       ownerTile := tile
       direction := direction } : OccupiedFace d Label) ∈
      occupiedFaces S before carrier := by
  apply (mem_occupiedFaces_iff S before carrier _).2
  exact mem_occupiedSites_of_value S before carrier hconfined hvalue

/-- A manifest entry is an occupied face of a system's own seed whenever the
system seed is that manifest.  Keeping the manifest value and inventory proof
inside this generic lemma prevents large generated tile values from being
normalized while downstream dependent seed states elaborate. -/
theorem seedOccupiedFace_mem_of_manifest_value
    (S : System d Label) (manifest : Manifest d Label)
    (hseed : S.seed = manifest.raw)
    (position : Geometry.Position d) (tile : PhysicalTile d Label)
    (direction : Geometry.Direction d)
    (hposition : position ∈ manifest.supportFinset)
    (hvalue : manifest.raw position = some tile) :
    ({ ownerPosition := position
       ownerTile := tile
       direction := direction } : OccupiedFace d Label) ∈
      occupiedFaces S S.seedState manifest.supportFinset := by
  apply (mem_occupiedFaces_iff S S.seedState manifest.supportFinset _).2
  rw [mem_occupiedSites_iff]
  refine ⟨hposition, ?_, ?_⟩
  · exact S.seed_usesOnly position tile (by rwa [hseed])
  · change S.seed position = some tile
    rwa [hseed]

/-- A support-position face whose nested port value is literally `some none`
has an occupied owner with a blank physical face, hence an empty incoming
receiver fibre.  The support premise distinguishes this case from an absent
owner. -/
theorem completeDoorOfFace_eq_empty_of_seedFacePort_blank
    (S : System d Label)
    (manifest : Manifest d Label)
    (key : Geometry.Position d × Geometry.Direction d)
    (hsupport : key.1 ∈ manifest.supportFinset)
    (hport :
      (manifest.raw key.1).map (fun owner => owner key.2) = some none) :
    ∃ owner : PhysicalTile d Label,
      manifest.raw key.1 = some owner ∧
      owner key.2 = none ∧
      incomingTiles S owner key.2 = ∅ ∧
      completeDoorOfFace S
          ({ ownerPosition := key.1
             ownerTile := owner
             direction := key.2 } : OccupiedFace d Label) =
        ({ face := Geometry.Face.mk key.1 key.2
           receivers := ∅ } : VacantDoor d Label) := by
  have hsupportRaw : key.1 ∈ manifest.raw.support := by
    rw [Manifest.support_raw manifest]
    exact hsupport
  have hoccupied : manifest.raw key.1 ≠ none := by
    simpa [Configuration.support] using hsupportRaw
  cases howner : manifest.raw key.1 with
  | none => exact (hoccupied howner).elim
  | some owner =>
      have hblank : owner key.2 = none := by
        simpa [howner] using hport
      have hfibre : incomingTiles S owner key.2 = ∅ :=
        incomingTiles_of_blank hblank
      refine ⟨owner, rfl, hblank, hfibre, ?_⟩
      simp [completeDoorOfFace, OccupiedFace.geometricFace, hfibre]

/-- Extensional complete-table equality from soundness and coverage of keyed
rows. Duplicate mapped rows are deliberately quotiented by `List.toFinset`. -/
theorem proposedCompleteBoundary_keyRows_eq_completeBoundary
    (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (keys : Finset (Geometry.Position d × Geometry.Direction d))
    (rowOfKey :
      Geometry.Position d × Geometry.Direction d → VacantDoor d Label)
    (hsound : ∀ key ∈ keys,
      rowOfKey key ∈ completeBoundary S before carrier)
    (hcomplete : ∀ door ∈ completeBoundary S before carrier,
      ∃ key ∈ keys, rowOfKey key = door) :
    proposedCompleteBoundary
        ({ rows := keys.toList.map rowOfKey } : BoundaryProposal d Label) =
      completeBoundary S before carrier := by
  ext door
  constructor
  · intro hdoor
    change door ∈ (keys.toList.map rowOfKey).toFinset at hdoor
    rw [List.mem_toFinset, List.mem_map] at hdoor
    rcases hdoor with ⟨key, hkey, rfl⟩
    exact hsound key (Finset.mem_toList.mp hkey)
  · intro hdoor
    rcases hcomplete door hdoor with ⟨key, hkey, hrow⟩
    change door ∈ (keys.toList.map rowOfKey).toFinset
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨key, Finset.mem_toList.mpr hkey, hrow⟩

/-- Face-grounded form: each keyed row exhibits the actual occupied face and
vacant target from which its canonical receiver row is defined. -/
theorem proposedCompleteBoundary_keyRows_eq_completeBoundary_of_faces
    (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (keys : Finset (Geometry.Position d × Geometry.Direction d))
    (rowOfKey :
      Geometry.Position d × Geometry.Direction d → VacantDoor d Label)
    (hrows : ∀ key ∈ keys,
      ∃ face ∈ occupiedFaces S before carrier,
        Configuration.Vacant before.1 face.target ∧
          rowOfKey key = completeDoorOfFace S face)
    (hcomplete : ∀ door ∈ completeBoundary S before carrier,
      ∃ key ∈ keys, rowOfKey key = door) :
    proposedCompleteBoundary
        ({ rows := keys.toList.map rowOfKey } : BoundaryProposal d Label) =
      completeBoundary S before carrier := by
  apply proposedCompleteBoundary_keyRows_eq_completeBoundary
    S before carrier keys rowOfKey
  · intro key hkey
    rcases hrows key hkey with ⟨face, hface, hvacant, hrow⟩
    exact
      (mem_completeBoundary_iff S before carrier (rowOfKey key)).2
        ⟨face, hface, hvacant, hrow.symm⟩
  · exact hcomplete

omit [DecidableEq Label] in
/-- Distinct oriented-face keys give a proposal whose raw face list is
duplicate-free. This is list-level and therefore complements, rather than
follows from, extensional `Finset` table equality. -/
theorem mappedRows_faces_nodup
    (keys : Finset (Geometry.Position d × Geometry.Direction d))
    (rowOfKey :
      Geometry.Position d × Geometry.Direction d → VacantDoor d Label)
    (hface : ∀ key ∈ keys,
      (rowOfKey key).face = Geometry.Face.based key.1 key.2) :
    ((keys.toList.map rowOfKey).map fun row => row.face).Nodup := by
  have hbased :
      Function.Injective
        (fun key : Geometry.Position d × Geometry.Direction d =>
          Geometry.Face.based key.1 key.2) := by
    intro first second h
    apply Prod.ext
    · simpa using congrArg Geometry.Face.cell h
    · simpa using congrArg Geometry.Face.direction h
  have hnodup :
      (keys.toList.map fun key => (rowOfKey key).face).Nodup := by
    refine List.Nodup.map_on ?_ (Finset.nodup_toList keys)
    intro first hfirst second hsecond hrows
    apply hbased
    calc
      Geometry.Face.based first.1 first.2 = (rowOfKey first).face :=
        (hface first (Finset.mem_toList.mp hfirst)).symm
      _ = (rowOfKey second).face := hrows
      _ = Geometry.Face.based second.1 second.2 :=
        hface second (Finset.mem_toList.mp hsecond)
  simpa only [List.map_map, Function.comp_def] using hnodup

omit [DecidableEq Label] in
/-- Boolean form consumed by `boundaryCheckB`. -/
theorem mappedRows_proposalFacesNodupB
    (keys : Finset (Geometry.Position d × Geometry.Direction d))
    (rowOfKey :
      Geometry.Position d × Geometry.Direction d → VacantDoor d Label)
    (hface : ∀ key ∈ keys,
      (rowOfKey key).face = Geometry.Face.based key.1 key.2) :
    proposalFacesNodupB
      ({ rows := keys.toList.map rowOfKey } : BoundaryProposal d Label) = true := by
  unfold proposalFacesNodupB
  exact decide_eq_true_iff.mpr (mappedRows_faces_nodup keys rowOfKey hface)

#print axioms proposedCompleteBoundary_keyRows_eq_completeBoundary
#print axioms proposedCompleteBoundary_keyRows_eq_completeBoundary_of_faces
#print axioms completeDoorOfFace_eq_empty_of_seedFacePort_blank
#print axioms occupiedFace_mem_carrier_and_value
#print axioms occupiedFace_mem_of_value
#print axioms seedOccupiedFace_mem_of_manifest_value
#print axioms mappedRows_faces_nodup
#print axioms mappedRows_proposalFacesNodupB

end Tile.Checker.FiniteSeed.InitialFrontier
