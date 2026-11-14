/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSeedInitialFrontier

@[expose] public section


/-!
# Direct move semantics of a finite seed's live boundary

`InitialFrontier.liveBoundary` already records the exact `incomingTiles` fiber
of every vacant occupied face.  This file identifies its deduplicated physical
moves with `ContactFrontier.contactMoves` directly, without routing through a
global positive-bond atlas.
-/

set_option autoImplicit false

namespace Tile.Checker.FiniteSeed.InitialFrontier

open Tile.ATAM
open ContactFrontier ContactPolicy

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The live direct boundary and the occupied-site contact construction denote
the same physical moves.  Both sides retain the complete system inventory;
`Finset` only deduplicates a move after its supporting faces have been scanned.
-/
theorem doorMoves_liveBoundary_eq_contactMoves
    (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d)) :
    ContactPolicy.doorMoves (liveBoundary S before carrier) =
      ContactFrontier.contactMoves S before carrier := by
  ext move
  rcases move with ⟨position, tile⟩
  constructor
  · intro hmove
    rcases Finset.mem_biUnion.mp hmove with ⟨door, hdoor, hreceiver⟩
    rcases Finset.mem_image.mp hreceiver with
      ⟨candidate, hcandidate, hmoveEq⟩
    have htileEq : candidate = tile := congrArg Prod.snd hmoveEq
    subst candidate
    rcases (mem_liveBoundary_iff S before carrier door).1 hdoor with
      ⟨face, hface, hvacant, _hnonempty, hrow⟩
    have hsite :
        (face.ownerPosition, face.ownerTile) ∈
          occupiedSites S before carrier :=
      (mem_occupiedFaces_iff S before carrier face).1 hface
    have hincoming :
        tile ∈ incomingTiles S face.ownerTile face.direction := by
      rw [← hrow] at hcandidate
      exact hcandidate
    rcases (mem_incomingTiles.mp hincoming) with ⟨htile, hbond⟩
    have htarget : face.target = position := by
      have hposition := congrArg Prod.fst hmoveEq
      rw [← hrow] at hposition
      simpa [completeDoorOfFace, OccupiedFace.geometricFace,
        OccupiedFace.target, Geometry.Face.neighbor, nbr] using hposition
    apply Finset.mem_biUnion.mpr
    refine ⟨(face.ownerPosition, face.ownerTile), hsite, ?_⟩
    apply mem_newMoves.mpr
    refine ⟨htile, ?_, ?_⟩
    · simpa [← htarget] using hvacant
    · exact (newSupport_iff_outward
        S.glue.interactionLaw face.ownerPosition face.ownerTile position tile).2
        ⟨face.direction, htarget, hbond⟩
  · intro hmove
    rcases Finset.mem_biUnion.mp hmove with ⟨site, hsite, hnew⟩
    rcases site with ⟨ownerPosition, ownerTile⟩
    rcases (mem_newMoves.mp hnew) with ⟨htile, hvacant, hsupport⟩
    rcases (newSupport_iff_outward
        S.glue.interactionLaw ownerPosition ownerTile position tile).1
        hsupport with ⟨direction, hposition, hbond⟩
    let face : OccupiedFace d Label :=
      ⟨ownerPosition, ownerTile, direction⟩
    have hface : face ∈ occupiedFaces S before carrier :=
      (mem_occupiedFaces_iff S before carrier face).2 hsite
    have hincoming : tile ∈ incomingTiles S ownerTile direction :=
      mem_incomingTiles.mpr ⟨htile, hbond⟩
    have hnonempty : (incomingTiles S ownerTile direction).Nonempty :=
      ⟨tile, hincoming⟩
    let door := completeDoorOfFace S face
    have hvacantFace : Configuration.Vacant before.1 face.target := by
      have htarget : face.target = position := by
        simpa [face, OccupiedFace.target] using hposition
      rw [htarget]
      exact hvacant
    have hdoor : door ∈ liveBoundary S before carrier :=
      (mem_liveBoundary_iff S before carrier door).2
        ⟨face, hface, hvacantFace, hnonempty, rfl⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨door, hdoor, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨tile, ?_, ?_⟩
    · exact hincoming
    · simpa [door, completeDoorOfFace, face,
        OccupiedFace.geometricFace, Geometry.Face.neighbor, nbr] using hposition

#print axioms doorMoves_liveBoundary_eq_contactMoves

end Tile.Checker.FiniteSeed.InitialFrontier
