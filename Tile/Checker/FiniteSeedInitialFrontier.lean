/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSeedCertificate
public import Tile.Checker.ContactPolicy

@[expose] public section



/-!
# Complete and live finite-seed contact tables


`completeBoundary` contains every vacant oriented face of every actual physical
occupant in a finite carrier, including faces whose whole-inventory receiver
fiber is empty. `liveBoundary` is its nonempty-fiber projection.


For a checked finite seed the carrier is always `Manifest.supportFinset`; no
compiler-proposed carrier and no extra support-confinement hypothesis is
accepted. A proposed complete table is a `List`, so duplicate face keys remain
visible until `proposalFacesNodupB` checks them. Only after that check is the
list converted to a `Finset` and compared literally with the independently
computed complete table.


All executable definitions in the finite layer are physical scans and finite
set operations. The checked-seed semantic adapter is isolated at the end.
-/


namespace Tile
namespace Checker
namespace FiniteSeed
namespace InitialFrontier


open Tile.ATAM
open ContactFrontier
open ContactPolicy


variable {d : ℕ} {Label : Type*} [DecidableEq Label]


/-! ## Complete and live physical tables -/


/-- The direct whole-inventory row for one actual occupied face.


This uses `incomingTiles`, not an untrusted positive-bond atlas. Consequently
`completeBoundary` is independently canonical. -/
def completeDoorOfFace (S : System d Label)
    (face : OccupiedFace d Label) : VacantDoor d Label where
  face := face.geometricFace
  receivers := incomingTiles S face.ownerTile face.direction


/-- Membership in a direct row is inventory membership plus the actual physical
bond across the producer's outward face. Physical aliases have already been
quotiented by `S.tileSet`, and every receiving physical tile remains present. -/
@[simp]
theorem mem_completeDoorOfFace_receivers_iff
    (S : System d Label) (face : OccupiedFace d Label)
    (candidate : TileType d (GluePort Label)) :
    candidate ∈ (completeDoorOfFace S face).receivers ↔
      candidate ∈ S.tileSet ∧
        0 < bondStrength S.glue.interactionLaw
          face.ownerTile candidate face.direction := by
  change candidate ∈ incomingTiles S face.ownerTile face.direction ↔ _
  rw [mem_incomingTiles]
  constructor
  · rintro ⟨hcandidate, hstrength⟩
    refine ⟨hcandidate, ?_⟩
    have hreverse :
        0 < bondStrength S.glue.interactionLaw candidate face.ownerTile
          face.direction.opposite := by
      simpa [bondStrength] using hstrength
    rw [bondStrength_reverse S.glue.interactionLaw face.ownerTile candidate
      face.direction] at hreverse
    exact hreverse
  · rintro ⟨hcandidate, hstrength⟩
    refine ⟨hcandidate, ?_⟩
    have hreverse :
        0 < bondStrength S.glue.interactionLaw candidate face.ownerTile
          face.direction.opposite := by
      rw [bondStrength_reverse S.glue.interactionLaw face.ownerTile candidate
        face.direction]
      exact hstrength
    simpa [bondStrength] using hreverse


/-- Every actual occupied face whose far cell is vacant, including empty
receiver fibers. -/
def completeBoundary (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d)) :
    Finset (VacantDoor d Label) :=
  ((occupiedFaces S before carrier).filter fun face =>
      (before.1 face.target).isNone = true).image fun face =>
    completeDoorOfFace S face


/-- The live-door projection of the complete table. -/
def liveBoundary (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d)) :
    Finset (VacantDoor d Label) :=
  (completeBoundary S before carrier).filter fun door =>
    door.receivers.Nonempty


/-- Exact membership normal form for the complete table. -/
@[simp]
theorem mem_completeBoundary_iff (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d)) (door : VacantDoor d Label) :
    door ∈ completeBoundary S before carrier ↔
      ∃ face ∈ occupiedFaces S before carrier,
        Configuration.Vacant before.1 face.target ∧
          completeDoorOfFace S face = door := by
  unfold completeBoundary
  constructor
  · intro hdoor
    rcases Finset.mem_image.mp hdoor with ⟨face, hface, hrow⟩
    have hfiltered := Finset.mem_filter.mp hface
    exact ⟨face, hfiltered.1,
      (isNone_iff_vacant before.1 face.target).1 hfiltered.2, hrow⟩
  · rintro ⟨face, hface, hvacant, hrow⟩
    apply Finset.mem_image.mpr
    refine ⟨face, Finset.mem_filter.mpr ⟨hface, ?_⟩, hrow⟩
    exact (isNone_iff_vacant before.1 face.target).2 hvacant


/-- Exact membership normal form for the live projection. -/
@[simp]
theorem mem_liveBoundary_iff (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d)) (door : VacantDoor d Label) :
    door ∈ liveBoundary S before carrier ↔
      ∃ face ∈ occupiedFaces S before carrier,
        Configuration.Vacant before.1 face.target ∧
          (incomingTiles S face.ownerTile face.direction).Nonempty ∧
            completeDoorOfFace S face = door := by
  unfold liveBoundary
  constructor
  · intro hdoor
    rcases Finset.mem_filter.mp hdoor with ⟨hcomplete, hnonempty⟩
    rcases (mem_completeBoundary_iff S before carrier door).1 hcomplete with
      ⟨face, hface, hvacant, hrow⟩
    refine ⟨face, hface, hvacant, ?_, hrow⟩
    rw [← hrow] at hnonempty
    simpa [completeDoorOfFace] using hnonempty
  · rintro ⟨face, hface, hvacant, hnonempty, hrow⟩
    apply Finset.mem_filter.mpr
    refine ⟨(mem_completeBoundary_iff S before carrier door).2
      ⟨face, hface, hvacant, hrow⟩, ?_⟩
    rw [← hrow]
    simpa [completeDoorOfFace] using hnonempty


/-! ## Deduplication is by oriented physical face -/


/-- Two actual occupied-face records with the same geometric oriented face are
the same physical record. The owner tile equality follows from the state's
single-valued occupancy, not from role injectivity. -/
theorem occupiedFace_eq_of_geometricFace_eq
    (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    {first second : OccupiedFace d Label}
    (hfirst : first ∈ occupiedFaces S before carrier)
    (hsecond : second ∈ occupiedFaces S before carrier)
    (hface : first.geometricFace = second.geometricFace) :
    first = second := by
  have hposition : first.ownerPosition = second.ownerPosition := by
    simpa [OccupiedFace.geometricFace] using
      congrArg Geometry.Face.cell hface
  have hdirection : first.direction = second.direction := by
    simpa [OccupiedFace.geometricFace] using
      congrArg Geometry.Face.direction hface
  have hfirstSite :
      (first.ownerPosition, first.ownerTile) ∈
        occupiedSites S before carrier :=
    (mem_occupiedFaces_iff S before carrier first).mp hfirst
  have hsecondSite :
      (second.ownerPosition, second.ownerTile) ∈
        occupiedSites S before carrier :=
    (mem_occupiedFaces_iff S before carrier second).mp hsecond
  have hfirstValue :
      before.1 first.ownerPosition = some first.ownerTile :=
    ((mem_occupiedSites_iff S before carrier first.ownerPosition
      first.ownerTile).mp hfirstSite).2.2
  have hsecondValue :
      before.1 second.ownerPosition = some second.ownerTile :=
    ((mem_occupiedSites_iff S before carrier second.ownerPosition
      second.ownerTile).mp hsecondSite).2.2
  have htile : first.ownerTile = second.ownerTile := by
    have hfirstValue' := hfirstValue
    rw [hposition] at hfirstValue'
    exact Option.some.inj (hfirstValue'.symm.trans hsecondValue)
  cases first with
  | mk firstPosition firstTile firstDirection =>
      cases second with
      | mk secondPosition secondTile secondDirection =>
          dsimp at hposition htile hdirection ⊢
          subst secondPosition
          subst secondTile
          subst secondDirection
          rfl


/-- The complete canonical table has at most one row for each oriented face. -/
theorem completeBoundary_face_unique
    (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    {first second : VacantDoor d Label}
    (hfirst : first ∈ completeBoundary S before carrier)
    (hsecond : second ∈ completeBoundary S before carrier)
    (hface : first.face = second.face) : first = second := by
  rcases (mem_completeBoundary_iff S before carrier first).1 hfirst with
    ⟨firstFace, hfirstFace, _hfirstVacant, hfirstRow⟩
  rcases (mem_completeBoundary_iff S before carrier second).1 hsecond with
    ⟨secondFace, hsecondFace, _hsecondVacant, hsecondRow⟩
  have hgeometric : firstFace.geometricFace = secondFace.geometricFace := by
    calc
      firstFace.geometricFace = (completeDoorOfFace S firstFace).face := rfl
      _ = first.face := congrArg VacantDoor.face hfirstRow
      _ = second.face := hface
      _ = (completeDoorOfFace S secondFace).face :=
        (congrArg VacantDoor.face hsecondRow).symm
      _ = secondFace.geometricFace := rfl
  have hfaces : firstFace = secondFace :=
    occupiedFace_eq_of_geometricFace_eq S before carrier
      hfirstFace hsecondFace hgeometric
  subst secondFace
  exact hfirstRow.symm.trans hsecondRow


/-! ## Reconciliation with the accepted atlas and `ContactPolicy` -/


/-- On an actual occupied face, the direct row equals the atlas-backed row once
the global positive-bond atlas is accepted. -/
theorem completeDoorOfFace_eq_doorOfFace
    (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (atlas : PositiveBondAtlas S)
    (hatlas : checkPositiveBondAtlas S atlas = true)
    {face : OccupiedFace d Label}
    (hface : face ∈ occupiedFaces S before carrier) :
    completeDoorOfFace S face = ContactPolicy.doorOfFace S atlas face := by
  have howner : face.ownerTile ∈ S.tileSet :=
    ContactPolicy.ownerTile_mem_of_mem_occupiedFaces
      S before carrier hface
  have hreceivers :
      incomingTiles S face.ownerTile face.direction =
        ContactPolicy.faceReceivers S atlas face := by
    change incomingTiles S face.ownerTile face.direction =
      Tile.Checker.receiverFiber S atlas face.ownerTile face.direction
    symm
    exact ContactFrontier.receiverFiber_eq_incomingTiles
      S atlas hatlas howner face.direction
  change
    ({ face := face.geometricFace
       receivers := incomingTiles S face.ownerTile face.direction } :
      VacantDoor d Label) =
    ({ face := face.geometricFace
       receivers := ContactPolicy.faceReceivers S atlas face } :
      VacantDoor d Label)
  exact congrArg
    (fun receivers =>
      ({ face := face.geometricFace, receivers := receivers } :
        VacantDoor d Label)) hreceivers


/-- The live projection of the complete table is exactly the existing
`ContactPolicy.expectedDoors`. Empty-fiber rows are the only rows removed. -/
theorem liveBoundary_eq_expectedDoors
    (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (atlas : PositiveBondAtlas S)
    (hatlas : checkPositiveBondAtlas S atlas = true) :
    liveBoundary S before carrier =
      ContactPolicy.expectedDoors S before carrier atlas := by
  ext door
  constructor
  · intro hdoor
    rcases (mem_liveBoundary_iff S before carrier door).1 hdoor with
      ⟨face, hface, hvacant, hnonempty, hrow⟩
    have hrowEq := completeDoorOfFace_eq_doorOfFace
      S before carrier atlas hatlas hface
    have hdoorNonempty :
        (ContactPolicy.doorOfFace S atlas face).receivers.Nonempty := by
      rw [← hrowEq]
      simpa [completeDoorOfFace] using hnonempty
    have hnonemptyAtlas :
        (ContactPolicy.faceReceivers S atlas face).Nonempty := by
      simpa [ContactPolicy.doorOfFace] using hdoorNonempty
    have hcanonical := ContactPolicy.doorOfFace_mem_expectedDoors
      S before carrier atlas hface hvacant hnonemptyAtlas
    rw [← hrow, hrowEq]
    exact hcanonical
  · intro hdoor
    unfold ContactPolicy.expectedDoors at hdoor
    rcases Finset.mem_image.mp hdoor with ⟨face, hface, hrow⟩
    have hfiltered := Finset.mem_filter.mp hface
    have hvacant : Configuration.Vacant before.1 face.target :=
      (isNone_iff_vacant before.1 face.target).1 hfiltered.2.1
    have hrowEq := completeDoorOfFace_eq_doorOfFace
      S before carrier atlas hatlas hfiltered.1
    have hdirectDoorNonempty :
        (completeDoorOfFace S face).receivers.Nonempty := by
      rw [hrowEq]
      simpa [ContactPolicy.doorOfFace] using hfiltered.2.2
    have hnonempty :
        (incomingTiles S face.ownerTile face.direction).Nonempty := by
      simpa [completeDoorOfFace] using hdirectDoorNonempty
    rw [← hrow, ← hrowEq]
    exact (mem_liveBoundary_iff S before carrier
      (completeDoorOfFace S face)).2
      ⟨face, hfiltered.1, hvacant, hnonempty, rfl⟩


/-! ## Untrusted complete-table proposal -/


/-- The proposal remains a list until duplicate oriented face keys have been
checked. Converting to a `Finset` earlier would silently erase exact duplicates. -/
structure BoundaryProposal (d : ℕ) (Label : Type*) where
  rows : List (VacantDoor d Label)


/-- Face-key `Nodup` is the correct condition. It is stronger than row `Nodup`:
one oriented face must carry one whole receiver fiber, not several split rows. -/
def proposalFacesNodupB (proposal : BoundaryProposal d Label) : Bool :=
  decide ((proposal.rows.map fun row => row.face).Nodup)


/-- Deduplicated proposed complete table, used only after the list-level face
check has retained duplicate information. -/
def proposedCompleteBoundary (proposal : BoundaryProposal d Label) :
    Finset (VacantDoor d Label) :=
  proposal.rows.toFinset


/-- Proposed live-door projection. -/
def proposedLiveBoundary (proposal : BoundaryProposal d Label) :
    Finset (VacantDoor d Label) :=
  (proposedCompleteBoundary proposal).filter fun door =>
    door.receivers.Nonempty


/-- Literal finite equality with the independently computed complete table.
No atlas and no attachment semantics occur in this executable check. -/
def boundaryCheckB (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (proposal : BoundaryProposal d Label) : Bool :=
  proposalFacesNodupB proposal &&
    decide (proposedCompleteBoundary proposal =
      completeBoundary S before carrier)


/-- Reflected facts from the finite complete-table check. -/
structure CheckedBoundaryFacts (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (proposal : BoundaryProposal d Label) : Prop where
  faceNodup : (proposal.rows.map fun row => row.face).Nodup
  tableEq : proposedCompleteBoundary proposal =
    completeBoundary S before carrier


/-- Soundness of the finite proposal check. -/
theorem boundaryCheckB_sound
    {S : System d Label} {before : S.State}
    {carrier : Finset (Geometry.Position d)}
    {proposal : BoundaryProposal d Label}
    (hcheck : boundaryCheckB S before carrier proposal = true) :
    CheckedBoundaryFacts S before carrier proposal := by
  unfold boundaryCheckB at hcheck
  have hparts := Bool.and_eq_true_iff.mp hcheck
  refine ⟨?_, ?_⟩
  · apply of_decide_eq_true
    simpa [proposalFacesNodupB] using hparts.1
  · exact of_decide_eq_true hparts.2


/-- Accepted proposal rows are the complete canonical rows. -/
theorem proposedCompleteBoundary_eq_completeBoundary
    (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (proposal : BoundaryProposal d Label)
    (hcheck : boundaryCheckB S before carrier proposal = true) :
    proposedCompleteBoundary proposal =
      completeBoundary S before carrier :=
  (boundaryCheckB_sound hcheck).tableEq


/-- Filtering an accepted complete proposal gives the canonical live
projection. -/
theorem proposedLiveBoundary_eq_liveBoundary
    (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (proposal : BoundaryProposal d Label)
    (hcheck : boundaryCheckB S before carrier proposal = true) :
    proposedLiveBoundary proposal = liveBoundary S before carrier := by
  unfold proposedLiveBoundary liveBoundary
  rw [(boundaryCheckB_sound hcheck).tableEq]


/-- With an accepted atlas, the accepted proposal's live projection is exactly
`ContactPolicy.expectedDoors`. -/
theorem proposedLiveBoundary_eq_expectedDoors
    (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (atlas : PositiveBondAtlas S)
    (proposal : BoundaryProposal d Label)
    (hproposal : boundaryCheckB S before carrier proposal = true)
    (hatlas : checkPositiveBondAtlas S atlas = true) :
    proposedLiveBoundary proposal =
      ContactPolicy.expectedDoors S before carrier atlas := by
  calc
    proposedLiveBoundary proposal = liveBoundary S before carrier :=
      proposedLiveBoundary_eq_liveBoundary
        S before carrier proposal hproposal
    _ = ContactPolicy.expectedDoors S before carrier atlas :=
      liveBoundary_eq_expectedDoors S before carrier atlas hatlas


/-- The accepted proposal's live projection passes the existing face-policy
checker. -/
theorem proposedLivePolicyAccepted
    (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (atlas : PositiveBondAtlas S)
    (proposal : BoundaryProposal d Label)
    (hproposal : boundaryCheckB S before carrier proposal = true)
    (hatlas : checkPositiveBondAtlas S atlas = true) :
    ContactPolicy.checkFacePolicy S before carrier atlas
      (proposedLiveBoundary proposal) = true := by
  unfold ContactPolicy.checkFacePolicy
  apply Bool.and_eq_true_iff.mpr
  refine ⟨hatlas, ?_⟩
  apply decide_eq_true
  exact proposedLiveBoundary_eq_expectedDoors
    S before carrier atlas proposal hproposal hatlas


/-! ## Generic mutation guards -/


/-- Omitting any canonical row makes the literal complete-table check fail. -/
theorem boundaryCheckB_eq_false_of_missing_row
    (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (proposal : BoundaryProposal d Label)
    {door : VacantDoor d Label}
    (hcanonical : door ∈ completeBoundary S before carrier)
    (hmissing : door ∉ proposedCompleteBoundary proposal) :
    boundaryCheckB S before carrier proposal = false := by
  cases hvalue : boundaryCheckB S before carrier proposal with
  | false => rfl
  | true =>
      exfalso
      have htable := (boundaryCheckB_sound hvalue).tableEq
      apply hmissing
      rw [htable]
      exact hcanonical


/-- A duplicated proposed face is rejected before `List.toFinset` can erase it. -/
theorem boundaryCheckB_eq_false_of_duplicate_face
    (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (proposal : BoundaryProposal d Label)
    (hduplicate : ¬ (proposal.rows.map fun row => row.face).Nodup) :
    boundaryCheckB S before carrier proposal = false := by
  cases hvalue : boundaryCheckB S before carrier proposal with
  | false => rfl
  | true =>
      exfalso
      exact hduplicate (boundaryCheckB_sound hvalue).faceNodup


/-- Regression 1: an empty-fiber face is still part of the complete table, so
omitting it is rejected even though it is absent from the live projection. -/
theorem omitted_empty_fiber_face_rejected
    (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (proposal : BoundaryProposal d Label)
    {door : VacantDoor d Label}
    (hcanonical : door ∈ completeBoundary S before carrier)
    (hempty : door.receivers = ∅)
    (hmissing : door ∉ proposedCompleteBoundary proposal) :
    boundaryCheckB S before carrier proposal = false ∧
      door ∉ liveBoundary S before carrier := by
  constructor
  · exact boundaryCheckB_eq_false_of_missing_row
      S before carrier proposal hcanonical hmissing
  · intro hlive
    have hnonempty := (Finset.mem_filter.mp hlive).2
    rw [hempty] at hnonempty
    simp at hnonempty


/-- Regression 2: omitting a live face is rejected and the omitted row really is
part of the live projection. -/
theorem omitted_live_face_rejected
    (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (proposal : BoundaryProposal d Label)
    {door : VacantDoor d Label}
    (hcanonical : door ∈ completeBoundary S before carrier)
    (hnonempty : door.receivers.Nonempty)
    (hmissing : door ∉ proposedCompleteBoundary proposal) :
    boundaryCheckB S before carrier proposal = false ∧
      door ∈ liveBoundary S before carrier := by
  constructor
  · exact boundaryCheckB_eq_false_of_missing_row
      S before carrier proposal hcanonical hmissing
  · exact Finset.mem_filter.mpr ⟨hcanonical, hnonempty⟩


/-- Regression 3: an exact or split duplicate face is rejected by face-key
`Nodup`, independently of the table's `Finset` equality. -/
theorem duplicate_face_rejected
    (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (proposal : BoundaryProposal d Label)
    (hduplicate : ¬ (proposal.rows.map fun row => row.face).Nodup) :
    boundaryCheckB S before carrier proposal = false :=
  boundaryCheckB_eq_false_of_duplicate_face
    S before carrier proposal hduplicate


/-- Regression 4: two distinct live support faces may denote the same physical
move. Omitting the second face is rejected even though the move remains present
through the first face after move-level deduplication. -/
theorem hidden_second_support_rejected_before_move_dedup
    (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (proposal : BoundaryProposal d Label)
    {first second : VacantDoor d Label}
    {tile : TileType d (GluePort Label)}
    (hfirstCanonical : first ∈ completeBoundary S before carrier)
    (hsecondCanonical : second ∈ completeBoundary S before carrier)
    (hfirstProposed : first ∈ proposedCompleteBoundary proposal)
    (hsecondMissing : second ∉ proposedCompleteBoundary proposal)
    (hfaces : first.face ≠ second.face)
    (htarget : first.face.neighbor = second.face.neighbor)
    (hfirstReceiver : tile ∈ first.receivers)
    (hsecondReceiver : tile ∈ second.receivers) :
    boundaryCheckB S before carrier proposal = false ∧
      first.face ≠ second.face ∧
      (first.face.neighbor, tile) = (second.face.neighbor, tile) ∧
      (first.face.neighbor, tile) ∈
        ContactPolicy.doorMoves (proposedLiveBoundary proposal) ∧
      first ∈ liveBoundary S before carrier ∧
      second ∈ liveBoundary S before carrier := by
  refine ⟨boundaryCheckB_eq_false_of_missing_row
      S before carrier proposal hsecondCanonical hsecondMissing,
    hfaces, congrArg (fun position => (position, tile)) htarget, ?_, ?_, ?_⟩
  · unfold ContactPolicy.doorMoves
    apply Finset.mem_biUnion.mpr
    refine ⟨first, ?_, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨hfirstProposed, ⟨tile, hfirstReceiver⟩⟩
    · exact Finset.mem_image.mpr ⟨tile, hfirstReceiver, rfl⟩
  · exact Finset.mem_filter.mpr
      ⟨hfirstCanonical, ⟨tile, hfirstReceiver⟩⟩
  · exact Finset.mem_filter.mpr
      ⟨hsecondCanonical, ⟨tile, hsecondReceiver⟩⟩


/-! ## Checked finite-seed specialization -/


/-- The complete initial table for a checked finite seed. Repeated consistent
manifest positions are already deduplicated by `Manifest.supportFinset`; no
manifest-position `Nodup` premise is added here. -/
def completeSeedBoundary
    (physics : GluePhysics Label)
    (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) (tree : SpanningTreeCert d)
    (hseed : seedGraphCheckB physics tileSet manifest tree = true) :
    Finset (VacantDoor d Label) :=
  let S := systemOfCheckedSeed physics tileSet manifest tree hseed
  completeBoundary S S.seedState manifest.supportFinset


/-- The checked seed's live-door projection. -/
def liveSeedDoors
    (physics : GluePhysics Label)
    (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) (tree : SpanningTreeCert d)
    (hseed : seedGraphCheckB physics tileSet manifest tree = true) :
    Finset (VacantDoor d Label) :=
  let S := systemOfCheckedSeed physics tileSet manifest tree hseed
  liveBoundary S S.seedState manifest.supportFinset


/-- Compiler-facing finite check against the complete checked-seed table. -/
def seedBoundaryCheckB
    (physics : GluePhysics Label)
    (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) (tree : SpanningTreeCert d)
    (hseed : seedGraphCheckB physics tileSet manifest tree = true)
    (proposal : BoundaryProposal d Label) : Bool :=
  let S := systemOfCheckedSeed physics tileSet manifest tree hseed
  boundaryCheckB S S.seedState manifest.supportFinset proposal


/-- A checked physical seed value lies at a canonical support position and uses
an actual inventory tile. This is where `CheckedSeedFacts.usesOnly` is consumed. -/
theorem checkedSeed_value_mem_support_and_inventory
    (physics : GluePhysics Label)
    (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) (tree : SpanningTreeCert d)
    (hseed : seedGraphCheckB physics tileSet manifest tree = true)
    {position : Geometry.Position d} {tile : PhysicalTile d Label}
    (hvalue :
      (systemOfCheckedSeed physics tileSet manifest tree hseed).seedState.1
        position = some tile) :
    position ∈ manifest.supportFinset ∧ tile ∈ tileSet := by
  have facts := seedGraphCheckB_sound hseed
  change manifest.raw position = some tile at hvalue
  constructor
  · have hsupport : position ∈ manifest.raw.support := by
      simp [Configuration.support, hvalue]
    rw [Manifest.support_raw manifest] at hsupport
    exact hsupport
  · exact facts.usesOnly position tile hvalue


/-- Support confinement is derived from the reflected checked-seed facts and
`Manifest.support_raw`; it is never accepted from the compiler. -/
theorem checkedSeed_support_confined
    (physics : GluePhysics Label)
    (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) (tree : SpanningTreeCert d)
    (hseed : seedGraphCheckB physics tileSet manifest tree = true) :
    ∀ position ∈
      (systemOfCheckedSeed physics tileSet manifest tree hseed).seedState.1.support,
      position ∈ manifest.supportFinset := by
  intro position hposition
  change
    (systemOfCheckedSeed physics tileSet manifest tree hseed).seedState.1
      position ≠ none at hposition
  cases hvalue :
      (systemOfCheckedSeed physics tileSet manifest tree hseed).seedState.1
        position with
  | none => exact (hposition hvalue).elim
  | some tile =>
      exact (checkedSeed_value_mem_support_and_inventory
        physics tileSet manifest tree hseed hvalue).1


/-- Reflection package for the checked-seed wrapper. -/
theorem seedBoundaryCheckB_sound
    (physics : GluePhysics Label)
    (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) (tree : SpanningTreeCert d)
    (hseed : seedGraphCheckB physics tileSet manifest tree = true)
    (proposal : BoundaryProposal d Label)
    (hcheck : seedBoundaryCheckB physics tileSet manifest tree hseed
      proposal = true) :
    CheckedBoundaryFacts
      (systemOfCheckedSeed physics tileSet manifest tree hseed)
      (systemOfCheckedSeed physics tileSet manifest tree hseed).seedState
      manifest.supportFinset proposal := by
  apply boundaryCheckB_sound
  simpa [seedBoundaryCheckB] using hcheck


/-- The checked seed's live object is exactly the current contact-policy object. -/
theorem liveSeedDoors_eq_expectedDoors
    (physics : GluePhysics Label)
    (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) (tree : SpanningTreeCert d)
    (hseed : seedGraphCheckB physics tileSet manifest tree = true)
    (atlas : PositiveBondAtlas
      (systemOfCheckedSeed physics tileSet manifest tree hseed))
    (hatlas : checkPositiveBondAtlas
      (systemOfCheckedSeed physics tileSet manifest tree hseed) atlas = true) :
    liveSeedDoors physics tileSet manifest tree hseed =
      ContactPolicy.expectedDoors
        (systemOfCheckedSeed physics tileSet manifest tree hseed)
        (systemOfCheckedSeed physics tileSet manifest tree hseed).seedState
        manifest.supportFinset atlas := by
  unfold liveSeedDoors
  exact liveBoundary_eq_expectedDoors
    (systemOfCheckedSeed physics tileSet manifest tree hseed)
    (systemOfCheckedSeed physics tileSet manifest tree hseed).seedState
    manifest.supportFinset atlas hatlas


/-! ## Checked-seed semantic adapter -/


/-- The accepted complete proposal's live moves are exactly the whole-lattice
initial attachments of the checked temperature-one seed. -/
theorem mem_proposedSeedMoves_iff_canAttach
    (physics : GluePhysics Label)
    (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) (tree : SpanningTreeCert d)
    (hseed : seedGraphCheckB physics tileSet manifest tree = true)
    (atlas : PositiveBondAtlas
      (systemOfCheckedSeed physics tileSet manifest tree hseed))
    (proposal : BoundaryProposal d Label)
    (hboundary : seedBoundaryCheckB physics tileSet manifest tree hseed
      proposal = true)
    (hatlas : checkPositiveBondAtlas
      (systemOfCheckedSeed physics tileSet manifest tree hseed) atlas = true)
    (position : Geometry.Position d) (tile : PhysicalTile d Label) :
    (position, tile) ∈
        ContactPolicy.doorMoves (proposedLiveBoundary proposal) ↔
      (systemOfCheckedSeed physics tileSet manifest tree hseed).CanAttach
        (systemOfCheckedSeed physics tileSet manifest tree hseed).seedState
        position tile := by
  let S : System d Label :=
    systemOfCheckedSeed physics tileSet manifest tree hseed
  have hproposal :
      boundaryCheckB S S.seedState manifest.supportFinset proposal = true := by
    simpa [S, seedBoundaryCheckB] using hboundary
  have hatlas' : checkPositiveBondAtlas S atlas = true := by
    simpa [S] using hatlas
  have hpolicy :
      ContactPolicy.checkFacePolicy S S.seedState manifest.supportFinset atlas
        (proposedLiveBoundary proposal) = true :=
    proposedLivePolicyAccepted S S.seedState manifest.supportFinset atlas
      proposal hproposal hatlas'
  have hconfined :
      ∀ p ∈ S.seedState.1.support, p ∈ manifest.supportFinset := by
    simpa [S] using checkedSeed_support_confined
      physics tileSet manifest tree hseed
  change
    (position, tile) ∈
        ContactPolicy.doorMoves (proposedLiveBoundary proposal) ↔
      S.CanAttach S.seedState position tile
  exact ContactPolicy.mem_doorMoves_iff_canAttach
    S rfl S.seedState manifest.supportFinset atlas
      (proposedLiveBoundary proposal) hpolicy hconfined position tile


/-- The same exact classification in the usual `CanAttach ↔ membership`
orientation. -/
theorem canAttach_iff_mem_proposedSeedMoves
    (physics : GluePhysics Label)
    (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) (tree : SpanningTreeCert d)
    (hseed : seedGraphCheckB physics tileSet manifest tree = true)
    (atlas : PositiveBondAtlas
      (systemOfCheckedSeed physics tileSet manifest tree hseed))
    (proposal : BoundaryProposal d Label)
    (hboundary : seedBoundaryCheckB physics tileSet manifest tree hseed
      proposal = true)
    (hatlas : checkPositiveBondAtlas
      (systemOfCheckedSeed physics tileSet manifest tree hseed) atlas = true)
    (position : Geometry.Position d) (tile : PhysicalTile d Label) :
    (systemOfCheckedSeed physics tileSet manifest tree hseed).CanAttach
        (systemOfCheckedSeed physics tileSet manifest tree hseed).seedState
        position tile ↔
      (position, tile) ∈
        ContactPolicy.doorMoves (proposedLiveBoundary proposal) :=
  (mem_proposedSeedMoves_iff_canAttach
    physics tileSet manifest tree hseed atlas proposal hboundary hatlas
      position tile).symm


/-- The D1 base certificate: an exact carried frontier for the checked seed. -/
def initialEnabledFrontier
    (physics : GluePhysics Label)
    (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) (tree : SpanningTreeCert d)
    (hseed : seedGraphCheckB physics tileSet manifest tree = true)
    (atlas : PositiveBondAtlas
      (systemOfCheckedSeed physics tileSet manifest tree hseed))
    (proposal : BoundaryProposal d Label)
    (hboundary : seedBoundaryCheckB physics tileSet manifest tree hseed
      proposal = true)
    (hatlas : checkPositiveBondAtlas
      (systemOfCheckedSeed physics tileSet manifest tree hseed) atlas = true) :
    EnabledFrontier
      (systemOfCheckedSeed physics tileSet manifest tree hseed)
      (systemOfCheckedSeed physics tileSet manifest tree hseed).seedState where
  moves := ContactPolicy.doorMoves (proposedLiveBoundary proposal)
  exact := by
    intro position tile
    exact mem_proposedSeedMoves_iff_canAttach
      physics tileSet manifest tree hseed atlas proposal hboundary hatlas
        position tile


@[simp]
theorem initialEnabledFrontier_moves
    (physics : GluePhysics Label)
    (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) (tree : SpanningTreeCert d)
    (hseed : seedGraphCheckB physics tileSet manifest tree = true)
    (atlas : PositiveBondAtlas
      (systemOfCheckedSeed physics tileSet manifest tree hseed))
    (proposal : BoundaryProposal d Label)
    (hboundary : seedBoundaryCheckB physics tileSet manifest tree hseed
      proposal = true)
    (hatlas : checkPositiveBondAtlas
      (systemOfCheckedSeed physics tileSet manifest tree hseed) atlas = true) :
    (initialEnabledFrontier physics tileSet manifest tree hseed atlas proposal
      hboundary hatlas).moves =
        ContactPolicy.doorMoves (proposedLiveBoundary proposal) := rfl


end InitialFrontier
end FiniteSeed
end Checker
end Tile
