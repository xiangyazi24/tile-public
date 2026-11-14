/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Frontier
public import Tile.Gadgets.Footprint
public import Tile.Checker.PhysicalBonds

@[expose] public section


/-!
# Finite occupied-face frontier for temperature-one systems

An attachment may be queried at an arbitrary lattice position, but at
temperature one it must receive a positive bond from one occupied unit
neighbor.  If all occupied cells lie in a named finite carrier, it is therefore
enough to enumerate the outward faces of the actual physical occupants in that
carrier.

This file makes that reduction executable.  `contactMoves` contains no
`CanAttach` call: it unions the six-face `ATAM.newMoves` tables of the actual
occupied `(position, tile)` pairs.  Its main theorem identifies membership with
whole-lattice `CanAttach`.  `atlasContactMoves` replaces each direct physical
receiver scan by an accepted global positive-bond atlas and is proved equal to
the same semantic frontier.

The carrier hypothesis is only occupied-support confinement.  No expected
route, readiness predicate, reachability witness, or frontier equation occurs
in the definitions.
-/

namespace Tile
namespace Checker
namespace ContactFrontier

open Tile.ATAM Tile.Gadgets

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable [DecidableEq (Geometry.Position d)]
variable [DecidableEq (TileType d (GluePort Label))]

abbrev PhysicalMove (d : ℕ) (Label : Type*) :=
  Geometry.Position d × TileType d (GluePort Label)

/-- Exact physical occupants found inside a finite carrier.  The state, rather
than a parallel role manifest, supplies both the positions and tile values. -/
def occupiedSites (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d)) :
    Finset (PhysicalMove d Label) :=
  (carrier ×ˢ S.tileSet).filter fun site =>
    before.1 site.1 = some site.2

omit [DecidableEq (Geometry.Position d)] in
@[simp]
theorem mem_occupiedSites_iff (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (position : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    (position, tile) ∈ occupiedSites S before carrier ↔
      position ∈ carrier ∧ tile ∈ S.tileSet ∧
        before.1 position = some tile := by
  simp [occupiedSites, and_assoc]

/-- One oriented face of an actual occupied physical tile. -/
structure OccupiedFace (d : ℕ) (Label : Type*) where
  ownerPosition : Geometry.Position d
  ownerTile : TileType d (GluePort Label)
  direction : Geometry.Direction d
  deriving DecidableEq

namespace OccupiedFace

def target (face : OccupiedFace d Label) : Geometry.Position d :=
  nbr face.ownerPosition face.direction

def geometricFace (face : OccupiedFace d Label) : Geometry.Face d :=
  Geometry.Face.mk face.ownerPosition face.direction

end OccupiedFace

/-- All oriented faces of the actual occupants in the finite carrier. -/
def occupiedFaces (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d)) :
    Finset (OccupiedFace d Label) :=
  ((occupiedSites S before carrier) ×ˢ
      (Finset.univ : Finset (Geometry.Direction d))).image fun entry =>
    ⟨entry.1.1, entry.1.2, entry.2⟩

omit [DecidableEq (Geometry.Position d)] in
@[simp]
theorem mem_occupiedFaces_iff (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (face : OccupiedFace d Label) :
    face ∈ occupiedFaces S before carrier ↔
      (face.ownerPosition, face.ownerTile) ∈
        occupiedSites S before carrier := by
  simp only [occupiedFaces, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, and_true]
  constructor
  · rintro ⟨entry, hentry, rfl⟩
    exact hentry
  · intro hsite
    exact ⟨((face.ownerPosition, face.ownerTile), face.direction),
      hsite, rfl⟩

/-- The finite frontier generated directly from every actual occupied site.
`newMoves` itself expands all oriented faces and filters by far-side vacancy
and positive physical receivers. -/
def contactMoves (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d)) :
    Finset (PhysicalMove d Label) :=
  (occupiedSites S before carrier).biUnion fun site =>
    newMoves S before.1 site.1 site.2

omit [DecidableEq (Geometry.Position d)] in
/-- A state value inside a confined support is represented in the finite
occupied-site table. -/
theorem mem_occupiedSites_of_value (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (hconfined : ∀ position ∈ before.1.support, position ∈ carrier)
    {position : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (hvalue : before.1 position = some tile) :
    (position, tile) ∈ occupiedSites S before carrier := by
  rw [mem_occupiedSites_iff]
  refine ⟨hconfined position ?_, before.2.1 position tile hvalue, hvalue⟩
  simp [Configuration.support, hvalue]

/-- The finite occupied-face computation is exactly whole-lattice attachment
at temperature one.  Multiple occupied supports are allowed: membership is a
finite union, and either side of the equivalence needs only one positive
support witness. -/
theorem mem_contactMoves_iff_canAttach (S : System d Label)
    (htemperature : S.temperature = 1) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (hconfined : ∀ position ∈ before.1.support, position ∈ carrier)
    (position : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    (position, tile) ∈ contactMoves S before carrier ↔
      S.CanAttach before position tile := by
  constructor
  · intro hmove
    rcases Finset.mem_biUnion.mp hmove with ⟨site, hsite, hnew⟩
    rcases site with ⟨ownerPosition, ownerTile⟩
    change (position, tile) ∈
      newMoves S before.1 ownerPosition ownerTile at hnew
    have hoccupied :=
      (mem_occupiedSites_iff S before carrier ownerPosition ownerTile).mp hsite
    rcases (mem_newMoves.mp hnew) with
      ⟨htile, hvacant, direction, hneighbor, hbond⟩
    apply (canAttach_one_neighbor_iff S htemperature before position tile).2
    refine ⟨htile, hvacant, direction, ownerTile, ?_, hoccupied.2.1, ?_⟩
    · change before.1 (nbr position direction) = some ownerTile
      rw [hneighbor]
      exact hoccupied.2.2
    · simpa [bondStrength] using hbond
  · intro hattach
    rcases (canAttach_one_neighbor_iff S htemperature before position tile).1
        hattach with
      ⟨htile, hvacant, direction, neighbor, hneighbor, hneighborMem, hbond⟩
    refine Finset.mem_biUnion.mpr
      ⟨(nbr position direction, neighbor), ?_, ?_⟩
    · apply mem_occupiedSites_of_value S before carrier hconfined
      simpa [nbr] using hneighbor
    · apply mem_newMoves.mpr
      refine ⟨htile, hvacant, direction, rfl, ?_⟩
      simpa [bondStrength] using hbond

/-- Package the exact finite occupied-face computation as the carried semantic
frontier of the same state.

The move field is definitionally `contactMoves`, so any separately checked
equation reducing that finite computation to a singleton can be passed
unchanged to a consumer such as `ForcedPrefix.rebuild_of_frontiers`.  This
adapter adds no route, uniqueness, or reachability premise. -/
def enabledFrontier (S : System d Label)
    (htemperature : S.temperature = 1) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (hconfined : ∀ position ∈ before.1.support, position ∈ carrier) :
    EnabledFrontier S before where
  moves := contactMoves S before carrier
  exact := mem_contactMoves_iff_canAttach
    S htemperature before carrier hconfined

/-! ## Independent physical-atlas implementation -/

omit [DecidableEq (Geometry.Position d)]
    [DecidableEq (TileType d (GluePort Label))] in
/-- The receiver fiber computed by an accepted physical atlas is exactly the
existing direct `incomingTiles` scan on one producer face. -/
theorem receiverFiber_eq_incomingTiles (S : System d Label)
    (atlas : PositiveBondAtlas S)
    (hcheck : checkPositiveBondAtlas S atlas = true)
    {producer : TileType d (GluePort Label)}
    (hproducer : producer ∈ S.tileSet)
    (outward : Geometry.Direction d) :
    Checker.receiverFiber S atlas producer outward =
      incomingTiles S producer outward := by
  ext candidate
  rw [Checker.mem_receiverFiber_iff S atlas hcheck hproducer outward,
    mem_incomingTiles]
  constructor
  · rintro ⟨hcandidate, hbond⟩
    refine ⟨hcandidate, ?_⟩
    rw [← bondStrength_reverse S.glue.interactionLaw producer candidate
      outward] at hbond
    simpa [bondStrength] using hbond
  · rintro ⟨hcandidate, hbond⟩
    refine ⟨hcandidate, ?_⟩
    have hreverse :
        0 < bondStrength S.glue.interactionLaw candidate producer
          outward.opposite := by
      simpa [bondStrength] using hbond
    rw [bondStrength_reverse S.glue.interactionLaw producer candidate outward]
      at hreverse
    exact hreverse

/-- Six-face moves generated from the accepted global physical bond atlas. -/
def atlasNewMoves (S : System d Label) (before : S.State)
    (atlas : PositiveBondAtlas S) (ownerPosition : Geometry.Position d)
    (ownerTile : TileType d (GluePort Label)) :
    Finset (PhysicalMove d Label) :=
  (vacantOutDirs before.1 ownerPosition).biUnion fun outward =>
    (Checker.receiverFiber S atlas ownerTile outward).image fun tile =>
      (nbr ownerPosition outward, tile)

theorem atlasNewMoves_eq_newMoves (S : System d Label) (before : S.State)
    (atlas : PositiveBondAtlas S)
    (hcheck : checkPositiveBondAtlas S atlas = true)
    {ownerTile : TileType d (GluePort Label)}
    (hownerTile : ownerTile ∈ S.tileSet)
    (ownerPosition : Geometry.Position d) :
    atlasNewMoves S before atlas ownerPosition ownerTile =
      newMoves S before.1 ownerPosition ownerTile := by
  apply Finset.biUnion_congr rfl
  intro outward _houtward
  rw [receiverFiber_eq_incomingTiles S atlas hcheck hownerTile outward]

/-- The finite frontier generated from the accepted global physical atlas. -/
def atlasContactMoves (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (atlas : PositiveBondAtlas S) : Finset (PhysicalMove d Label) :=
  (occupiedSites S before carrier).biUnion fun site =>
    atlasNewMoves S before atlas site.1 site.2

theorem atlasContactMoves_eq_contactMoves (S : System d Label)
    (before : S.State) (carrier : Finset (Geometry.Position d))
    (atlas : PositiveBondAtlas S)
    (hcheck : checkPositiveBondAtlas S atlas = true) :
    atlasContactMoves S before carrier atlas =
      contactMoves S before carrier := by
  apply Finset.biUnion_congr rfl
  intro site hsite
  rcases site with ⟨ownerPosition, ownerTile⟩
  have hownerTile : ownerTile ∈ S.tileSet :=
    ((mem_occupiedSites_iff S before carrier ownerPosition ownerTile).mp
      hsite).2.1
  exact atlasNewMoves_eq_newMoves S before atlas hcheck hownerTile ownerPosition

/-- Accepted physical-atlas enumeration has the same exact whole-lattice
semantics as the direct face computation. -/
theorem mem_atlasContactMoves_iff_canAttach (S : System d Label)
    (htemperature : S.temperature = 1) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (atlas : PositiveBondAtlas S)
    (hcheck : checkPositiveBondAtlas S atlas = true)
    (hconfined : ∀ position ∈ before.1.support, position ∈ carrier)
    (position : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    (position, tile) ∈ atlasContactMoves S before carrier atlas ↔
      S.CanAttach before position tile := by
  rw [atlasContactMoves_eq_contactMoves S before carrier atlas hcheck]
  exact mem_contactMoves_iff_canAttach S htemperature before carrier hconfined
    position tile

end ContactFrontier
end Checker
end Tile
