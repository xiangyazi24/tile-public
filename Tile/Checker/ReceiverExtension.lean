/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.InventoryExtension
public import Tile.Checker.ContactFrontier

@[expose] public section


/-!
# Receiver-fiber seals under physical inventory extension

An exact receiver theorem proved against a partial tile inventory is not
automatically stable when more physical tiles are added.  It transports to a
later system exactly when every newly admitted physical tile has zero bond on
the protected producer face.  This file states that condition directly over
extensional tiles and provides a finite Boolean checker for it.

The result is deliberately face-local.  A later component may open a new
intentional seam on one face while retaining previously checked fibers on all
other sealed faces.  No role constructor, namespace disjointness claim,
frontier equation, state invariant, or reachability premise occurs here.
-/

namespace Tile
namespace Checker

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Canonical accepted atlas computed from the exact system inventory.  It is
recomputed after every extension rather than transported as dependent data. -/
def kernelPositiveBondAtlas (S : System d Label) : PositiveBondAtlas S where
  positive := expectedPositiveBonds S

@[simp]
theorem checkKernelPositiveBondAtlas_eq_true (S : System d Label) :
    checkPositiveBondAtlas S (kernelPositiveBondAtlas S) = true := by
  simp [kernelPositiveBondAtlas, checkPositiveBondAtlas]

/-- The new physical tiles of `extended` contribute no receiver across one
face of an existing producer.  Membership is tested in the two extensional
system tile sets; aliases are therefore already deduplicated. -/
def FaceExtensionSeal (base extended : System d Label)
    (producer : TileType d (GluePort Label))
    (outward : Geometry.Direction d) : Prop :=
  ∀ candidate, candidate ∈ extended.tileSet →
    candidate ∉ base.tileSet →
      bondStrength extended.glue.interactionLaw
        producer candidate outward = 0

/-- Direct finite check of the face-extension seal. -/
def faceExtensionSealB (base extended : System d Label)
    (producer : TileType d (GluePort Label))
    (outward : Geometry.Direction d) : Bool :=
  decide
    ((extended.tileSet.filter fun candidate =>
      candidate ∈ base.tileSet ∨
        bondStrength extended.glue.interactionLaw
          producer candidate outward = 0) = extended.tileSet)

@[simp]
theorem faceExtensionSealB_eq_true_iff
    (base extended : System d Label)
    (producer : TileType d (GluePort Label))
    (outward : Geometry.Direction d) :
    faceExtensionSealB base extended producer outward = true ↔
      FaceExtensionSeal base extended producer outward := by
  constructor
  · intro hcheck candidate hextended hnew
    have hequality :
        (extended.tileSet.filter fun candidate =>
          candidate ∈ base.tileSet ∨
            bondStrength extended.glue.interactionLaw
              producer candidate outward = 0) = extended.tileSet :=
      of_decide_eq_true hcheck
    have hfiltered : candidate ∈
        extended.tileSet.filter fun candidate =>
          candidate ∈ base.tileSet ∨
            bondStrength extended.glue.interactionLaw
              producer candidate outward = 0 := by
      rw [hequality]
      exact hextended
    rcases (Finset.mem_filter.mp hfiltered).2 with hold | hzero
    · exact (hnew hold).elim
    · exact hzero
  · intro hseal
    apply decide_eq_true
    ext candidate
    constructor
    · exact fun h => (Finset.mem_filter.mp h).1
    · intro hextended
      apply Finset.mem_filter.mpr
      refine ⟨hextended, ?_⟩
      by_cases hold : candidate ∈ base.tileSet
      · exact Or.inl hold
      · exact Or.inr (hseal candidate hextended hold)

/-- Exact receivers in an enlarged carrier are equivalent to exact receivers
in the old carrier plus the zero-bond seal on every genuinely new physical
tile.  `allowed` must already belong to the old carrier; otherwise a new tile
could be named on the right while being deliberately absent from the old
fiber. -/
theorem exactReceivers_extension_iff
    (base extended : System d Label)
    (hphysics : extended.glue = base.glue)
    (hinventory : base.tileSet ⊆ extended.tileSet)
    (producer : TileType d (GluePort Label))
    (outward : Geometry.Direction d)
    (allowed : Finset (TileType d (GluePort Label)))
    (hallowed : allowed ⊆ base.tileSet) :
    ExactReceivers extended producer outward allowed ↔
      ExactReceivers base producer outward allowed ∧
        FaceExtensionSeal base extended producer outward := by
  constructor
  · intro hexact
    constructor
    · intro candidate hcandidate
      have hextended : candidate ∈ extended.tileSet :=
        hinventory hcandidate
      have hcand := hexact candidate hextended
      simpa only [hphysics] using hcand
    · intro candidate hextended hnew
      apply Nat.eq_zero_of_not_pos
      intro hpositive
      have hallowedCandidate : candidate ∈ allowed :=
        (hexact candidate hextended).mp hpositive
      exact hnew (hallowed hallowedCandidate)
  · rintro ⟨hbase, hseal⟩
    intro candidate hextended
    by_cases hcandidate : candidate ∈ base.tileSet
    · have hcand := hbase candidate hcandidate
      simpa only [hphysics] using hcand
    · have hzero := hseal candidate hextended hcandidate
      have hnotAllowed : candidate ∉ allowed := fun hmem =>
        hcandidate (hallowed hmem)
      constructor
      · intro hpositive
        rw [hzero] at hpositive
        omega
      · intro hmem
        exact (hnotAllowed hmem).elim

/-- One newly admitted positive receiver is an explicit counterexample to
transporting an old exact fiber whose allowed set stays inside the old
inventory. -/
theorem not_exactReceivers_of_new_positive_receiver
    (base extended : System d Label)
    (producer candidate : TileType d (GluePort Label))
    (outward : Geometry.Direction d)
    (allowed : Finset (TileType d (GluePort Label)))
    (hallowed : allowed ⊆ base.tileSet)
    (hextended : candidate ∈ extended.tileSet)
    (hnew : candidate ∉ base.tileSet)
    (hpositive : 0 < bondStrength extended.glue.interactionLaw
      producer candidate outward) :
    ¬ExactReceivers extended producer outward allowed := by
  intro hexact
  have hmem : candidate ∈ allowed :=
    (hexact candidate hextended).mp hpositive
  exact hnew (hallowed hmem)

/-! ## Whole-boundary seals for additive system extensions -/

section Boundary

open ContactFrontier

variable [DecidableEq (Geometry.Position d)]
variable [DecidableEq (TileType d (GluePort Label))]

/-- Every new physical tile is inert across every vacant face of every actual
occupied site in the named carrier.  The state and occupied faces come from
the base system; the receiver test uses the literally enlarged system. -/
def BoundaryExtensionSeal (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (added : Finset (TileType d (GluePort Label))) : Prop :=
  ∀ face ∈ occupiedFaces S before carrier,
    Configuration.Vacant before.1 face.target →
      FaceExtensionSeal S (S.extendInventory added)
        face.ownerTile face.direction

/-- Finite reflection of the whole-boundary extension seal. -/
def boundaryExtensionSealB (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (added : Finset (TileType d (GluePort Label))) : Bool :=
  decide
    (((occupiedFaces S before carrier).filter fun face =>
      (before.1 face.target).isNone = false ∨
        faceExtensionSealB S (S.extendInventory added)
          face.ownerTile face.direction = true) =
      occupiedFaces S before carrier)

omit [DecidableEq (Geometry.Position d)] in
@[simp]
theorem boundaryExtensionSealB_eq_true_iff
    (S : System d Label) (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (added : Finset (TileType d (GluePort Label))) :
    boundaryExtensionSealB S before carrier added = true ↔
      BoundaryExtensionSeal S before carrier added := by
  constructor
  · intro hcheck face hface hvacant
    have hequality :
        ((occupiedFaces S before carrier).filter fun face =>
          (before.1 face.target).isNone = false ∨
            faceExtensionSealB S (S.extendInventory added)
              face.ownerTile face.direction = true) =
          occupiedFaces S before carrier :=
      of_decide_eq_true hcheck
    have hfiltered : face ∈
        (occupiedFaces S before carrier).filter fun face =>
          (before.1 face.target).isNone = false ∨
            faceExtensionSealB S (S.extendInventory added)
              face.ownerTile face.direction = true := by
      rw [hequality]
      exact hface
    rcases (Finset.mem_filter.mp hfiltered).2 with hoccupied | hseal
    · have hisNone : (before.1 face.target).isNone = true :=
        (isNone_iff_vacant before.1 face.target).2 hvacant
      rw [hisNone] at hoccupied
      contradiction
    · exact
        (faceExtensionSealB_eq_true_iff
          S (S.extendInventory added) face.ownerTile face.direction).1 hseal
  · intro hseal
    apply decide_eq_true
    ext face
    constructor
    · exact fun h => (Finset.mem_filter.mp h).1
    · intro hface
      apply Finset.mem_filter.mpr
      refine ⟨hface, ?_⟩
      cases hvalue : before.1 face.target with
      | none =>
          right
          apply
            (faceExtensionSealB_eq_true_iff
              S (S.extendInventory added) face.ownerTile face.direction).2
          apply hseal face hface
          exact hvalue
      | some tile =>
          left
          simp

omit [DecidableEq (Geometry.Position d)] in
/-- Under a checked boundary seal, additive inventory extension preserves the
complete temperature-one attachment relation at the named state.  The support
confinement premise is derived separately from the genuine run which produced
that state. -/
theorem canAttach_extendInventory_iff
    (S : System d Label) (htemperature : S.temperature = 1)
    (before : S.State) (carrier : Finset (Geometry.Position d))
    (added : Finset (TileType d (GluePort Label)))
    (hconfined : ∀ position ∈ before.1.support, position ∈ carrier)
    (hseal : BoundaryExtensionSeal S before carrier added)
    (position : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    (S.extendInventory added).CanAttach
        (S.liftState added before) position tile ↔
      S.CanAttach before position tile := by
  constructor
  · intro hextended
    rcases
        (canAttach_one_neighbor_iff
          (S.extendInventory added) htemperature
          (S.liftState added before) position tile).1 hextended with
      ⟨htile, hvacant, direction, neighbor, hneighbor,
        _hneighborExtended, hpositive⟩
    by_cases hold : tile ∈ S.tileSet
    · apply (canAttach_one_neighbor_iff S htemperature
        before position tile).2
      refine ⟨hold, hvacant, direction, neighbor, hneighbor, ?_, hpositive⟩
      exact before.2.1 _ _ hneighbor
    · let face : OccupiedFace d Label :=
        ⟨Geometry.Position.translate direction.step position,
          neighbor, direction.opposite⟩
      have hface : face ∈ occupiedFaces S before carrier := by
        apply (mem_occupiedFaces_iff S before carrier face).2
        apply mem_occupiedSites_of_value S before carrier hconfined
        exact hneighbor
      have hfaceTarget : face.target = position := by
        simp [face, OccupiedFace.target, nbr]
      have hfaceVacant : Configuration.Vacant before.1 face.target := by
        simpa [hfaceTarget] using hvacant
      have hzero := hseal face hface hfaceVacant tile htile hold
      have hzero' :
          bondStrength (S.extendInventory added).glue.interactionLaw
              neighbor tile direction.opposite = 0 := by
        simpa [face] using hzero
      have hreverse :
          bondStrength (S.extendInventory added).glue.interactionLaw
              neighbor tile direction.opposite =
            bondStrength (S.extendInventory added).glue.interactionLaw
              tile neighbor direction :=
        bondStrength_reverse
          (S.extendInventory added).glue.interactionLaw
          tile neighbor direction
      have hforward :
          bondStrength (S.extendInventory added).glue.interactionLaw
              tile neighbor direction = 0 := by
        rw [← hreverse]
        exact hzero'
      rw [hforward] at hpositive
      omega
  · exact S.canAttach_lift added

/-- The direct occupied-face move computation is invariant under a sealed
additive extension.  The proof passes through its whole-lattice
temperature-one semantics; neither side is accepted as a frontier premise. -/
theorem contactMoves_extendInventory_eq
    (S : System d Label) (htemperature : S.temperature = 1)
    (before : S.State) (carrier : Finset (Geometry.Position d))
    (added : Finset (TileType d (GluePort Label)))
    (hconfined : ∀ position ∈ before.1.support, position ∈ carrier)
    (hseal : BoundaryExtensionSeal S before carrier added) :
    contactMoves (S.extendInventory added)
        (S.liftState added before) carrier =
      contactMoves S before carrier := by
  ext move
  rcases move with ⟨position, tile⟩
  rw [mem_contactMoves_iff_canAttach
      (S.extendInventory added) htemperature
      (S.liftState added before) carrier]
  · rw [canAttach_extendInventory_iff S htemperature before carrier
      added hconfined hseal position tile]
    exact (mem_contactMoves_iff_canAttach
      S htemperature before carrier hconfined position tile).symm
  · intro occupied hoccupied
    exact hconfined occupied (by simpa using hoccupied)

/-- Recomputing the accepted kernel atlas on each side gives the same exact
contact frontier after a sealed additive extension. -/
theorem atlasContactMoves_extendInventory_eq
    (S : System d Label) (htemperature : S.temperature = 1)
    (before : S.State) (carrier : Finset (Geometry.Position d))
    (added : Finset (TileType d (GluePort Label)))
    (hconfined : ∀ position ∈ before.1.support, position ∈ carrier)
    (hseal : BoundaryExtensionSeal S before carrier added) :
    atlasContactMoves (S.extendInventory added)
        (S.liftState added before) carrier
        (kernelPositiveBondAtlas (S.extendInventory added)) =
      atlasContactMoves S before carrier (kernelPositiveBondAtlas S) := by
  rw [atlasContactMoves_eq_contactMoves
      (S.extendInventory added) (S.liftState added before) carrier
      (kernelPositiveBondAtlas (S.extendInventory added))
      (checkKernelPositiveBondAtlas_eq_true (S.extendInventory added))]
  rw [atlasContactMoves_eq_contactMoves S before carrier
      (kernelPositiveBondAtlas S)
      (checkKernelPositiveBondAtlas_eq_true S)]
  exact contactMoves_extendInventory_eq S htemperature before carrier added
    hconfined hseal

end Boundary

end Checker

namespace ATAM.EnabledFrontier

open Checker

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable [DecidableEq (Geometry.Position d)]
variable [DecidableEq (TileType d (GluePort Label))]

/-- An exact frontier survives a sealed additive inventory extension with
literally the same finite move set.

The support carrier and boundary seal are the only hypotheses that rule out
new attachments.  Reachability, route shape, and singleton-frontier claims are
not hidden in this adapter. -/
def liftInventory_of_boundarySeal {S : System d Label} {before : S.State}
    (F : EnabledFrontier S before) (htemperature : S.temperature = 1)
    (carrier : Finset (Geometry.Position d))
    (added : Finset (TileType d (GluePort Label)))
    (hconfined : ∀ position ∈ before.1.support, position ∈ carrier)
    (hseal : BoundaryExtensionSeal S before carrier added) :
    EnabledFrontier (S.extendInventory added) (S.liftState added before) where
  moves := F.moves
  exact := by
    intro position tile
    rw [F.exact,
      canAttach_extendInventory_iff S htemperature before carrier added
        hconfined hseal position tile]

end ATAM.EnabledFrontier

end Tile

#check Tile.Checker.FaceExtensionSeal
#check Tile.Checker.kernelPositiveBondAtlas
#check Tile.Checker.exactReceivers_extension_iff
#check Tile.Checker.not_exactReceivers_of_new_positive_receiver
#check Tile.Checker.BoundaryExtensionSeal
#check Tile.Checker.canAttach_extendInventory_iff
#check Tile.Checker.contactMoves_extendInventory_eq
#check Tile.Checker.atlasContactMoves_extendInventory_eq
#check Tile.ATAM.EnabledFrontier.liftInventory_of_boundarySeal

#print axioms Tile.Checker.exactReceivers_extension_iff
#print axioms Tile.Checker.not_exactReceivers_of_new_positive_receiver
#print axioms Tile.Checker.canAttach_extendInventory_iff
#print axioms Tile.Checker.contactMoves_extendInventory_eq
#print axioms Tile.Checker.atlasContactMoves_extendInventory_eq
#print axioms Tile.ATAM.EnabledFrontier.liftInventory_of_boundarySeal
