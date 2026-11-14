/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.FiniteRun
public import Tile.ATAM.QuarterTurn

@[expose] public section


/-!
# Quarter-turn covariance of complete aTAM dynamics

The local rotation laws in `Tile.ATAM.QuarterTurn` show that one attachment
neighborhood is unchanged when positions, face directions, and fixed-orientation
tile types are rotated together.  This file lifts that fact through the whole
standard aTAM semantics: legal systems, legal states, one-step growth, explicit
placement histories, finite production, and genuine omega production.

The action is a change of coordinates, not a permission to rotate a tile while
placing it.  A source tile is first converted into a distinct fixed-orientation
tile type by precomposing its face function with the inverse direction turn;
that converted type is what belongs to the rotated system inventory.
-/

namespace Tile
namespace ATAM

open Geometry

namespace QuarterTurnDynamics

variable {Label : Type*}

/-! ## Oriented faces, support, and global seed predicates

System construction needs more than the local enabledness theorem.  The seed
must retain finite support, grid connectivity, and every weighted-cut
certificate.  The following lemmas transport those three properties through
the same bijection used for positions and tile faces.
-/

/-- Rotate an oriented face by rotating both its owning cell and its outward
direction.  This is the face-level action whose endpoint equation makes cut
certificates covariant. -/
def rotateFace (q : QuarterTurn) (face : Face 3) : Face 3 :=
  ⟨q.rotatePosition face.cell, q.rotateDirection face.direction⟩

@[simp]
theorem rotateFace_cell (q : QuarterTurn) (face : Face 3) :
    (rotateFace q face).cell = q.rotatePosition face.cell := rfl

/-- The far endpoint of a rotated face is the rotation of the original far
endpoint; this is the geometric content needed by both paths and cuts. -/
@[simp]
theorem rotateFace_neighbor (q : QuarterTurn) (face : Face 3) :
    (rotateFace q face).neighbor = q.rotatePosition face.neighbor := by
  simpa only [rotateFace, Face.neighbor] using
    (q.rotate_step face.cell face.direction).symm

/-- Inverse quarter turns cancel on oriented faces. -/
@[simp]
theorem rotateFace_inverse (q : QuarterTurn) (face : Face 3) :
    rotateFace q.inverse (rotateFace q face) = face := by
  apply Face.ext <;> simp [rotateFace]

/-- Quarter-turn rotation is injective on oriented faces. -/
theorem rotateFace_injective (q : QuarterTurn) :
    Function.Injective (rotateFace q) := by
  intro first second h
  have hinverse := congrArg (rotateFace q.inverse) h
  simpa using hinverse

/-- Rotating an oriented face and both endpoint tile types preserves its
physical bond strength exactly. -/
theorem faceStrength_rotate {PortState : Type*}
    (law : Model.InteractionLaw PortState)
    (q : QuarterTurn) (assembly : RawAssembly 3 PortState)
    (face : Face 3) :
    faceStrength law (rotateRawAssembly q assembly) (rotateFace q face) =
      faceStrength law assembly face := by
  unfold faceStrength
  simp only [rotateFace_cell, rotateFace_neighbor]
  rw [rotateRawAssembly_apply_rotate, rotateRawAssembly_apply_rotate]
  cases hcell : assembly face.cell with
  | none => rfl
  | some tile =>
      cases hneighbor : assembly face.neighbor with
      | none => rfl
      | some neighbor =>
          simpa [rotateFace] using
            bondStrength_rotate law q tile neighbor face.direction

/-- A source cell is occupied exactly when its rotated image is occupied in
the simultaneously rotated raw assembly. -/
theorem mem_support_rotate_iff {PortState : Type*} (q : QuarterTurn)
    (assembly : RawAssembly 3 PortState) (p : Position 3) :
    q.rotatePosition p ∈ (rotateRawAssembly q assembly).support ↔
      p ∈ assembly.support := by
  change rotateRawAssembly q assembly (q.rotatePosition p) ≠ none ↔
    assembly p ≠ none
  rw [rotateRawAssembly_apply_rotate]
  cases assembly p <;> simp

/-- The support of a rotated assembly is precisely the set-theoretic image of
the original support under the lattice rotation. -/
theorem support_rotate {PortState : Type*} (q : QuarterTurn)
    (assembly : RawAssembly 3 PortState) :
    (rotateRawAssembly q assembly).support =
      q.rotatePosition '' assembly.support := by
  ext p
  constructor
  · intro hp
    refine ⟨q.inverse.rotatePosition p, ?_, ?_⟩
    · have hmem := (mem_support_rotate_iff q assembly
          (q.inverse.rotatePosition p)).mp ?_
      · exact hmem
      · simpa using hp
    · simp
  · rintro ⟨source, hsource, rfl⟩
    exact (mem_support_rotate_iff q assembly source).mpr hsource

/-- Finite support is invariant under a quarter turn. -/
theorem finite_support_rotate_iff {PortState : Type*} (q : QuarterTurn)
    (assembly : RawAssembly 3 PortState) :
    (rotateRawAssembly q assembly).support.Finite ↔ assembly.support.Finite := by
  constructor
  · intro hfinite
    have himage :
        (q.inverse.rotatePosition ''
          (rotateRawAssembly q assembly).support).Finite :=
      hfinite.image q.inverse.rotatePosition
    rw [← support_rotate q.inverse (rotateRawAssembly q assembly)] at himage
    simpa using himage
  · intro hfinite
    rw [support_rotate]
    exact hfinite.image q.rotatePosition

/-- Grid assemblyhood is preserved by simultaneous coordinate-and-payload
rotation.  A source path is mapped edge by edge using adjacency covariance. -/
theorem isAssembly_rotate {PortState : Type*} (q : QuarterTurn)
    {assembly : RawAssembly 3 PortState}
    (hassembly : IsAssembly assembly) :
    IsAssembly (rotateRawAssembly q assembly) := by
  constructor
  · rcases hassembly.nonempty with ⟨p, hp⟩
    exact ⟨q.rotatePosition p,
      (mem_support_rotate_iff q assembly p).mpr hp⟩
  · intro x hx y hy
    let sourceX := q.inverse.rotatePosition x
    let sourceY := q.inverse.rotatePosition y
    have hxSource : sourceX ∈ assembly.support := by
      apply (mem_support_rotate_iff q assembly sourceX).mp
      simpa [sourceX] using hx
    have hySource : sourceY ∈ assembly.support := by
      apply (mem_support_rotate_iff q assembly sourceY).mp
      simpa [sourceY] using hy
    have hpath := hassembly.connected hxSource hySource
    have hlift : ∀ {a b : Position 3},
        Relation.ReflTransGen
            (RestrictedEdge Adjacent assembly.support) a b →
          Relation.ReflTransGen
            (RestrictedEdge Adjacent
              (rotateRawAssembly q assembly).support)
            (q.rotatePosition a) (q.rotatePosition b) := by
      intro a b path
      apply path.lift q.rotatePosition
      intro first second edge
      exact ⟨
        (mem_support_rotate_iff q assembly first).mpr edge.1,
        (mem_support_rotate_iff q assembly second).mpr edge.2.1,
        (q.adjacent_rotate_iff first second).mpr edge.2.2⟩
    simpa [sourceX, sourceY] using hlift hpath

/-- Grid assemblyhood is exactly invariant under quarter-turn rotation. -/
theorem isAssembly_rotate_iff {PortState : Type*} (q : QuarterTurn)
    (assembly : RawAssembly 3 PortState) :
    IsAssembly (rotateRawAssembly q assembly) ↔ IsAssembly assembly := by
  constructor
  · intro hrotated
    have := isAssembly_rotate q.inverse hrotated
    simpa using this
  · exact isAssembly_rotate q

/-- Every weighted cut certificate rotates to a certificate with the same
finite face family and the same total weight. -/
theorem stable_rotate {PortState : Type*} (q : QuarterTurn)
    (law : Model.InteractionLaw PortState)
    {temperature : ℕ} {assembly : RawAssembly 3 PortState}
    (hstable : Stable temperature law assembly) :
    Stable temperature law (rotateRawAssembly q assembly) := by
  intro rotatedSide rotatedCut
  let sourceSide : Window 3 := fun p => rotatedSide (q.rotatePosition p)
  have sourceCut : NontrivialCut assembly sourceSide := by
    rcases rotatedCut with
      ⟨⟨falseCell, hfalseCell, hfalse⟩,
        ⟨trueCell, htrueCell, htrue⟩⟩
    refine ⟨⟨q.inverse.rotatePosition falseCell, ?_, ?_⟩,
      ⟨q.inverse.rotatePosition trueCell, ?_, ?_⟩⟩
    · apply (mem_support_rotate_iff q assembly
        (q.inverse.rotatePosition falseCell)).mp
      simpa using hfalseCell
    · simpa [sourceSide] using hfalse
    · apply (mem_support_rotate_iff q assembly
        (q.inverse.rotatePosition trueCell)).mp
      simpa using htrueCell
    · simpa [sourceSide] using htrue
  rcases hstable sourceSide sourceCut with
    ⟨sourceFaces, hsourceFaces, hweight⟩
  refine ⟨sourceFaces.image (rotateFace q), ?_, ?_⟩
  · intro rotatedFace hrotatedFace
    rcases Finset.mem_image.mp hrotatedFace with
      ⟨sourceFace, hsourceFace, rfl⟩
    rcases hsourceFaces sourceFace hsourceFace with
      ⟨hfalse, htrue, hpositive⟩
    refine ⟨?_, ?_, ?_⟩
    · exact hfalse
    · simpa [sourceSide] using htrue
    · unfold PositiveBond at hpositive ⊢
      simpa [faceStrength_rotate] using hpositive
  · calc
      temperature ≤
          ∑ face ∈ sourceFaces, faceStrength law assembly face := hweight
      _ = ∑ face ∈ sourceFaces.image (rotateFace q),
          faceStrength law (rotateRawAssembly q assembly) face := by
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro face hface
          exact (faceStrength_rotate law q assembly face).symm
        · exact (rotateFace_injective q).injOn

/-- Weighted-cut stability is exactly invariant under quarter-turn rotation. -/
theorem stable_rotate_iff {PortState : Type*} (q : QuarterTurn)
    (temperature : ℕ) (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 3 PortState) :
    Stable temperature law (rotateRawAssembly q assembly) ↔
      Stable temperature law assembly := by
  constructor
  · intro hrotated
    have := stable_rotate q.inverse law hrotated
    simpa using this
  · exact stable_rotate q law

/-! ## Rotated inventories, systems, and legal states

The system action closes the rotated tile family under exactly one chosen
quarter turn and rotates the seed by the matching coordinate action.  The
glue algebra and temperature are unchanged.  The preceding global lemmas
supply the seed proof fields, so legality is transported rather than assumed.
-/

/-- Inverse rotation also cancels when the inverse is applied first. -/
@[simp]
theorem rotateTile_inverse_right {PortState : Type*} (q : QuarterTurn)
    (tile : TileType 3 PortState) :
    rotateTile q (rotateTile q.inverse tile) = tile := by
  simpa using rotateTile_inverse q.inverse tile

/-- Inverse coordinate-and-tile rotation also cancels when the inverse turn
is applied first. -/
@[simp]
theorem rotateRawAssembly_inverse_right {PortState : Type*}
    (q : QuarterTurn) (assembly : RawAssembly 3 PortState) :
    rotateRawAssembly q (rotateRawAssembly q.inverse assembly) = assembly := by
  simpa using rotateRawAssembly_inverse q.inverse assembly

/-- The injective map on fixed-orientation tile types used by finite
inventories. -/
def rotateTileEmbedding {PortState : Type*} (q : QuarterTurn) :
    TileType 3 PortState ↪ TileType 3 PortState :=
  ⟨rotateTile q, rotateTile_injective q⟩

/-- Rotate every fixed-orientation type in a finite inventory.  This is an
image, not a closure under rotations: one selected orientation produces one
selected system. -/
def rotateTileSet {PortState : Type*} [DecidableEq PortState]
    (q : QuarterTurn) (inventory : Finset (TileType 3 PortState)) :
    Finset (TileType 3 PortState) :=
  inventory.map (rotateTileEmbedding q)

/-- A rotated source tile belongs to the rotated inventory exactly when the
source tile belongs to the original inventory. -/
@[simp]
theorem rotateTile_mem_rotateTileSet_iff {PortState : Type*}
    [DecidableEq PortState] (q : QuarterTurn)
    (inventory : Finset (TileType 3 PortState))
    (tile : TileType 3 PortState) :
    rotateTile q tile ∈ rotateTileSet q inventory ↔ tile ∈ inventory := by
  constructor
  · intro hmem
    rcases Finset.mem_map.mp hmem with ⟨source, hsource, heq⟩
    have hsourceEq : source = tile := by
      apply rotateTile_injective q
      exact heq
    simpa [hsourceEq] using hsource
  · intro hmem
    exact Finset.mem_map.mpr ⟨tile, hmem, rfl⟩

/-- Turning an inventory and then turning it back recovers the original
finite set extensionally. -/
@[simp]
theorem rotateTileSet_inverse {PortState : Type*} [DecidableEq PortState]
    (q : QuarterTurn) (inventory : Finset (TileType 3 PortState)) :
    rotateTileSet q.inverse (rotateTileSet q inventory) = inventory := by
  ext tile
  have houter := rotateTile_mem_rotateTileSet_iff q.inverse
    (rotateTileSet q inventory) (rotateTile q tile)
  have hinner := rotateTile_mem_rotateTileSet_iff q inventory tile
  simpa using houter.trans hinner

/-- Rotation commutes exactly with a fresh one-cell placement when both the
target coordinate and fixed-orientation payload are rotated. -/
theorem rotateRawAssembly_place {PortState : Type*} (q : QuarterTurn)
    (assembly : RawAssembly 3 PortState) (p : Position 3)
    (tile : TileType 3 PortState) :
    rotateRawAssembly q (assembly.place p tile) =
      (rotateRawAssembly q assembly).place (q.rotatePosition p)
        (rotateTile q tile) := by
  funext r
  by_cases hr : r = q.rotatePosition p
  · subst r
    simp [rotateRawAssembly, Configuration.place]
  · have hpreimage : q.inverse.rotatePosition r ≠ p := by
      intro h
      apply hr
      calc
        r = q.rotatePosition (q.inverse.rotatePosition r) := by simp
        _ = q.rotatePosition p := congrArg q.rotatePosition h
    simp [rotateRawAssembly, Configuration.place, hr, hpreimage]

/-- Simultaneous rotation transports the finite-inventory condition from a
raw assembly to the corresponding rotated inventory. -/
theorem usesOnly_rotate {PortState : Type*} [DecidableEq PortState]
    (q : QuarterTurn) (inventory : Finset (TileType 3 PortState))
    {assembly : RawAssembly 3 PortState}
    (huses : UsesOnly inventory assembly) :
    UsesOnly (rotateTileSet q inventory) (rotateRawAssembly q assembly) := by
  intro p tile hvalue
  unfold rotateRawAssembly at hvalue
  cases hsource : assembly (q.inverse.rotatePosition p) with
  | none => simp [hsource] at hvalue
  | some source =>
      simp [hsource] at hvalue
      subst tile
      exact Finset.mem_map.mpr
        ⟨source, huses _ source hsource, rfl⟩

/-- Inventory legality is exactly invariant when the inventory and raw
assembly are rotated by the same quarter turn. -/
theorem usesOnly_rotate_iff {PortState : Type*} [DecidableEq PortState]
    (q : QuarterTurn) (inventory : Finset (TileType 3 PortState))
    (assembly : RawAssembly 3 PortState) :
    UsesOnly (rotateTileSet q inventory) (rotateRawAssembly q assembly) ↔
      UsesOnly inventory assembly := by
  constructor
  · intro hrotated p tile hvalue
    have hrotatedValue :
        rotateRawAssembly q assembly (q.rotatePosition p) =
          some (rotateTile q tile) := by
      simpa using congrArg (Option.map (rotateTile q)) hvalue
    exact (rotateTile_mem_rotateTileSet_iff q inventory tile).mp
      (hrotated _ _ hrotatedValue)
  · exact usesOnly_rotate q inventory

variable [DecidableEq Label]

/-- Rotate a complete three-dimensional aTAM system.  Glue identities,
strengths, and temperature stay fixed; only the absolute seed coordinates
and fixed face functions of the finite tile inventory change. -/
def rotateSystem (q : QuarterTurn) (S : System 3 Label) : System 3 Label where
  glue := S.glue
  tileSet := rotateTileSet q S.tileSet
  seed := rotateRawAssembly q S.seed
  temperature := S.temperature
  temperature_pos := S.temperature_pos
  seed_finite := (finite_support_rotate_iff q S.seed).mpr S.seed_finite
  seed_isAssembly := isAssembly_rotate q S.seed_isAssembly
  seed_usesOnly := usesOnly_rotate q S.tileSet S.seed_usesOnly
  seed_stable := stable_rotate q S.glue.interactionLaw S.seed_stable

@[simp]
theorem rotateSystem_glue (q : QuarterTurn) (S : System 3 Label) :
    (rotateSystem q S).glue = S.glue := rfl

@[simp]
theorem rotateSystem_tileSet (q : QuarterTurn) (S : System 3 Label) :
    (rotateSystem q S).tileSet = rotateTileSet q S.tileSet := rfl

@[simp]
theorem rotateSystem_seed (q : QuarterTurn) (S : System 3 Label) :
    (rotateSystem q S).seed = rotateRawAssembly q S.seed := rfl

@[simp]
theorem rotateSystem_temperature (q : QuarterTurn) (S : System 3 Label) :
    (rotateSystem q S).temperature = S.temperature := rfl

/-- Legal assemblyhood in the rotated system is equivalent to legal
assemblyhood of the unrotated raw assembly in the source system. -/
theorem isLegalAssembly_rotate_iff (q : QuarterTurn) (S : System 3 Label)
    (assembly : RawAssembly 3 (GluePort Label)) :
    (rotateSystem q S).IsLegalAssembly (rotateRawAssembly q assembly) ↔
      S.IsLegalAssembly assembly := by
  simp only [System.IsLegalAssembly, rotateSystem_tileSet,
    rotateSystem_temperature, rotateSystem_glue]
  rw [usesOnly_rotate_iff, isAssembly_rotate_iff, stable_rotate_iff]

/-- Map a legal source state into the legal state space of the rotated
system.  The proof component is supplied by predicate covariance and carries
no extra geometric assumption. -/
def rotateState (q : QuarterTurn) (S : System 3 Label) (state : S.State) :
    (rotateSystem q S).State :=
  ⟨rotateRawAssembly q state.1,
    (isLegalAssembly_rotate_iff q S state.1).mpr state.2⟩

/-- Map a rotated legal state back into the source state space.  This is the
inverse coordinate change, with legality reflected through the exact
predicate equivalence. -/
def unrotateState (q : QuarterTurn) (S : System 3 Label)
    (state : (rotateSystem q S).State) : S.State :=
  ⟨rotateRawAssembly q.inverse state.1, by
    apply (isLegalAssembly_rotate_iff q S
      (rotateRawAssembly q.inverse state.1)).mp
    simpa using state.2⟩

@[simp]
theorem unrotateState_rotateState (q : QuarterTurn) (S : System 3 Label)
    (state : S.State) :
    unrotateState q S (rotateState q S state) = state := by
  apply Subtype.ext
  simp [unrotateState, rotateState]

@[simp]
theorem rotateState_unrotateState (q : QuarterTurn) (S : System 3 Label)
    (state : (rotateSystem q S).State) :
    rotateState q S (unrotateState q S state) = state := by
  apply Subtype.ext
  simp [unrotateState, rotateState]

/-- Legal source and rotated states are canonically equivalent. -/
def stateEquiv (q : QuarterTurn) (S : System 3 Label) :
    S.State ≃ (rotateSystem q S).State where
  toFun := rotateState q S
  invFun := unrotateState q S
  left_inv := unrotateState_rotateState q S
  right_inv := rotateState_unrotateState q S

/-- The distinguished source seed maps to the distinguished seed of the
rotated system, including its absolute coordinate placement. -/
@[simp]
theorem rotateState_seedState (q : QuarterTurn) (S : System 3 Label) :
    rotateState q S S.seedState = (rotateSystem q S).seedState := by
  apply Subtype.ext
  rfl

/-! ## One-cell growth and explicit placement histories

The local threshold equation alone does not transport a system transition:
inventory membership and the exact post-placement raw configuration must also
agree.  We first establish those equations, then lift them to `OneStep` and
to list-indexed genuine placement runs.
-/

/-- Local attachability in the rotated system is exactly local attachability
of the corresponding source tile at the source coordinate. -/
theorem canAttach_rotate_iff (q : QuarterTurn) (S : System 3 Label)
    (before : S.State) (p : Position 3)
    (tile : TileType 3 (GluePort Label)) :
    (rotateSystem q S).CanAttach (rotateState q S before)
        (q.rotatePosition p) (rotateTile q tile) ↔
      S.CanAttach before p tile := by
  change
    (rotateTile q tile ∈ rotateTileSet q S.tileSet ∧
      EnabledAt S.temperature S.glue.interactionLaw
        (rotateRawAssembly q before.1) (q.rotatePosition p)
        (rotateTile q tile)) ↔
      tile ∈ S.tileSet ∧
        EnabledAt S.temperature S.glue.interactionLaw before.1 p tile
  rw [rotateTile_mem_rotateTileSet_iff, enabledAt_rotate_iff]

/-- The inverse state and placement maps reflect local attachability from an
arbitrary legal rotated state, not merely one syntactically presented as a
rotation. -/
theorem canAttach_unrotate_iff (q : QuarterTurn) (S : System 3 Label)
    (before : (rotateSystem q S).State) (p : Position 3)
    (tile : TileType 3 (GluePort Label)) :
    S.CanAttach (unrotateState q S before)
        (q.inverse.rotatePosition p) (rotateTile q.inverse tile) ↔
      (rotateSystem q S).CanAttach before p tile := by
  have h := (canAttach_rotate_iff q S (unrotateState q S before)
    (q.inverse.rotatePosition p) (rotateTile q.inverse tile)).symm
  simpa using h

/-- Rotating a locally enabled attachment state yields the attachment state
formed inside the rotated system.  Proof witnesses of enabledness disappear
by subtype extensionality; the mathematical content is the place equation. -/
theorem attachState_rotate (q : QuarterTurn) (S : System 3 Label)
    (before : S.State) (p : Position 3)
    (tile : TileType 3 (GluePort Label))
    (enabled : S.CanAttach before p tile) :
    (rotateSystem q S).attachState (rotateState q S before)
        (q.rotatePosition p) (rotateTile q tile)
        ((canAttach_rotate_iff q S before p tile).mpr enabled) =
      rotateState q S (S.attachState before p tile enabled) := by
  apply Subtype.ext
  simp only [rotateState, System.attachState_val]
  exact (rotateRawAssembly_place q before.1 p tile).symm

/-- Applying the inverse coordinate change to an arbitrary rotated
attachment gives the corresponding source attachment state. -/
theorem attachState_unrotate (q : QuarterTurn) (S : System 3 Label)
    (before : (rotateSystem q S).State) (p : Position 3)
    (tile : TileType 3 (GluePort Label))
    (enabled : (rotateSystem q S).CanAttach before p tile) :
    unrotateState q S
        ((rotateSystem q S).attachState before p tile enabled) =
      S.attachState (unrotateState q S before)
        (q.inverse.rotatePosition p) (rotateTile q.inverse tile)
        ((canAttach_unrotate_iff q S before p tile).mpr enabled) := by
  apply Subtype.ext
  simp only [unrotateState, System.attachState_val]
  exact rotateRawAssembly_place q.inverse before.1 p tile

/-- Adding one tile is invariant under simultaneous inventory, assembly,
coordinate, and payload rotation.  This raw statement avoids any dependence
on proof witnesses stored in legal-state subtypes. -/
theorem addsOne_rotate_iff (q : QuarterTurn) (S : System 3 Label)
    (before after : RawAssembly 3 (GluePort Label)) :
    (rotateSystem q S).AddsOne (rotateRawAssembly q before)
        (rotateRawAssembly q after) ↔
      S.AddsOne before after := by
  constructor
  · rintro ⟨p, tile, htile, hfree, hafter⟩
    let sourceP := q.inverse.rotatePosition p
    let sourceTile := rotateTile q.inverse tile
    have htileSource : sourceTile ∈ S.tileSet := by
      apply (rotateTile_mem_rotateTileSet_iff q S.tileSet sourceTile).mp
      simpa [sourceTile] using htile
    have hfreeSource : Configuration.Vacant before sourceP := by
      apply (vacant_rotate_iff q before sourceP).mp
      simpa [sourceP] using hfree
    refine ⟨sourceP, sourceTile, htileSource, hfreeSource, ?_⟩
    have hinverse := congrArg (rotateRawAssembly q.inverse) hafter
    simpa [sourceP, sourceTile, rotateRawAssembly_place] using hinverse
  · rintro ⟨p, tile, htile, hfree, hafter⟩
    refine ⟨q.rotatePosition p, rotateTile q tile, ?_, ?_, ?_⟩
    · exact (rotateTile_mem_rotateTileSet_iff q S.tileSet tile).mpr htile
    · exact (vacant_rotate_iff q before p).mpr hfree
    · subst after
      exact rotateRawAssembly_place q before p tile

/-- Source-facing one-tile production is exactly covariant under a quarter
turn.  No local/global re-characterization is needed once `AddsOne` is
transported. -/
theorem oneStep_rotate_iff (q : QuarterTurn) (S : System 3 Label)
    (before after : S.State) :
    (rotateSystem q S).OneStep (rotateState q S before)
        (rotateState q S after) ↔
      S.OneStep before after := by
  exact addsOne_rotate_iff q S before.1 after.1

/-- Reflect one rotated one-step transition through the inverse state
equivalence, for arbitrary endpoints in the rotated state space. -/
theorem oneStep_unrotate_iff (q : QuarterTurn) (S : System 3 Label)
    (before after : (rotateSystem q S).State) :
    S.OneStep (unrotateState q S before) (unrotateState q S after) ↔
      (rotateSystem q S).OneStep before after := by
  have h := (oneStep_rotate_iff q S (unrotateState q S before)
    (unrotateState q S after)).symm
  simpa using h

/-- Rotate one chronological placement datum.  This converts the tile to a
new fixed-orientation type before it is used by the rotated run. -/
def rotatePlacement (q : QuarterTurn) (S : System 3 Label)
    (placement : S.Placement) : (rotateSystem q S).Placement :=
  ⟨q.rotatePosition placement.position, rotateTile q placement.tile⟩

/-- Apply the inverse coordinate-and-tile map to a placement datum from the
rotated system. -/
def unrotatePlacement (q : QuarterTurn) (S : System 3 Label)
    (placement : (rotateSystem q S).Placement) : S.Placement :=
  ⟨q.inverse.rotatePosition placement.position,
    rotateTile q.inverse placement.tile⟩

@[simp]
theorem unrotatePlacement_rotatePlacement (q : QuarterTurn)
    (S : System 3 Label) (placement : S.Placement) :
    unrotatePlacement q S (rotatePlacement q S placement) = placement := by
  ext <;> simp [rotatePlacement, unrotatePlacement]

@[simp]
theorem rotatePlacement_unrotatePlacement (q : QuarterTurn)
    (S : System 3 Label) (placement : (rotateSystem q S).Placement) :
    rotatePlacement q S (unrotatePlacement q S placement) = placement := by
  ext <;> simp [rotatePlacement, unrotatePlacement]

/-- Chronological placement data in a source system and its rotated system
are canonically equivalent. -/
def placementEquiv (q : QuarterTurn) (S : System 3 Label) :
    S.Placement ≃ (rotateSystem q S).Placement where
  toFun := rotatePlacement q S
  invFun := unrotatePlacement q S
  left_inv := unrotatePlacement_rotatePlacement q S
  right_inv := rotatePlacement_unrotatePlacement q S

/-- Rotate every event of a genuine finite placement run.  Induction uses
local enabledness covariance at the head and attachment-state covariance to
identify the tail's initial state. -/
theorem rotatePlacementRun (q : QuarterTurn) (S : System 3 Label)
    {start finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements finish) :
    (rotateSystem q S).PlacementRun (rotateState q S start)
      (placements.map (rotatePlacement q S)) (rotateState q S finish) := by
  induction run with
  | nil => exact System.PlacementRun.nil _
  | @cons before finish placement rest enabled tail ih =>
      let rotatedEnabled :=
        (canAttach_rotate_iff q S before placement.position placement.tile).mpr
          enabled
      have rotatedTail :
          (rotateSystem q S).PlacementRun
            ((rotateSystem q S).attachState (rotateState q S before)
              (q.rotatePosition placement.position)
              (rotateTile q placement.tile) rotatedEnabled)
            (rest.map (rotatePlacement q S)) (rotateState q S finish) := by
        rw [attachState_rotate q S before placement.position placement.tile
          enabled]
        exact ih
      simpa [rotatePlacement] using
        (System.PlacementRun.cons rotatedEnabled rotatedTail)

/-- Reflect every event of an arbitrary rotated finite placement run through
the inverse state and placement equivalences. -/
theorem unrotatePlacementRun (q : QuarterTurn) (S : System 3 Label)
    {start finish : (rotateSystem q S).State}
    {placements : List (rotateSystem q S).Placement}
    (run : (rotateSystem q S).PlacementRun start placements finish) :
    S.PlacementRun (unrotateState q S start)
      (placements.map (unrotatePlacement q S))
      (unrotateState q S finish) := by
  induction run with
  | nil => exact System.PlacementRun.nil _
  | @cons before finish placement rest enabled tail ih =>
      let sourceEnabled :=
        (canAttach_unrotate_iff q S before placement.position placement.tile).mpr
          enabled
      have sourceTail :
          S.PlacementRun
            (S.attachState (unrotateState q S before)
              (q.inverse.rotatePosition placement.position)
              (rotateTile q.inverse placement.tile) sourceEnabled)
            (rest.map (unrotatePlacement q S)) (unrotateState q S finish) := by
        rw [← attachState_unrotate q S before placement.position placement.tile
          enabled]
        exact ih
      simpa [unrotatePlacement] using
        (System.PlacementRun.cons sourceEnabled sourceTail)

/-- Exact covariance of explicit finite placement histories, including the
chronological placement list rather than only its endpoints. -/
theorem placementRun_rotate_iff (q : QuarterTurn) (S : System 3 Label)
    {start finish : S.State} (placements : List S.Placement) :
    (rotateSystem q S).PlacementRun (rotateState q S start)
        (placements.map (rotatePlacement q S)) (rotateState q S finish) ↔
      S.PlacementRun start placements finish := by
  constructor
  · intro rotatedRun
    have sourceRun := unrotatePlacementRun q S rotatedRun
    simpa [List.map_map, Function.comp_def] using sourceRun
  · exact rotatePlacementRun q S

/-! ## Finite and omega production

Finite production is transported through the explicit placement-run normal
form, so the result covers every reflexive-transitive history rather than a
chosen schedule.  Omega production requires one additional fact: pointwise
union commutes with the bijection.  We prove it from the repository's finite
birth characterization of limit cells, without assuming finite limit support
or scheduler fairness.
-/

/-- Finite source-facing production is exactly invariant under rotation of
the system and both endpoint states. -/
theorem finiteProduces_rotate_iff (q : QuarterTurn) (S : System 3 Label)
    (before after : S.State) :
    (rotateSystem q S).FiniteProduces (rotateState q S before)
        (rotateState q S after) ↔
      S.FiniteProduces before after := by
  constructor
  · intro hrotated
    rcases System.PlacementRun.exists_of_finiteProduces
      (rotateSystem q S) hrotated with ⟨placements, run⟩
    have sourceRun := unrotatePlacementRun q S run
    simpa using sourceRun.toFiniteProduces S
  · intro hsource
    rcases System.PlacementRun.exists_of_finiteProduces S hsource with
      ⟨placements, run⟩
    exact (rotatePlacementRun q S run).toFiniteProduces (rotateSystem q S)

/-- Rotate every stage of a genuine `Nat`-indexed assembly sequence.  Each
successor transition is transported by exact one-step covariance. -/
def rotateOmegaSequence (q : QuarterTurn) (S : System 3 Label)
    {initial : S.State} (run : S.OmegaSequence initial) :
    (rotateSystem q S).OmegaSequence (rotateState q S initial) where
  state n := rotateState q S (run.state n)
  start := by simpa using congrArg (rotateState q S) run.start
  step n := (oneStep_rotate_iff q S (run.state n) (run.state (n + 1))).mpr
    (run.step n)

/-- Reflect a rotated omega sequence whose initial state is a rotated source
state.  The state equivalence removes the coordinate change at stage zero. -/
def unrotateOmegaSequence (q : QuarterTurn) (S : System 3 Label)
    {initial : S.State}
    (run : (rotateSystem q S).OmegaSequence (rotateState q S initial)) :
    S.OmegaSequence initial where
  state n := unrotateState q S (run.state n)
  start := by simpa using congrArg (unrotateState q S) run.start
  step n := (oneStep_unrotate_iff q S (run.state n)
    (run.state (n + 1))).mpr (run.step n)

@[simp]
theorem rotateOmegaSequence_state (q : QuarterTurn) (S : System 3 Label)
    {initial : S.State} (run : S.OmegaSequence initial) (n : ℕ) :
    (rotateOmegaSequence q S run).state n = rotateState q S (run.state n) :=
  rfl

@[simp]
theorem unrotateOmegaSequence_state (q : QuarterTurn) (S : System 3 Label)
    {initial : S.State}
    (run : (rotateSystem q S).OmegaSequence (rotateState q S initial))
    (n : ℕ) :
    (unrotateOmegaSequence q S run).state n =
      unrotateState q S (run.state n) := rfl

/-- At a rotated lattice cell, the pointwise union of the rotated sequence is
the rotated tile value of the source union.  The absent case uses finite birth
to rule out a tile appearing only after taking the limit. -/
theorem rotateOmegaSequence_limitRaw_apply_rotate (q : QuarterTurn)
    (S : System 3 Label) {initial : S.State}
    (run : S.OmegaSequence initial) (p : Position 3) :
    (rotateOmegaSequence q S run).limitRaw (rotateSystem q S)
        (q.rotatePosition p) =
      (run.limitRaw S p).map (rotateTile q) := by
  cases hsource : run.limitRaw S p with
  | none =>
      cases htarget :
        (rotateOmegaSequence q S run).limitRaw (rotateSystem q S)
          (q.rotatePosition p) with
      | none => rfl
      | some targetTile =>
          exfalso
          rcases ((rotateOmegaSequence q S run).limitRaw_eq_some_iff
            (rotateSystem q S) (q.rotatePosition p) targetTile).mp htarget with
            ⟨n, hstage⟩
          change rotateRawAssembly q (run.state n).1 (q.rotatePosition p) =
            some targetTile at hstage
          rw [rotateRawAssembly_apply_rotate] at hstage
          cases hsourceStage : (run.state n).1 p with
          | none => simp [hsourceStage] at hstage
          | some sourceTile =>
              have hlimit : run.limitRaw S p = some sourceTile :=
                run.stage_le_limitRaw S n p sourceTile hsourceStage
              rw [hsource] at hlimit
              contradiction
  | some sourceTile =>
      have hbirth : ∃ n, (run.state n).1 p = some sourceTile :=
        (run.limitRaw_eq_some_iff S p sourceTile).mp hsource
      rcases hbirth with ⟨n, hn⟩
      apply ((rotateOmegaSequence q S run).limitRaw_eq_some_iff
        (rotateSystem q S) (q.rotatePosition p)
        (rotateTile q sourceTile)).mpr
      refine ⟨n, ?_⟩
      change rotateRawAssembly q (run.state n).1 (q.rotatePosition p) =
        some (rotateTile q sourceTile)
      rw [rotateRawAssembly_apply_rotate, hn]
      rfl

/-- Pointwise union commutes exactly with rotation of an omega sequence. -/
theorem rotateOmegaSequence_limitRaw (q : QuarterTurn) (S : System 3 Label)
    {initial : S.State} (run : S.OmegaSequence initial) :
    (rotateOmegaSequence q S run).limitRaw (rotateSystem q S) =
      rotateRawAssembly q (run.limitRaw S) := by
  funext p
  have h := rotateOmegaSequence_limitRaw_apply_rotate q S run
    (q.inverse.rotatePosition p)
  simpa [rotateRawAssembly] using h

/-- The legal limit state of a rotated omega sequence is the rotation of the
source legal limit state. -/
theorem rotateOmegaSequence_limitState (q : QuarterTurn) (S : System 3 Label)
    {initial : S.State} (run : S.OmegaSequence initial) :
    (rotateOmegaSequence q S run).limitState (rotateSystem q S) =
      rotateState q S (run.limitState S) := by
  apply Subtype.ext
  simp only [System.OmegaSequence.limitState_val, rotateState]
  exact rotateOmegaSequence_limitRaw q S run

/-- At a source coordinate, the union of a reflected rotated sequence equals
the inverse-rotated tile value of the rotated union. -/
theorem unrotateOmegaSequence_limitRaw_apply (q : QuarterTurn)
    (S : System 3 Label) {initial : S.State}
    (run : (rotateSystem q S).OmegaSequence (rotateState q S initial))
    (p : Position 3) :
    (unrotateOmegaSequence q S run).limitRaw S p =
      (run.limitRaw (rotateSystem q S) (q.rotatePosition p)).map
        (rotateTile q.inverse) := by
  cases htarget :
      run.limitRaw (rotateSystem q S) (q.rotatePosition p) with
  | none =>
      cases hsource : (unrotateOmegaSequence q S run).limitRaw S p with
      | none => rfl
      | some sourceTile =>
          exfalso
          rcases ((unrotateOmegaSequence q S run).limitRaw_eq_some_iff
            S p sourceTile).mp hsource with ⟨n, hstage⟩
          change rotateRawAssembly q.inverse (run.state n).1 p =
            some sourceTile at hstage
          have hrotatedStage := congrArg (Option.map (rotateTile q)) hstage
          have hstageAtRotated :
              (run.state n).1 (q.rotatePosition p) =
                some (rotateTile q sourceTile) := by
            simpa [rotateRawAssembly] using hrotatedStage
          have hlimit := run.stage_le_limitRaw (rotateSystem q S) n
            (q.rotatePosition p) (rotateTile q sourceTile) hstageAtRotated
          rw [htarget] at hlimit
          contradiction
  | some targetTile =>
      rcases (run.limitRaw_eq_some_iff (rotateSystem q S)
        (q.rotatePosition p) targetTile).mp htarget with ⟨n, hn⟩
      apply ((unrotateOmegaSequence q S run).limitRaw_eq_some_iff S p
        (rotateTile q.inverse targetTile)).mpr
      refine ⟨n, ?_⟩
      change rotateRawAssembly q.inverse (run.state n).1 p =
        some (rotateTile q.inverse targetTile)
      unfold rotateRawAssembly
      simpa using congrArg (Option.map (rotateTile q.inverse)) hn

/-- The raw pointwise union of a reflected rotated sequence is the inverse
rotation of the rotated union. -/
theorem unrotateOmegaSequence_limitRaw (q : QuarterTurn) (S : System 3 Label)
    {initial : S.State}
    (run : (rotateSystem q S).OmegaSequence (rotateState q S initial)) :
    (unrotateOmegaSequence q S run).limitRaw S =
      rotateRawAssembly q.inverse (run.limitRaw (rotateSystem q S)) := by
  funext p
  simpa [rotateRawAssembly] using
    unrotateOmegaSequence_limitRaw_apply q S run p

/-- Reflecting a rotated omega sequence also reflects its packaged legal
limit state. -/
theorem unrotateOmegaSequence_limitState (q : QuarterTurn)
    (S : System 3 Label) {initial : S.State}
    (run : (rotateSystem q S).OmegaSequence (rotateState q S initial)) :
    (unrotateOmegaSequence q S run).limitState S =
      unrotateState q S (run.limitState (rotateSystem q S)) := by
  apply Subtype.ext
  simp only [System.OmegaSequence.limitState_val, unrotateState]
  exact unrotateOmegaSequence_limitRaw q S run

/-- Genuine omega production, including its pointwise-union result, is
exactly invariant under rotation. -/
theorem omegaProduces_rotate_iff (q : QuarterTurn) (S : System 3 Label)
    (before after : S.State) :
    (rotateSystem q S).OmegaProduces (rotateState q S before)
        (rotateState q S after) ↔
      S.OmegaProduces before after := by
  constructor
  · rintro ⟨run, hresult⟩
    refine ⟨unrotateOmegaSequence q S run, ?_⟩
    rw [unrotateOmegaSequence_limitState]
    simpa using congrArg (unrotateState q S) hresult
  · rintro ⟨run, hresult⟩
    refine ⟨rotateOmegaSequence q S run, ?_⟩
    rw [rotateOmegaSequence_limitState]
    exact congrArg (rotateState q S) hresult

/-- The paper-facing broad production relation—finite history or strict
`Nat`-indexed omega history—is exactly quarter-turn invariant. -/
theorem produces_rotate_iff (q : QuarterTurn) (S : System 3 Label)
    (before after : S.State) :
    (rotateSystem q S).Produces (rotateState q S before)
        (rotateState q S after) ↔
      S.Produces before after := by
  unfold System.Produces
  rw [finiteProduces_rotate_iff, omegaProduces_rotate_iff]

end QuarterTurnDynamics
end ATAM
end Tile
