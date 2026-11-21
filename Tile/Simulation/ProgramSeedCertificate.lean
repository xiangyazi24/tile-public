/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Checker.FiniteSeedCertificate
import Tile.Simulation.ProgramData

/-!
# Reflected certificates for `ProgramData` seeds

A program seed is projected into the checker’s finite physical manifest through
one fixed platform numbering.  The spanning-tree certificate stores only parent
steps: its discovery order is definitionally the program’s emitted position
list, so a compiler cannot submit a second, unrelated order.

Three first-order syntax checks reflect exactly the syntactic fields of
`ProgramData.SeedValid`: coordinate arity, tile-id range, and distinct decoded
positions.  The finite-seed graph checker supplies physical assemblyhood and
temperature-one stability.  The manifest materialization agrees exactly with
`ProgramData.decodeSeed` without any well-formedness hypothesis because both
implement first matching entry wins.
-/

namespace Tile
namespace Simulation

open ATAM

universe v

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-! ## 1. Projection of program entries to physical checker cells -/

namespace SeedPlacementCode

/-- Decode one first-order program seed entry as one physical checker cell. -/
def toFiniteSeedCell (entry : SeedPlacementCode)
    (index : PlatformTileIndex platform) :
    Checker.FiniteSeed.SeedCell d Label where
  position := entry.position d
  tile := index.decodeTileId entry.tileId

@[simp]
theorem toFiniteSeedCell_position (entry : SeedPlacementCode)
    (index : PlatformTileIndex platform) :
    (entry.toFiniteSeedCell index).position = entry.position d := rfl

@[simp]
theorem toFiniteSeedCell_tile (entry : SeedPlacementCode)
    (index : PlatformTileIndex platform) :
    (entry.toFiniteSeedCell index).tile =
      index.decodeTileId entry.tileId := rfl

end SeedPlacementCode

namespace ProgramData

/-- The physical manifest obtained by decoding every emitted seed entry through
one fixed platform numbering.  List order is preserved literally. -/
def seedManifest (program : ProgramData)
    (index : PlatformTileIndex platform) :
    Checker.FiniteSeed.Manifest d Label :=
  program.seed.map fun entry => entry.toFiniteSeedCell index

@[simp]
theorem seedManifest_length (program : ProgramData)
    (index : PlatformTileIndex platform) :
    (program.seedManifest index).length = program.seed.length := by
  simp [seedManifest]

/-- Reading positions from the physical manifest recovers the emitted position
list exactly. -/
@[simp]
theorem seedManifest_positions (program : ProgramData)
    (index : PlatformTileIndex platform) :
    (program.seedManifest index).map
        Checker.FiniteSeed.SeedCell.position =
      program.seed.map (fun entry => entry.position d) := by
  simp [seedManifest]

@[simp]
theorem seedManifest_supportFinset (program : ProgramData)
    (index : PlatformTileIndex platform) :
    (program.seedManifest index).supportFinset =
      (program.seed.map (fun entry => entry.position d)).toFinset := by
  change ((program.seedManifest index).map
      Checker.FiniteSeed.SeedCell.position).toFinset = _
  exact congrArg List.toFinset (seedManifest_positions program index)

/-! ## 2. Exact first-match materialization bridge -/

/-- Pointwise first-match equation for the specialized program-to-manifest
projection.  This is private because no generic checker API extension is
needed. -/
private theorem seedManifestRaw_apply
    (entries : List SeedPlacementCode)
    (index : PlatformTileIndex platform)
    (position : Geometry.Position d) :
    Checker.FiniteSeed.Manifest.raw
        (entries.map (fun entry => entry.toFiniteSeedCell index)) position =
      match entries.find? (fun entry =>
          decide (entry.position d = position)) with
      | none => none
      | some entry => some (index.decodeTileId entry.tileId) := by
  induction entries with
  | nil =>
      simp [Checker.FiniteSeed.Manifest.raw, Configuration.empty, List.find?]
  | cons entry entries ih =>
      by_cases hposition : entry.position d = position
      · subst position
        simp [Checker.FiniteSeed.Manifest.raw,
          SeedPlacementCode.toFiniteSeedCell, Configuration.place, List.find?]
      · have hreverse : position ≠ entry.position d := Ne.symm hposition
        simp only [List.map_cons, Checker.FiniteSeed.Manifest.raw]
        change (Checker.FiniteSeed.Manifest.raw
            (entries.map (fun entry => entry.toFiniteSeedCell index))).place
              (entry.position d) (index.decodeTileId entry.tileId) position = _
        rw [Configuration.place_of_ne _ _ hreverse, ih]
        simp [List.find?, hposition]

/-- The checker manifest and the runtime program semantics materialize exactly
the same raw seed.  No arity, range, consistency, or `Nodup` premise is needed:
both sides choose the first emitted entry at the queried coordinate. -/
@[simp]
theorem seedManifest_raw_eq_decodeSeed
    (program : ProgramData) (index : PlatformTileIndex platform) :
    (program.seedManifest index).raw = program.decodeSeed index := by
  funext position
  change Checker.FiniteSeed.Manifest.raw
      (program.seed.map (fun entry => entry.toFiniteSeedCell index)) position =
    match program.seed.find? (fun entry =>
        decide (entry.position d = position)) with
    | none => none
    | some entry => some (index.decodeTileId entry.tileId)
  exact seedManifestRaw_apply (d := d) program.seed index position

/-! ## 3. Reflected first-order seed syntax -/

/-- Check that every coordinate vector has exactly the simulator dimension. -/
def seedCoordsLengthB (program : ProgramData) (d : ℕ) : Bool :=
  program.seed.all fun entry => decide (entry.coords.length = d)

theorem seedCoordsLengthB_eq_true_iff
    (program : ProgramData) (d : ℕ) :
    program.seedCoordsLengthB d = true ↔
      ∀ entry ∈ program.seed, entry.coords.length = d := by
  simp only [seedCoordsLengthB, List.all_eq_true, decide_eq_true_eq]

/-- Check that every runtime tile id is inside the fixed platform numbering. -/
def seedTileIdBoundB (program : ProgramData)
    (index : PlatformTileIndex platform) : Bool :=
  program.seed.all fun entry => decide (entry.tileId < index.tileCount)

theorem seedTileIdBoundB_eq_true_iff
    (program : ProgramData) (index : PlatformTileIndex platform) :
    program.seedTileIdBoundB index = true ↔
      ∀ entry ∈ program.seed, entry.tileId < index.tileCount := by
  simp only [seedTileIdBoundB, List.all_eq_true, decide_eq_true_eq]

/-- Check that the total decoded positions of the emitted entries are distinct. -/
def seedPositionsNodupB (program : ProgramData) (d : ℕ) : Bool :=
  decide (program.seed.map (fun entry => entry.position d)).Nodup

theorem seedPositionsNodupB_eq_true_iff
    (program : ProgramData) (d : ℕ) :
    program.seedPositionsNodupB d = true ↔
      (program.seed.map (fun entry => entry.position d)).Nodup := by
  simp only [seedPositionsNodupB, decide_eq_true_eq]

/-- The three syntactic fields later copied into `ProgramData.SeedValid`. -/
structure SeedSyntaxFacts (program : ProgramData)
    (index : PlatformTileIndex platform) : Prop where
  coords_length : ∀ entry ∈ program.seed, entry.coords.length = d
  tileId_lt : ∀ entry ∈ program.seed, entry.tileId < index.tileCount
  positions_nodup :
    (program.seed.map (fun entry => entry.position d)).Nodup

/-- Combined reflected syntax check.  The grouping is explicit so proofs use
the current `Bool.and_eq_true_iff` API without associativity guesses. -/
def seedSyntaxCheckB (program : ProgramData)
    (index : PlatformTileIndex platform) : Bool :=
  (program.seedCoordsLengthB d && program.seedTileIdBoundB index) &&
    program.seedPositionsNodupB d

theorem seedSyntaxCheckB_eq_true_iff
    (program : ProgramData) (index : PlatformTileIndex platform) :
    program.seedSyntaxCheckB index = true ↔
      SeedSyntaxFacts program index := by
  constructor
  · intro hcheck
    have hparts := Bool.and_eq_true_iff.mp hcheck
    have hprefix := Bool.and_eq_true_iff.mp hparts.1
    exact
      { coords_length :=
          (seedCoordsLengthB_eq_true_iff program d).mp hprefix.1
        tileId_lt :=
          (seedTileIdBoundB_eq_true_iff program index).mp hprefix.2
        positions_nodup :=
          (seedPositionsNodupB_eq_true_iff program d).mp hparts.2 }
  · intro facts
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,
      (seedPositionsNodupB_eq_true_iff program d).mpr
        facts.positions_nodup⟩
    apply Bool.and_eq_true_iff.mpr
    exact
      ⟨(seedCoordsLengthB_eq_true_iff program d).mpr
          facts.coords_length,
        (seedTileIdBoundB_eq_true_iff program index).mpr
          facts.tileId_lt⟩

end ProgramData

/-! ## 4. Program-indexed spanning-tree certificate -/

/-- The compiler supplies only one parent step for every non-root discovery
position.  The discovery order itself is not duplicated in the certificate. -/
structure ProgramSeedCertificate (d : ℕ) where
  parents : List (Checker.FiniteSeed.ParentStep d)
  deriving DecidableEq

namespace ProgramSeedCertificate

/-- Synthesize the checker tree with discovery order definitionally equal to
the program’s emitted position list. -/
def tree (certificate : ProgramSeedCertificate d)
    (program : ProgramData) : Checker.FiniteSeed.SpanningTreeCert d where
  order := program.seed.map fun entry => entry.position d
  parents := certificate.parents

@[simp]
theorem tree_order (certificate : ProgramSeedCertificate d)
    (program : ProgramData) :
    (certificate.tree program).order =
      program.seed.map (fun entry => entry.position d) := rfl

@[simp]
theorem tree_parents (certificate : ProgramSeedCertificate d)
    (program : ProgramData) :
    (certificate.tree program).parents = certificate.parents := rfl

/-- The synthesized tree order covers exactly the projected manifest support.
This equality is computationally forced by the two projections, not supplied by
the compiler. -/
@[simp]
theorem tree_order_toFinset_eq_supportFinset
    (certificate : ProgramSeedCertificate d)
    (program : ProgramData) (index : PlatformTileIndex platform) :
    (certificate.tree program).order.toFinset =
      (program.seedManifest index).supportFinset := by
  simp

/-! ## 5. Combined reflected certificate -/

/-- Check first-order seed syntax and then the complete finite physical graph
certificate.  Malformed syntax short-circuits before the graph walk. -/
def checkB (certificate : ProgramSeedCertificate d)
    (program : ProgramData) (index : PlatformTileIndex platform) : Bool :=
  program.seedSyntaxCheckB index &&
    Checker.FiniteSeed.seedGraphCheckB
      platform.glue platform.tileSet
      (program.seedManifest index) (certificate.tree program)

/-- A successful reflected program-seed certificate supplies exactly
`ProgramData.SeedValid index 1` for the emitted program.  Syntax fields come
from the first Boolean; physical assemblyhood and temperature-one stability
come from the finite-seed checker and are transported through the unconditional
raw-seed bridge. -/
theorem checkB_sound
    (certificate : ProgramSeedCertificate d)
    (program : ProgramData) (index : PlatformTileIndex platform)
    (hcheck : certificate.checkB program index = true) :
    program.SeedValid index 1 := by
  unfold checkB at hcheck
  have hparts := Bool.and_eq_true_iff.mp hcheck
  have hsyntax :=
    (ProgramData.seedSyntaxCheckB_eq_true_iff program index).mp hparts.1
  have hgraph :=
    Checker.FiniteSeed.seedGraphCheckB_sound hparts.2
  refine
    { coords_length := hsyntax.coords_length
      tileId_lt := hsyntax.tileId_lt
      positions_nodup := hsyntax.positions_nodup
      isAssembly := ?_
      stable := ?_ }
  · rw [← ProgramData.seedManifest_raw_eq_decodeSeed program index]
    exact hgraph.isAssembly
  · rw [← ProgramData.seedManifest_raw_eq_decodeSeed program index]
    exact hgraph.stable

end ProgramSeedCertificate

/-! ## 6. Small reflected regressions -/

namespace ProgramSeedCertificateRegression

private def duplicateEntry : SeedPlacementCode :=
  { coords := [0]
    tileId := 0 }

private def duplicatePositionProgram : ProgramData :=
  { scalePred := 0
    seed := [duplicateEntry, duplicateEntry]
    decoder := [] }

/-- Two emitted entries with the same total position are rejected. -/
example :
    duplicatePositionProgram.seedPositionsNodupB 1 = false := by
  simp [ProgramData.seedPositionsNodupB, duplicatePositionProgram,
    duplicateEntry]

/-- The duplicate-position failure short-circuits the complete certificate,
independently of the platform and parent list. -/
example {Label : Type*} [DecidableEq Label]
    {platform : TilePlatform 1 Label}
    (index : PlatformTileIndex platform)
    (certificate : ProgramSeedCertificate 1) :
    certificate.checkB duplicatePositionProgram index = false := by
  simp [ProgramSeedCertificate.checkB, ProgramData.seedSyntaxCheckB,
    ProgramData.seedPositionsNodupB, duplicatePositionProgram,
    duplicateEntry]

private def malformedCoordinateEntry : SeedPlacementCode :=
  { coords := [0]
    tileId := 0 }

private def malformedCoordinateProgram : ProgramData :=
  { scalePred := 0
    seed := [malformedCoordinateEntry]
    decoder := [] }

/-- A one-coordinate entry is rejected when interpreted in dimension two. -/
example :
    malformedCoordinateProgram.seedCoordsLengthB 2 = false := by
  simp [ProgramData.seedCoordsLengthB, malformedCoordinateProgram,
    malformedCoordinateEntry]

/-- The malformed-coordinate failure also short-circuits the complete
certificate before any physical graph proof is inspected. -/
example {Label : Type*} [DecidableEq Label]
    {platform : TilePlatform 2 Label}
    (index : PlatformTileIndex platform)
    (certificate : ProgramSeedCertificate 2) :
    certificate.checkB malformedCoordinateProgram index = false := by
  simp [ProgramSeedCertificate.checkB, ProgramData.seedSyntaxCheckB,
    ProgramData.seedCoordsLengthB, malformedCoordinateProgram,
    malformedCoordinateEntry]

end ProgramSeedCertificateRegression

/-! ## 7. Focused signature and axiom audits -/

#check ProgramData.seedManifest
#check ProgramSeedCertificate.tree
#check ProgramData.seedManifest_raw_eq_decodeSeed
#check ProgramData.seedCoordsLengthB_eq_true_iff
#check ProgramData.seedTileIdBoundB_eq_true_iff
#check ProgramData.seedPositionsNodupB_eq_true_iff
#check ProgramData.seedSyntaxCheckB_eq_true_iff
#check ProgramSeedCertificate.checkB_sound

#print axioms ProgramData.seedManifest_raw_eq_decodeSeed
#print axioms ProgramData.seedCoordsLengthB_eq_true_iff
#print axioms ProgramData.seedTileIdBoundB_eq_true_iff
#print axioms ProgramData.seedPositionsNodupB_eq_true_iff
#print axioms ProgramData.seedSyntaxCheckB_eq_true_iff
#print axioms ProgramSeedCertificate.checkB_sound

end Simulation
end Tile
