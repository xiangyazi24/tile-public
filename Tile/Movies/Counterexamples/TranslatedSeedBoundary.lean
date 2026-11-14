/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Data.Fin.VecNotation
public import Tile.Movies.SeededSplice

@[expose] public section


/-!
# A nonzero-translation multi-tile-seed window bond regression

`SeedBoundary.lean` shows one seed-owned window bond with zero translation.
This module is the genuinely translated regression for the accepted
time-zero-inclusive finite Window Movie Lemma: a connected two-tile seed owns
a positive boundary bond in *both* congruent windows, the two windows are
separated by the nonzero shift `![0, 1]`, and the two source histories place
different numbers of tiles.

Concretely, seed tiles `A` at `(0,0)` and `B` at `(0,1)` are joined by a
vertical glue and both expose the boundary glue eastward.  The base window is
true exactly on row `y = 0` at `x = 1, 2`; its shifted copy is true exactly on
row `y = 1` there.  The left history attaches one tile `C` east of `A`; the
right history attaches `C` east of `B` and then `Y` east of that `C`.  The
`Y` placement is invisible to the shifted window, so the two placement movies
agree under the inverse shift, and the unordered time-zero seed interfaces
are exact translates: `A`'s east event in the base window corresponds to
`B`'s east event in the shifted window.  Every one of these facts is proved
by named coordinate computations; reversing the sign of the shift falsifies
the seed-event agreement, the movie agreement, and the endpoint match below.

The old `SeedBondClear` premise fails in both frames, the placement-only mate
test fails on the very first placement event, and yet the complete seeded
Window Movie Lemma applies and produces both natural-frame hybrids.  The
first hybrid holds `Y` at `(2,0)`, a cell empty in both source finals, so the
spliced assembly is a genuinely new production, not a renaming of a source.
-/

namespace Tile
namespace Movies
namespace Counterexamples
namespace TranslatedSeedBoundary

open ATAM

/-! ## Glue physics, directions, and tiles -/

/-- Two glue identities suffice: the window-crossing glue and the chain glue. -/
abbrev Label := Bool

/-- Both glues have strength one; the system temperature is also one. -/
def gluePhysics : GluePhysics Label where
  strength := fun _ => 1

/-- The eastward direction, along the positive first axis. -/
def east : Geometry.Direction 2 := ⟨0, Geometry.AxisSign.positive⟩

/-- The westward direction, opposite to `east`. -/
def west : Geometry.Direction 2 := east.opposite

/-- The northward direction, along the positive second axis. -/
def north : Geometry.Direction 2 := ⟨1, Geometry.AxisSign.positive⟩

/-- The southward direction, opposite to `north`. -/
def south : Geometry.Direction 2 := north.opposite

/-- The glue exposed eastward by both seed tiles across the two windows. -/
def boundaryGlue : Label := false

/-- The glue joining `A` to `B` vertically and `C` to `Y` horizontally. -/
def chainGlue : Label := true

/-- Seed tile `A`: boundary glue east, chain glue north toward `B`. -/
def tileA : TileType 2 (GluePort Label) := fun direction =>
  if direction = east then some boundaryGlue
  else if direction = north then some chainGlue
  else none

/-- Seed tile `B`: boundary glue east, chain glue south toward `A`. -/
def tileB : TileType 2 (GluePort Label) := fun direction =>
  if direction = east then some boundaryGlue
  else if direction = south then some chainGlue
  else none

/-- Growth tile `C`: binds westward to the boundary glue and exposes the
chain glue eastward. -/
def tileC : TileType 2 (GluePort Label) := fun direction =>
  if direction = west then some boundaryGlue
  else if direction = east then some chainGlue
  else none

/-- Growth tile `Y`: binds westward to the chain glue and exposes nothing. -/
def tileY : TileType 2 (GluePort Label) := fun direction =>
  if direction = west then some chainGlue else none

/-- `A`'s east port carries the boundary glue. -/
theorem tileA_east_port : tileA east = some boundaryGlue := by decide

/-- `A`'s north port carries the chain glue toward `B`. -/
theorem tileA_north_port : tileA north = some chainGlue := by decide

/-- `B`'s east port carries the boundary glue. -/
theorem tileB_east_port : tileB east = some boundaryGlue := by decide

/-- `B`'s south port carries the chain glue toward `A`. -/
theorem tileB_south_port : tileB south = some chainGlue := by decide

/-- `C`'s west port carries the boundary glue. -/
theorem tileC_west_port : tileC west = some boundaryGlue := by decide

/-! ## Coordinates and named coordinate lemmas

The shift is the nonzero vertical vector `![0, 1]`.  Every geometric
identity used later is stated here once, with its orientation fixed; each
would be false with the opposite sign. -/

/-- Anchor coordinate of seed tile `A`. -/
def aPos : Geometry.Position 2 := ![0, 0]

/-- Coordinate of seed tile `B`, one step north of `A`. -/
def bPos : Geometry.Position 2 := ![0, 1]

/-- The left history's growth cell, east of `A` on row zero. -/
def cLeftPos : Geometry.Position 2 := ![1, 0]

/-- The right history's first growth cell, east of `B` on row one. -/
def cRightPos : Geometry.Position 2 := ![1, 1]

/-- The right history's second growth cell, east of its `C`. -/
def yPos : Geometry.Position 2 := ![2, 1]

/-- The nonzero translation carrying the base window onto its shifted copy. -/
def shift : Geometry.Position 2 := ![0, 1]

/-- The hybrid witness cell: row zero, column two. -/
def witnessPos : Geometry.Position 2 := ![2, 0]

/-- Stepping east from `A` reaches the left growth cell. -/
theorem east_neighbor_aPos :
    Geometry.Position.translate east.step aPos = cLeftPos := by decide

/-- Stepping east from `B` reaches the right growth cell. -/
theorem east_neighbor_bPos :
    Geometry.Position.translate east.step bPos = cRightPos := by decide

/-- Stepping west from the left growth cell reaches `A`. -/
theorem west_neighbor_cLeft :
    Geometry.Position.translate west.step cLeftPos = aPos := by decide

/-- Stepping west from the right growth cell reaches `B`. -/
theorem west_neighbor_cRight :
    Geometry.Position.translate west.step cRightPos = bPos := by decide

/-- Stepping west from the `Y` cell reaches the right growth cell. -/
theorem west_neighbor_yPos :
    Geometry.Position.translate west.step yPos = cRightPos := by decide

/-- Stepping north from `A` reaches `B`. -/
theorem north_neighbor_aPos :
    Geometry.Position.translate north.step aPos = bPos := by decide

/-- Stepping south from `B` reaches `A`. -/
theorem south_neighbor_bPos :
    Geometry.Position.translate south.step bPos = aPos := by decide

/-- The shift carries the left growth cell onto the right growth cell. -/
theorem shift_translate_cLeft :
    Geometry.Position.translate shift cLeftPos = cRightPos := by decide

/-- The inverse shift carries `B` onto `A`.  This fixes the sign of the
reverse-frame endpoint match: with `+shift` the image `![0, 2]` is not a seed
cell. -/
theorem neg_shift_translate_bPos :
    Geometry.Position.translate (-shift) bPos = aPos := by decide

/-! ## The connected two-tile seed and its system (required fact 1a) -/

/-- The two-tile seed: `A` anchored at the origin, `B` directly above. -/
def rawSeed : RawAssembly 2 (GluePort Label) := fun p =>
  if p = aPos then some tileA else if p = bPos then some tileB else none

/-- The seed holds `A` at its anchor. -/
@[simp]
theorem rawSeed_aPos : rawSeed aPos = some tileA := by
  simp [rawSeed]

/-- The seed holds `B` one step north of the anchor. -/
@[simp]
theorem rawSeed_bPos : rawSeed bPos = some tileB := by
  have h : bPos ≠ aPos := by decide
  simp [rawSeed, h]

/-- Every other coordinate is empty in the seed. -/
theorem rawSeed_of_ne {p : Geometry.Position 2}
    (ha : p ≠ aPos) (hb : p ≠ bPos) : rawSeed p = none := by
  simp [rawSeed, ha, hb]

/-- The seed support is exactly the two-cell column. -/
theorem rawSeed_support : rawSeed.support = {aPos, bPos} := by
  ext p
  by_cases ha : p = aPos
  · simp [Configuration.support, rawSeed, ha]
  · by_cases hb : p = bPos
    · simp [Configuration.support, rawSeed, hb,
        show bPos ≠ aPos by decide]
    · simp [Configuration.support, rawSeed, ha, hb]

/-- The two seed cells form a nonempty grid-connected assembly, joined by
the vertical unit step. -/
theorem rawSeed_isAssembly : IsAssembly rawSeed := by
  rw [IsAssembly, rawSeed_support]
  refine ⟨⟨aPos, Set.mem_insert _ _⟩, ?_⟩
  have hmemA : aPos ∈ ({aPos, bPos} : Set (Geometry.Position 2)) :=
    Set.mem_insert _ _
  have hmemB : bPos ∈ ({aPos, bPos} : Set (Geometry.Position 2)) :=
    Set.mem_insert_of_mem _ rfl
  have hup : Geometry.RestrictedEdge Geometry.Adjacent
      ({aPos, bPos} : Set (Geometry.Position 2)) aPos bPos :=
    ⟨hmemA, hmemB, north, north_neighbor_aPos.symm⟩
  have hdown : Geometry.RestrictedEdge Geometry.Adjacent
      ({aPos, bPos} : Set (Geometry.Position 2)) bPos aPos :=
    ⟨hmemB, hmemA, south, south_neighbor_bPos.symm⟩
  intro p hp q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single hup
  · exact Relation.ReflTransGen.single hdown
  · exact Relation.ReflTransGen.refl

/-- The internal vertical seed bond, read from `A`'s north face, is a genuine
positive bond of the seed assembly. -/
theorem seed_vertical_positive_up :
    PositiveBond gluePhysics.interactionLaw rawSeed
      (Geometry.Face.based aPos north) := by
  change 0 < faceStrength gluePhysics.interactionLaw rawSeed
    (Geometry.Face.based aPos north)
  simp only [faceStrength, Geometry.Face.based_cell,
    Geometry.Face.based_neighbor, north_neighbor_aPos, rawSeed_aPos,
    rawSeed_bPos]
  simp [bondStrength, tileA, tileB, east, north, south, chainGlue,
    gluePhysics, GluePhysics.interactionLaw, Geometry.Direction.opposite,
    Geometry.AxisSign.opposite]

/-- The same physical seed bond read from `B`'s south face. -/
theorem seed_vertical_positive_down :
    PositiveBond gluePhysics.interactionLaw rawSeed
      (Geometry.Face.based bPos south) := by
  change 0 < faceStrength gluePhysics.interactionLaw rawSeed
    (Geometry.Face.based bPos south)
  simp only [faceStrength, Geometry.Face.based_cell,
    Geometry.Face.based_neighbor, south_neighbor_bPos, rawSeed_aPos,
    rawSeed_bPos]
  simp [bondStrength, tileA, tileB, east, north, south, chainGlue,
    gluePhysics, GluePhysics.interactionLaw, Geometry.Direction.opposite,
    Geometry.AxisSign.opposite]

/-- The seed support is connected through positive bonds: the one vertical
chain-glue bond joins its two cells. -/
theorem rawSeed_bindingConnected :
    BindingConnected gluePhysics.interactionLaw rawSeed := by
  rw [BindingConnected, rawSeed_support]
  have hmemA : aPos ∈ ({aPos, bPos} : Set (Geometry.Position 2)) :=
    Set.mem_insert _ _
  have hmemB : bPos ∈ ({aPos, bPos} : Set (Geometry.Position 2)) :=
    Set.mem_insert_of_mem _ rfl
  have hup : Geometry.RestrictedEdge
      (Bonded gluePhysics.interactionLaw rawSeed)
      ({aPos, bPos} : Set (Geometry.Position 2)) aPos bPos := by
    refine ⟨hmemA, hmemB, Geometry.Face.based aPos north, rfl, ?_, ?_⟩
    · rw [Geometry.Face.based_neighbor]
      exact north_neighbor_aPos
    · exact seed_vertical_positive_up
  have hdown : Geometry.RestrictedEdge
      (Bonded gluePhysics.interactionLaw rawSeed)
      ({aPos, bPos} : Set (Geometry.Position 2)) bPos aPos := by
    refine ⟨hmemB, hmemA, Geometry.Face.based bPos south, rfl, ?_, ?_⟩
    · rw [Geometry.Face.based_neighbor]
      exact south_neighbor_bPos
    · exact seed_vertical_positive_down
  intro p hp q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single hup
  · exact Relation.ReflTransGen.single hdown
  · exact Relation.ReflTransGen.refl

/-- Required fact 1a: the two-tile seed is stable at temperature one. -/
theorem rawSeed_stable : Stable 1 gluePhysics.interactionLaw rawSeed :=
  stable_one_of_bindingConnected rawSeed_bindingConnected

/-- The four-tile inventory. -/
def tileSet : Finset (TileType 2 (GluePort Label)) :=
  {tileA, tileB, tileC, tileY}

/-- Every occupied seed cell uses an inventory tile. -/
theorem rawSeed_usesOnly : UsesOnly tileSet rawSeed := by
  intro p tile hp
  by_cases ha : p = aPos
  · subst p
    rw [rawSeed_aPos] at hp
    have htile : tile = tileA := Option.some.inj hp.symm
    simp [tileSet, htile]
  · by_cases hb : p = bPos
    · subst p
      rw [rawSeed_bPos] at hp
      have htile : tile = tileB := Option.some.inj hp.symm
      simp [tileSet, htile]
    · rw [rawSeed_of_ne ha hb] at hp
      contradiction

/-- The temperature-one system anchored at the connected two-tile seed. -/
def system : System 2 Label where
  glue := gluePhysics
  tileSet := tileSet
  seed := rawSeed
  temperature := 1
  temperature_pos := by decide
  seed_finite := by
    rw [rawSeed_support]
    exact (Set.finite_singleton bPos).insert aPos
  seed_isAssembly := rawSeed_isAssembly
  seed_usesOnly := rawSeed_usesOnly
  seed_stable := rawSeed_stable

/-- The system seed is the two-tile raw seed. -/
theorem system_seed_eq : system.seed = rawSeed := rfl

/-- The system seed holds `A` at the anchor. -/
theorem system_seed_aPos : system.seed aPos = some tileA := rawSeed_aPos

/-- The system seed holds `B` above the anchor. -/
theorem system_seed_bPos : system.seed bPos = some tileB := rawSeed_bPos

/-! ## The two windows and whole-seed shore containment (required fact 2) -/

/-- The base window: true exactly on row `y = 0` at `x = 1` and `x = 2`,
expressed as a total side predicate. -/
def window : Geometry.Window 2 := fun p =>
  decide (p 1 = 0 ∧ (p 0 = 1 ∨ p 0 = 2))

/-- Definitional restatement of based-face boundary membership as a Boolean
side disagreement; this is what the finite window computations decide. -/
theorem based_mem_boundary_iff (w : Geometry.Window 2)
    (p : Geometry.Position 2) (e : Geometry.Direction 2) :
    Geometry.Face.based p e ∈ w.boundary ↔
      w p ≠ w (Geometry.Position.translate e.step p) := Iff.rfl

/-- `A`'s east face crosses the base window into its true pocket. -/
theorem aEast_mem_boundary :
    Geometry.Face.based aPos east ∈ window.boundary :=
  (based_mem_boundary_iff window aPos east).mpr (by decide)

/-- The left growth cell's west face is the same crossing read from the true
side. -/
theorem cLeftWest_mem_boundary :
    Geometry.Face.based cLeftPos west ∈ window.boundary :=
  (based_mem_boundary_iff window cLeftPos west).mpr (by decide)

/-- `B`'s east face crosses the shifted window into its true pocket. -/
theorem bEast_mem_translated_boundary :
    Geometry.Face.based bPos east ∈ (window.translate shift).boundary :=
  (based_mem_boundary_iff (window.translate shift) bPos east).mpr (by decide)

/-- The right growth cell's west face is the same shifted crossing read from
the true side. -/
theorem cRightWest_mem_translated_boundary :
    Geometry.Face.based cRightPos west ∈
      (window.translate shift).boundary :=
  (based_mem_boundary_iff (window.translate shift) cRightPos west).mpr
    (by decide)

/-- Required fact 2, base frame: the whole two-tile seed lies on the retained
false shore of the base window. -/
theorem seed_on_left_shore : system.seed.support ⊆ window.shore false := by
  rw [system_seed_eq, rawSeed_support]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · show window aPos = false
    decide
  · show window bPos = false
    decide

/-- Required fact 2, shifted frame: the same whole seed also lies on the
retained false shore of the shifted window. -/
theorem seed_on_translated_shore :
    system.seed.support ⊆ (window.translate shift).shore false := by
  rw [system_seed_eq, rawSeed_support]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · show window.translate shift aPos = false
    decide
  · show window.translate shift bPos = false
    decide

/-! ## The two genuine placement runs (required fact 1b) -/

/-- `C` may attach east of `A`: the single matching west boundary glue meets
the temperature-one threshold. -/
theorem cLeft_canAttach :
    system.CanAttach system.seedState cLeftPos tileC := by
  refine ⟨by simp [system, tileSet], ?_⟩
  apply enabledAt_of_singleSideSufficient
  · change rawSeed cLeftPos = none
    exact rawSeed_of_ne (by decide) (by decide)
  · refine ⟨west, ?_⟩
    change 1 ≤ contribution gluePhysics.interactionLaw rawSeed cLeftPos
      tileC west
    simp only [contribution, west_neighbor_cLeft, rawSeed_aPos]
    simp [bondStrength, tileA, tileC, east, west, boundaryGlue,
      gluePhysics, GluePhysics.interactionLaw]

/-- Final state of the left history: seed plus `C` at `(1,0)`. -/
def leftFinal : system.State :=
  system.attachState system.seedState cLeftPos tileC cLeft_canAttach

/-- The left history's single chronological placement. -/
def leftPlacement : system.Placement := ⟨cLeftPos, tileC⟩

/-- The left placement history. -/
def leftPlacements : List system.Placement := [leftPlacement]

/-- Required fact 1b, left: the one-placement history is a genuine run. -/
theorem leftRun :
    system.PlacementRun system.seedState leftPlacements leftFinal :=
  System.PlacementRun.cons cLeft_canAttach
    (System.PlacementRun.nil leftFinal)

/-- `C` may attach east of `B` in the shifted pocket. -/
theorem cRight_canAttach :
    system.CanAttach system.seedState cRightPos tileC := by
  refine ⟨by simp [system, tileSet], ?_⟩
  apply enabledAt_of_singleSideSufficient
  · change rawSeed cRightPos = none
    exact rawSeed_of_ne (by decide) (by decide)
  · refine ⟨west, ?_⟩
    change 1 ≤ contribution gluePhysics.interactionLaw rawSeed cRightPos
      tileC west
    simp only [contribution, west_neighbor_cRight, rawSeed_bPos]
    simp [bondStrength, tileB, tileC, east, west, boundaryGlue,
      gluePhysics, GluePhysics.interactionLaw]

/-- Intermediate right state: seed plus `C` at `(1,1)`. -/
def rightMid : system.State :=
  system.attachState system.seedState cRightPos tileC cRight_canAttach

/-- The intermediate right assembly is the seed with `C` placed. -/
theorem rightMid_val : rightMid.1 = rawSeed.place cRightPos tileC := by
  rw [rightMid, system.attachState_val]
  rfl

/-- The intermediate right state holds `C` at its cell. -/
theorem rightMid_cRight : rightMid.1 cRightPos = some tileC := by
  rw [rightMid_val]
  exact Configuration.place_same _ _ _

/-- The `Y` cell is still vacant in the intermediate right state. -/
theorem rightMid_yPos_vacant : rightMid.1 yPos = none := by
  rw [rightMid_val,
    Configuration.place_of_ne _ tileC (show yPos ≠ cRightPos by decide)]
  exact rawSeed_of_ne (by decide) (by decide)

/-- `Y` may attach east of the freshly placed right `C` through the single
matching chain glue. -/
theorem y_canAttach : system.CanAttach rightMid yPos tileY := by
  refine ⟨by simp [system, tileSet], ?_⟩
  apply enabledAt_of_singleSideSufficient
  · exact rightMid_yPos_vacant
  · refine ⟨west, ?_⟩
    change 1 ≤ contribution gluePhysics.interactionLaw rightMid.1 yPos
      tileY west
    simp only [contribution, west_neighbor_yPos, rightMid_cRight]
    simp [bondStrength, tileC, tileY, east, west, chainGlue, gluePhysics,
      GluePhysics.interactionLaw, Geometry.Direction.opposite,
      Geometry.AxisSign.opposite]

/-- Final state of the right history: seed plus `C` at `(1,1)` and `Y` at
`(2,1)`. -/
def rightFinal : system.State :=
  system.attachState rightMid yPos tileY y_canAttach

/-- The right history's first chronological placement. -/
def cRightPlacement : system.Placement := ⟨cRightPos, tileC⟩

/-- The right history's second chronological placement. -/
def yPlacement : system.Placement := ⟨yPos, tileY⟩

/-- The right placement history, in chronological order. -/
def rightPlacements : List system.Placement := [cRightPlacement, yPlacement]

/-- Required fact 1b, right: the two-placement history is a genuine run. -/
theorem rightRun :
    system.PlacementRun system.seedState rightPlacements rightFinal :=
  System.PlacementRun.cons cRight_canAttach
    (System.PlacementRun.cons y_canAttach
      (System.PlacementRun.nil rightFinal))

/-! ## Exact final assembly values -/

/-- The left final assembly is the seed with `C` placed at `(1,0)`. -/
theorem leftFinal_val : leftFinal.1 = rawSeed.place cLeftPos tileC := by
  rw [leftFinal, system.attachState_val]
  rfl

/-- The left final retains seed tile `A`. -/
theorem leftFinal_aPos : leftFinal.1 aPos = some tileA := by
  rw [leftFinal_val,
    Configuration.place_of_ne _ tileC (show aPos ≠ cLeftPos by decide)]
  exact rawSeed_aPos

/-- The left final holds `C` at its growth cell. -/
theorem leftFinal_cLeft : leftFinal.1 cLeftPos = some tileC := by
  rw [leftFinal_val]
  exact Configuration.place_same _ _ _

/-- The witness cell `(2,0)` is empty in the left final. -/
theorem leftFinal_witness : leftFinal.1 witnessPos = none := by
  rw [leftFinal_val,
    Configuration.place_of_ne _ tileC (show witnessPos ≠ cLeftPos by decide)]
  exact rawSeed_of_ne (by decide) (by decide)

/-- The right final assembly is the seed with `C` and `Y` placed. -/
theorem rightFinal_val :
    rightFinal.1 = (rawSeed.place cRightPos tileC).place yPos tileY := by
  rw [rightFinal, system.attachState_val, rightMid_val]

/-- The right final retains seed tile `B`. -/
theorem rightFinal_bPos : rightFinal.1 bPos = some tileB := by
  rw [rightFinal_val,
    Configuration.place_of_ne _ tileY (show bPos ≠ yPos by decide),
    Configuration.place_of_ne _ tileC (show bPos ≠ cRightPos by decide)]
  exact rawSeed_bPos

/-- The right final holds `C` at its shifted growth cell. -/
theorem rightFinal_cRight : rightFinal.1 cRightPos = some tileC := by
  rw [rightFinal_val,
    Configuration.place_of_ne _ tileY (show cRightPos ≠ yPos by decide)]
  exact Configuration.place_same _ _ _

/-- The right final holds `Y` at `(2,1)`. -/
theorem rightFinal_yPos : rightFinal.1 yPos = some tileY := by
  rw [rightFinal_val]
  exact Configuration.place_same _ _ _

/-- The witness cell `(2,0)` is also empty in the right final. -/
theorem rightFinal_witness : rightFinal.1 witnessPos = none := by
  rw [rightFinal_val,
    Configuration.place_of_ne _ tileY (show witnessPos ≠ yPos by decide),
    Configuration.place_of_ne _ tileC
      (show witnessPos ≠ cRightPos by decide)]
  exact rawSeed_of_ne (by decide) (by decide)

/-! ## Exact seed-event interfaces (required fact 3) -/

/-- `A`'s east glue crossing the base window at time zero. -/
def aEastEvent : Event 2 Label := ⟨aPos, east, boundaryGlue⟩

/-- `B`'s east glue crossing the shifted window at time zero. -/
def bEastEvent : Event 2 Label := ⟨bPos, east, boundaryGlue⟩

/-- Complete classification of the unordered time-zero seed events of the
two-tile seed against an arbitrary window: each of the four nonblank seed
ports contributes exactly when its oriented face crosses that window. -/
theorem mem_seedEvents_system_iff (w : Geometry.Window 2)
    (event : Event 2 Label) :
    event ∈ seedEvents system.seed system.seed_finite w ↔
      (event = ⟨aPos, east, boundaryGlue⟩ ∧
          Geometry.Face.based aPos east ∈ w.boundary) ∨
        (event = ⟨aPos, north, chainGlue⟩ ∧
          Geometry.Face.based aPos north ∈ w.boundary) ∨
        (event = ⟨bPos, east, boundaryGlue⟩ ∧
          Geometry.Face.based bPos east ∈ w.boundary) ∨
        (event = ⟨bPos, south, chainGlue⟩ ∧
          Geometry.Face.based bPos south ∈ w.boundary) := by
  rw [mem_seedEvents_iff]
  constructor
  · rintro ⟨tile, hsrc, hport, hboundary⟩
    rw [system_seed_eq] at hsrc
    by_cases ha : event.source = aPos
    · rw [ha, rawSeed_aPos] at hsrc
      have htile : tile = tileA := Option.some.inj hsrc.symm
      subst tile
      by_cases hde : event.direction = east
      · left
        have hlabel : event.label = boundaryGlue := by
          rw [hde, tileA_east_port] at hport
          exact (Option.some.inj hport).symm
        exact ⟨Event.ext ha hde hlabel, by rw [← ha, ← hde]; exact hboundary⟩
      · by_cases hdn : event.direction = north
        · right; left
          have hlabel : event.label = chainGlue := by
            rw [hdn, tileA_north_port] at hport
            exact (Option.some.inj hport).symm
          exact ⟨Event.ext ha hdn hlabel,
            by rw [← ha, ← hdn]; exact hboundary⟩
        · simp [tileA, hde, hdn] at hport
    · by_cases hb : event.source = bPos
      · rw [hb, rawSeed_bPos] at hsrc
        have htile : tile = tileB := Option.some.inj hsrc.symm
        subst tile
        by_cases hde : event.direction = east
        · right; right; left
          have hlabel : event.label = boundaryGlue := by
            rw [hde, tileB_east_port] at hport
            exact (Option.some.inj hport).symm
          exact ⟨Event.ext hb hde hlabel,
            by rw [← hb, ← hde]; exact hboundary⟩
        · by_cases hds : event.direction = south
          · right; right; right
            have hlabel : event.label = chainGlue := by
              rw [hds, tileB_south_port] at hport
              exact (Option.some.inj hport).symm
            exact ⟨Event.ext hb hds hlabel,
              by rw [← hb, ← hds]; exact hboundary⟩
          · simp [tileB, hde, hds] at hport
      · rw [rawSeed_of_ne ha hb] at hsrc
        simp at hsrc
  · rintro (⟨rfl, hbd⟩ | ⟨rfl, hbd⟩ | ⟨rfl, hbd⟩ | ⟨rfl, hbd⟩)
    · exact ⟨tileA, system_seed_aPos, tileA_east_port, hbd⟩
    · exact ⟨tileA, system_seed_aPos, tileA_north_port, hbd⟩
    · exact ⟨tileB, system_seed_bPos, tileB_east_port, hbd⟩
    · exact ⟨tileB, system_seed_bPos, tileB_south_port, hbd⟩

/-- Required fact 3, base frame: the exact unordered seed interface of the
base window is the singleton `A`-east event.  `B`'s east face does not cross
row zero, and the two vertical seed ports never cross either window. -/
theorem seedEvents_window_eq :
    seedEvents system.seed system.seed_finite window = {aEastEvent} := by
  ext event
  rw [mem_seedEvents_system_iff, Finset.mem_singleton]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨rfl, hbd⟩ | ⟨rfl, hbd⟩ | ⟨rfl, hbd⟩)
    · rfl
    · exact absurd ((based_mem_boundary_iff window aPos north).mp hbd)
        (by decide)
    · exact absurd ((based_mem_boundary_iff window bPos east).mp hbd)
        (by decide)
    · exact absurd ((based_mem_boundary_iff window bPos south).mp hbd)
        (by decide)
  · rintro rfl
    exact Or.inl ⟨rfl, aEast_mem_boundary⟩

/-- Required fact 3, shifted frame: the exact unordered seed interface of the
shifted window is the singleton `B`-east event. -/
theorem seedEvents_translated_window_eq :
    seedEvents system.seed system.seed_finite (window.translate shift) =
      {bEastEvent} := by
  ext event
  rw [mem_seedEvents_system_iff, Finset.mem_singleton]
  constructor
  · rintro (⟨rfl, hbd⟩ | ⟨rfl, hbd⟩ | ⟨rfl, _⟩ | ⟨rfl, hbd⟩)
    · exact absurd
        ((based_mem_boundary_iff (window.translate shift) aPos east).mp hbd)
        (by decide)
    · exact absurd
        ((based_mem_boundary_iff (window.translate shift) aPos north).mp hbd)
        (by decide)
    · rfl
    · exact absurd
        ((based_mem_boundary_iff (window.translate shift) bPos south).mp hbd)
        (by decide)
  · rintro rfl
    exact Or.inr (Or.inr (Or.inl ⟨rfl, bEast_mem_translated_boundary⟩))

/-- Inversely translating `B`'s shifted-frame seed event yields exactly `A`'s
base-frame seed event.  With the opposite sign the source would land at
`![0, 2]`, so this identity fixes the translation orientation. -/
theorem bEastEvent_translate :
    bEastEvent.translate (-shift) = aEastEvent :=
  Event.ext neg_shift_translate_bPos rfl rfl

/-- Required fact 3, agreement: the two unordered time-zero interfaces are
exact translates of one another under the inverse shift. -/
theorem seed_events_agree :
    seedEvents system.seed system.seed_finite window =
      (seedEvents system.seed system.seed_finite
        (window.translate shift)).image (Event.translate (-shift)) := by
  rw [seedEvents_window_eq, seedEvents_translated_window_eq,
    Finset.image_singleton, bEastEvent_translate]

/-! ## Exact placement movies and complete agreement (required fact 4) -/

/-- The left `C` placement's single observable event: its west boundary
glue. -/
def cLeftEvent : Event 2 Label := ⟨cLeftPos, west, boundaryGlue⟩

/-- The right `C` placement's single observable event in the shifted
window. -/
def cRightEvent : Event 2 Label := ⟨cRightPos, west, boundaryGlue⟩

/-- The left placement emits its west boundary event. -/
theorem cLeftEvent_mem : cLeftEvent ∈ eventsOf window cLeftPos tileC :=
  (mem_eventsOf_iff window cLeftPos tileC cLeftEvent).mpr
    ⟨tileC_west_port, rfl, cLeftWest_mem_boundary⟩

/-- The right `C` placement emits its west boundary event in the shifted
window. -/
theorem cRightEvent_mem :
    cRightEvent ∈ eventsOf (window.translate shift) cRightPos tileC :=
  (mem_eventsOf_iff (window.translate shift) cRightPos tileC
    cRightEvent).mpr
    ⟨tileC_west_port, rfl, cRightWest_mem_translated_boundary⟩

/-- The `Y` placement is invisible to the shifted window: its only nonblank
port faces the already occupied interior of the true pocket. -/
theorem y_events_nil :
    eventsOf (window.translate shift) yPos tileY = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro event hevent
  rcases (mem_eventsOf_iff (window.translate shift) yPos tileY event).mp
      hevent with ⟨hport, hsource, hboundary⟩
  by_cases hd : event.direction = west
  · have hface : Geometry.Face.based yPos west ∈
        (window.translate shift).boundary := by
      rw [← hsource, ← hd]
      exact hboundary
    exact absurd
      ((based_mem_boundary_iff (window.translate shift) yPos west).mp hface)
      (by decide)
  · simp [tileY, hd] at hport

/-- The exact left movie: one atomic batch, `C`'s west boundary event. -/
theorem left_movie_eq :
    movieOf leftPlacements window = [batchOf window cLeftPos tileC] := by
  have hne : (batchOf window cLeftPos tileC).events.isEmpty = false :=
    List.isEmpty_eq_false_iff_exists_mem.mpr ⟨cLeftEvent, cLeftEvent_mem⟩
  have hbatch : nonemptyBatchOf window cLeftPos tileC =
      some (batchOf window cLeftPos tileC) := by
    simp [nonemptyBatchOf, hne]
  simp [movieOf, leftPlacements, leftPlacement, hbatch]

/-- The exact right movie: one atomic batch from the shifted `C` placement;
the later `Y` placement contributes no batch at all. -/
theorem right_movie_eq :
    movieOf rightPlacements (window.translate shift) =
      [batchOf (window.translate shift) cRightPos tileC] := by
  have hne : (batchOf (window.translate shift) cRightPos tileC).events.isEmpty
      = false :=
    List.isEmpty_eq_false_iff_exists_mem.mpr ⟨cRightEvent, cRightEvent_mem⟩
  have hcbatch : nonemptyBatchOf (window.translate shift) cRightPos tileC =
      some (batchOf (window.translate shift) cRightPos tileC) := by
    simp [nonemptyBatchOf, hne]
  have hybatch : nonemptyBatchOf (window.translate shift) yPos tileY =
      none := by
    simp [nonemptyBatchOf, batchOf, y_events_nil]
  simp [movieOf, rightPlacements, cRightPlacement, yPlacement, hcbatch,
    hybatch]

/-- The right batch is exactly the shifted image of the left batch.  This is
proved by the event-generation covariance theorem at the correct shift; the
identity is false with the opposite sign. -/
theorem right_batch_eq_translate :
    batchOf (window.translate shift) cRightPos tileC =
      (batchOf window cLeftPos tileC).translate shift := by
  refine Batch.ext ?_ ?_
  · show cRightPos = Geometry.Position.translate shift cLeftPos
    exact shift_translate_cLeft.symm
  · show eventsOf (window.translate shift) cRightPos tileC =
      (eventsOf window cLeftPos tileC).map (Event.translate shift)
    rw [← shift_translate_cLeft]
    exact eventsOf_translate shift window cLeftPos tileC

/-- Required fact 4a: the two chronological placement movies agree under the
inverse shift, although the histories have different lengths. -/
theorem placement_movies_agree :
    movieOf leftPlacements window =
      Movies.translate (-shift)
        (movieOf rightPlacements (window.translate shift)) := by
  rw [left_movie_eq, right_movie_eq, right_batch_eq_translate]
  simp [Movies.translate]

/-- Required fact 4b: complete seeded-movie agreement.  The unordered
time-zero components agree by `seed_events_agree` and the chronological
components agree by `placement_movies_agree`; nothing is discharged by a
reflexive translation. -/
theorem seeded_movies_agree :
    seededMovieOf system leftPlacements window =
      (seededMovieOf system rightPlacements
        (window.translate shift)).translate (-shift) := by
  refine SeededMovie.ext ?_ ?_
  · rw [SeededMovie.translate_seed]
    exact seed_events_agree
  · rw [SeededMovie.translate_placements]
    exact placement_movies_agree

/-! ## Failure of the old clearance premise (required fact 5) -/

/-- The `A`–`C` boundary bond is positive in the left final assembly. -/
theorem aEast_positive_left :
    PositiveBond system.glue.interactionLaw leftFinal.1
      (Geometry.Face.based aPos east) := by
  change 0 < faceStrength gluePhysics.interactionLaw leftFinal.1
    (Geometry.Face.based aPos east)
  simp only [faceStrength, Geometry.Face.based_cell,
    Geometry.Face.based_neighbor, east_neighbor_aPos, leftFinal_aPos,
    leftFinal_cLeft]
  simp [bondStrength, tileA, tileC, east, west, boundaryGlue,
    gluePhysics, GluePhysics.interactionLaw]

/-- Required fact 5, left: the old seed-boundary-clearance premise is false
for the left history, because seed tile `A` owns a positive base-window
boundary bond. -/
theorem not_seedBondClear_left : ¬SeedBondClear system leftFinal window := by
  intro hclear
  have hnone := hclear (Geometry.Face.based aPos east) aEast_mem_boundary
    aEast_positive_left
  change rawSeed aPos = none at hnone
  rw [rawSeed_aPos] at hnone
  contradiction

/-- The `B`–`C` boundary bond is positive in the right final assembly. -/
theorem bEast_positive_right :
    PositiveBond system.glue.interactionLaw rightFinal.1
      (Geometry.Face.based bPos east) := by
  change 0 < faceStrength gluePhysics.interactionLaw rightFinal.1
    (Geometry.Face.based bPos east)
  simp only [faceStrength, Geometry.Face.based_cell,
    Geometry.Face.based_neighbor, east_neighbor_bPos, rightFinal_bPos,
    rightFinal_cRight]
  simp [bondStrength, tileB, tileC, east, west, boundaryGlue,
    gluePhysics, GluePhysics.interactionLaw]

/-- Required fact 5, right: clearance also fails in the shifted frame, where
seed tile `B` owns the positive boundary bond. -/
theorem not_seedBondClear_right :
    ¬SeedBondClear system rightFinal (window.translate shift) := by
  intro hclear
  have hnone := hclear (Geometry.Face.based bPos east)
    bEast_mem_translated_boundary bEast_positive_right
  change rawSeed bPos = none at hnone
  rw [rawSeed_bPos] at hnone
  contradiction

/-! ## A placement event whose positive mate is seed-owned (required fact 6) -/

/-- The `C`–`A` bond is positive read from the placement side. -/
theorem cLeftWest_positive_left :
    PositiveBond system.glue.interactionLaw leftFinal.1
      (Geometry.Face.based cLeftPos west) := by
  change 0 < faceStrength gluePhysics.interactionLaw leftFinal.1
    (Geometry.Face.based cLeftPos west)
  simp only [faceStrength, Geometry.Face.based_cell,
    Geometry.Face.based_neighbor, west_neighbor_cLeft, leftFinal_aPos,
    leftFinal_cLeft]
  simp [bondStrength, tileA, tileC, east, west, boundaryGlue,
    gluePhysics, GluePhysics.interactionLaw]

/-- Required fact 6a: the left history's single placement event eventually
bonds in the left final assembly. -/
theorem eventuallyBonded_left_event :
    EventuallyBonded system.glue leftFinal.1 cLeftEvent := by
  rw [eventuallyBonded_iff]
  refine ⟨cLeftWest_positive_left, ?_⟩
  have hvalue : leftFinal.1 cLeftEvent.source = some tileC := leftFinal_cLeft
  rw [hvalue]
  exact tileC_west_port

/-- Required fact 6b: the placement-only movie-internal mate test fails on
that same event, because its unique positive mate is `A`'s time-zero seed
event, which no placement batch contains.  This is exactly the gap closed by
the unordered seed interface. -/
theorem not_hasMateEvent_left_event :
    ¬HasMateEvent system.glue (movieOf leftPlacements window) cLeftEvent := by
  rintro ⟨_, batch, hbatch, mate, hmate, hsource, _, _⟩
  rw [left_movie_eq, List.mem_singleton] at hbatch
  subst batch
  have hmateSource : mate.source = cLeftPos :=
    mem_eventsOf_source window cLeftPos tileC hmate
  have hmateSeed : mate.source = aPos := by
    rw [hsource]
    show cLeftEvent.face.neighbor = aPos
    exact west_neighbor_cLeft
  have : cLeftPos = aPos := hmateSource.symm.trans hmateSeed
  exact absurd this (by decide)

/-- The complete seeded observation does contain the mate: `A`'s unordered
time-zero seed event witnesses the seeded mate test for the same placement
event. -/
theorem seededMovie_hasMateEvent_left_event :
    (seededMovieOf system leftPlacements window).HasMateEvent system.glue
      cLeftEvent := by
  refine ⟨by decide, aEastEvent, Or.inl ?_, ?_, ?_, rfl⟩
  · show aEastEvent ∈ seedEvents system.seed system.seed_finite window
    rw [seedEvents_window_eq]
    exact Finset.mem_singleton_self aEastEvent
  · show aEastEvent.source = cLeftEvent.face.neighbor
    exact west_neighbor_cLeft.symm
  · show aEastEvent.direction = cLeftEvent.direction.opposite
    decide

/-! ## The reverse-frame seed-endpoint match (required fact 7) -/

/-- The shift carries `A` onto `B`; forward companion of
`neg_shift_translate_bPos`. -/
theorem shift_translate_aPos :
    Geometry.Position.translate shift aPos = bPos := by decide

/-- Forward-translating `A`'s base-frame seed event yields exactly `B`'s
shifted-frame seed event. -/
theorem aEastEvent_translate : aEastEvent.translate shift = bEastEvent :=
  Event.ext shift_translate_aPos rfl rfl

/-- The nontrivial reverse-frame endpoint match: every seed-owned positive
boundary endpoint of the right final in the shifted window has a matching
seed port at its inversely shifted cell.  Its time-zero premise is the exact
translated seed-event equality read back in the shifted frame. -/
theorem seedEndpointMatch_right_frame :
    SeedEndpointMatch system (window.translate shift) (-shift) rightFinal := by
  apply seedEndpointMatch_of_seedEvents_eq
  rw [Geometry.Window.translate_neg, neg_neg,
    seedEvents_translated_window_eq, seedEvents_window_eq,
    Finset.image_singleton, aEastEvent_translate]

/-- Required fact 7: applying the reverse-frame match at seed tile `B` and
direction east produces a matching seed tile at the inversely shifted cell
`translate (-shift) bPos`. -/
theorem seedEndpointMatch_right_at_bPos :
    ∃ targetTile,
      system.seed (Geometry.Position.translate (-shift) bPos) =
          some targetTile ∧
        targetTile east = tileB east :=
  seedEndpointMatch_right_frame east rightFinal_bPos
    bEast_mem_translated_boundary bEast_positive_right system_seed_bPos

/-- The matched target cell is exactly the anchored `A` cell, and the
matching tile is `A` itself with an equal east port.  Together with
`neg_shift_translate_bPos` this fixes both the sign and the target cell of
the reverse-frame match. -/
theorem seedEndpointMatch_right_target_resolved :
    system.seed (Geometry.Position.translate (-shift) bPos) = some tileA ∧
      tileA east = tileB east := by
  constructor
  · rw [neg_shift_translate_bPos]
    exact system_seed_aPos
  · decide

/-- With the reversed sign the candidate endpoint cell `translate shift bPos
= ![0, 2]` holds no seed tile at all, so the endpoint match genuinely
depends on the `-shift` orientation. -/
theorem no_seed_at_positively_translated_endpoint :
    system.seed (Geometry.Position.translate shift bPos) = none := by
  rw [system_seed_eq]
  exact rawSeed_of_ne (by decide) (by decide)

/-! ## The seeded Window Movie Lemma applies (required fact 8) -/

/-- Required fact 8a: both natural-frame conclusions of the complete finite
seeded Window Movie Lemma hold for this system, although `SeedBondClear`
fails in both frames.  Each hybrid is produced in its own anchored seed
frame. -/
theorem finite_seeded_window_movie_lemma_applies :
    (∃ first : system.State,
        system.FiniteProduces system.seedState first ∧
          first.1 = hybridRaw window shift leftFinal.1 rightFinal.1) ∧
      (∃ second : system.State,
        system.FiniteProduces system.seedState second ∧
          second.1 = hybridRaw (window.translate shift) (-shift)
            rightFinal.1 leftFinal.1) :=
  finiteSeededWindowMovieLemma system window shift leftRun rightRun
    seed_on_left_shore seed_on_translated_shore seeded_movies_agree

/-- The first natural-frame hybrid assembly, named for the cell computations
below. -/
def firstHybrid : RawAssembly 2 (GluePort Label) :=
  hybridRaw window shift leftFinal.1 rightFinal.1

/-- Required fact 8b: the first hybrid holds `Y` at the witness cell
`(2,0)`: that cell lies on the true shore, so the hybrid reads the right
final at the inversely shifted cell `(2,1)`. -/
theorem firstHybrid_witnessPos : firstHybrid witnessPos = some tileY := by
  rw [firstHybrid,
    hybridRaw_of_true _ _ _ _ (show window witnessPos = true by decide)]
  show rightFinal.1 (witnessPos - (-shift)) = some tileY
  rw [show witnessPos - (-shift) = yPos by decide]
  exact rightFinal_yPos

/-- The first hybrid is not the left final: the left history never places a
tile at the witness cell. -/
theorem firstHybrid_ne_leftFinal : firstHybrid ≠ leftFinal.1 := by
  intro h
  have hcell := congrFun h witnessPos
  rw [firstHybrid_witnessPos, leftFinal_witness] at hcell
  contradiction

/-- The first hybrid is not the right final either: the right history's `Y`
sits at `(2,1)`, not at the witness cell.  With `firstHybrid_ne_leftFinal`,
the accepted splice output is a genuinely new assembly. -/
theorem firstHybrid_ne_rightFinal : firstHybrid ≠ rightFinal.1 := by
  intro h
  have hcell := congrFun h witnessPos
  rw [firstHybrid_witnessPos, rightFinal_witness] at hcell
  contradiction

end TranslatedSeedBoundary
end Counterexamples
end Movies
end Tile
