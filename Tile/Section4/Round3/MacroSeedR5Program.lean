/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.MacroSeedR5Lane

@[expose] public section


/-!
# P13: the concrete R5 macroseed placement list

`r5SeedList n y₀ mask words tidC tid` is the emitted seed list: the `SEEDC` placement at
the placed race centre `placeR5 n y₀ (0,0,-14)`, followed by the placements
`placeR5 n y₀ r` of the `seedRelM` cells (trunk, and for each side `k` with `mask k` the
turned lane and the residue branch `seedManifest branchTemplates (resOrigin n) (words k)`),
each written as the coordinate list `[x, y, z]`.  The masked cells are a sublist of the
unmasked `seedRel` cells (`mem_seedRel_of_mem_seedRelM`), so every geometric fact below
holds for every mask.  `r5Program` is the `ProgramData` with that seed list.

The tile ids are parameters (`tidC` for `SEEDC`, `tid r` for the cell at signed offset
`r`): they are the platform numbering of the seed keys, which exists in Lean only once
the U4 union is fixed there.  None of the geometric statements below reads them.

Discharged here (for any `D : R5CodeData` whose `program.seed` is `r5SeedList`):

* `hprog`, `hseedc`, `hrest` of `MacroSeedR5Lane.seedCellsAt_emitted` and
  `MacroSeedR5Census.census_emitted` (`r5SeedList_shape`);
* `seedCellsAt_r5`, and from it `seedLayout_r5` (A6's `SeedLayout`) and
  `neighbourResidue_r5` (A5's `NeighbourResidue`), for words of length `L`;
* `census_r5`: `SeedCentreCensus` (A2/A3 input), given the seed table names the
  `SEEDC` tile and the centre is `centerOff`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.MacroSeedR5Program

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.Rebuild
open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.Section4.Round3.MacroSeedR5Decode (placeR5 SeedCentreCensus)
open Tile.Section4.Round3.MacroSeedR5Census (seedRel)
open Tile.Section4.Round3.MacroSeedR5Branch (branchTemplates branchTemplates_bounds)
open Tile.Section4.Round3.MacroSeedR5Lane
open Tile.Section4.Round3.R5ServiceInstallLayout (slice)

/-- A position as a seed coordinate list `[x, y, z]`. -/
def posCode (p : Position 3) : List ℤ := [p 0, p 1, p 2]

theorem position_posCode (p : Position 3) (t : ℕ) :
    (⟨posCode p, t⟩ : SeedPlacementCode).position 3 = p := by
  funext i
  fin_cases i <;> rfl

/-- The signed position of the race centre `(0, 0, -14)`. -/
abbrev centreRel : Position 3 := PassDriverRaceGenerated.cellPos PassDriverRace.centreCell

/-- **The masked emitted cells** (the source analysis §1.3): the trunk and hub, and the lane and
residue branch of side `k` only when `mask k` (a productive side).  With no productive
side only `SEEDC` and its trunk remain. -/
def seedRelM (n : ℕ) (words : Fin 4 → List Bool) (mask : Fin 4 → Bool) : List (Position 3) :=
  MacroSeedR5Census.trunk ++ (List.finRange 4).flatMap fun k =>
    if mask k then
      (MacroSeedR5Census.lanePath n ++
        (SeedColumns.seedManifest branchTemplates (resOrigin n) (words k)).map (·.position)).map
          (MacroSeedR5Census.rho k)
    else []

/-- Every masked cell is an unmasked cell. -/
theorem mem_seedRel_of_mem_seedRelM {n : ℕ} {words : Fin 4 → List Bool} {mask : Fin 4 → Bool}
    {r : Position 3} (h : r ∈ seedRelM n words mask) :
    r ∈ seedRel n branchTemplates (fun _ => resOrigin n) words := by
  unfold seedRelM at h
  unfold seedRel
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  · obtain ⟨k, hk, hr⟩ := List.mem_flatMap.mp h
    split at hr
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, hk, hr⟩)
    · simp at hr

/-- The all-true mask is the unmasked list. -/
theorem seedRelM_true (n : ℕ) (words : Fin 4 → List Bool) :
    seedRelM n words (fun _ => true) = seedRel n branchTemplates (fun _ => resOrigin n) words := by
  simp [seedRelM, seedRel]

/-- **The emitted R5 seed list** for the branch mask `mask`. -/
def r5SeedList (n : ℕ) (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (tidC : ℕ) (tid : Position 3 → ℕ) : List SeedPlacementCode :=
  ⟨posCode (placeR5 n y₀ centreRel), tidC⟩ ::
    (seedRelM n words mask).map fun r => ⟨posCode (placeR5 n y₀ r), tid r⟩

/-- **The emitted R5 program**: scale predecessor and decoder rows are the code's. -/
def r5Program (scalePred : ℕ) (decoder : List (Option ℕ)) (n : ℕ) (y₀ : Position 2)
    (mask : Fin 4 → Bool) (words : Fin 4 → List Bool) (tidC : ℕ) (tid : Position 3 → ℕ) :
    ProgramData :=
  ⟨scalePred, r5SeedList n y₀ mask words tidC tid, decoder⟩

/-- **The list shape** consumed by `seedCellsAt_emitted` and `census_emitted`. -/
theorem r5SeedList_shape (n : ℕ) (y₀ : Position 2) (mask : Fin 4 → Bool)
    (words : Fin 4 → List Bool) (tidC : ℕ) (tid : Position 3 → ℕ) :
    (⟨posCode (placeR5 n y₀ centreRel), tidC⟩ : SeedPlacementCode).position 3 =
        placeR5 n y₀ centreRel ∧
      ∀ e ∈ (seedRelM n words mask).map
          (fun r => (⟨posCode (placeR5 n y₀ r), tid r⟩ : SeedPlacementCode)),
        ∃ r ∈ seedRel n branchTemplates (fun _ => resOrigin n) words,
          e.position 3 = placeR5 n y₀ r := by
  refine ⟨position_posCode _ _, fun e he => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact ⟨r, mem_seedRel_of_mem_seedRelM hr, position_posCode _ _⟩

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

/-- **`SeedCellsAt` for the emitted program.** -/
theorem seedCellsAt_r5 (D : R5CodeData platform index code hcode) {y₀ : Position 2}
    {mask : Fin 4 → Bool} {words : Fin 4 → List Bool} {tidC : ℕ} {tid : Position 3 → ℕ}
    (hprog : D.program.seed = r5SeedList D.n y₀ mask words tidC tid) :
    SeedCellsAt D.n (slice.embed y₀) D.simulator words :=
  seedCellsAt_emitted D words hprog (r5SeedList_shape D.n y₀ mask words tidC tid).1
    (r5SeedList_shape D.n y₀ mask words tidC tid).2

/-- **A6's `SeedLayout` for the emitted program**, words of length `L`. -/
theorem seedLayout_r5 (D : R5CodeData platform index code hcode) {y₀ : Position 2}
    {mask : Fin 4 → Bool} {words : Fin 4 → List Bool} {tidC : ℕ} {tid : Position 3 → ℕ}
    (hprog : D.program.seed = r5SeedList D.n y₀ mask words tidC tid)
    (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 D.n) :
    RetentionR5SeedLayout.SeedLayout D.n (slice.embed y₀) D.simulator :=
  seedLayout_of_cells hlen (seedCellsAt_r5 D hprog)

/-- **A5's `NeighbourResidue` for the emitted program**, words of length `L`. -/
theorem neighbourResidue_r5 (D : R5CodeData platform index code hcode) {y₀ : Position 2}
    {mask : Fin 4 → Bool} {words : Fin 4 → List Bool} {tidC : ℕ} {tid : Position 3 → ℕ}
    (hprog : D.program.seed = r5SeedList D.n y₀ mask words tidC tid)
    (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 D.n) :
    R5SeedLaneVacant.NeighbourResidue D.n (slice.embed y₀) D.simulator
      (fun s => words (sideIdx s)) :=
  neighbourResidue_of_cells hlen (seedCellsAt_r5 D hprog)

/-- **The centre census for the emitted program** (the A2/A3 input), given that the
seed table names the `SEEDC` tile `t₀` and the centre is `centerOff`. -/
theorem census_r5 (D : R5CodeData platform index code hcode)
    (hcenter : ∀ i, ((D.center i : Fin D.scale) : ℕ) = ((ReprR5.centerOff D.n i : Fin _) : ℕ))
    {y₀ : Position 2} {mask : Fin 4 → Bool} {words : Fin 4 → List Bool} {tidC : ℕ} {tid : Position 3 → ℕ}
    {t₀ : TileType 2 (GluePort code.Label)}
    (hprog : D.program.seed = r5SeedList D.n y₀ mask words tidC tid)
    (htable : D.seedOf (index.decodeTileId tidC) = some t₀) :
    SeedCentreCensus D Paper.GridLayout.slice y₀ t₀ :=
  MacroSeedR5Census.census_emitted D hcenter
    (fun b f l e he => (branchTemplates_bounds b f l e he).2.2.2.2.2.2.1)
    (o := fun _ => resOrigin D.n) (fun _ => rfl) words hprog
    (r5SeedList_shape D.n y₀ mask words tidC tid).1 (r5SeedList_shape D.n y₀ mask words tidC tid).2
    htable

end Tile.Section4.Round3.MacroSeedR5Program

#print axioms Tile.Section4.Round3.MacroSeedR5Program.r5SeedList_shape
#print axioms Tile.Section4.Round3.MacroSeedR5Program.seedCellsAt_r5
#print axioms Tile.Section4.Round3.MacroSeedR5Program.seedLayout_r5
#print axioms Tile.Section4.Round3.MacroSeedR5Program.neighbourResidue_r5
#print axioms Tile.Section4.Round3.MacroSeedR5Program.census_r5
#print axioms Tile.Section4.Round3.MacroSeedR5Program.mem_seedRel_of_mem_seedRelM
#print axioms Tile.Section4.Round3.MacroSeedR5Program.seedRelM_true
