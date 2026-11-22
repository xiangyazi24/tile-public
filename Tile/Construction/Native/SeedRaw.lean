/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Platform.Construction
import Tile.Construction.Seed.WordsPrimrec
import Tile.Simulation.IntPrimrec

/-!
# The native R5Star seed list as first-order data

The emitted seed of the R5Star construction is
`(Tile.Construction.Seed.Seed.program … n y₀ mask words).seed`: one placement per cell of the
manifest `fullM`, with the platform id of the tile there (`r5Tid`).  Every
manifest tile is a fixed template `Entry` turned by `qt k` and relabelled by
`runtimeLabel ∘ sideLabel k`, for the side `k` it serves.

This module keeps the manifest *keyed*: a list of signed relative positions
`ℤ × ℤ × ℤ`, sides `k : Fin 4` and template entries (`keyedRel`), placed by
integer arithmetic (`placeT`, `rhoT`).  `seed_eq_keyed` states that the
emitted seed is the keyed list read through `posT` and `idFun k e` (the platform
id of the turned, relabelled template tile).  The id depends only on `k` and
the six face codes of `e`, a finite datum, so its primitive recursion needs no
table.
-/

set_option autoImplicit false

namespace Tile.Construction.Native.SeedRaw

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSeed
open Tile.Construction.Seed.Columns (Entry seedManifest cellPos colCell colTemplate)
open Tile.Construction.Seed.MacroSeedGlue (moveCell movedM move mapTile)
open Tile.Construction.Seed.MacroSeedCensus (rho laneX laneY)
open Tile.Construction.Seed.MacroSeedLane (resOrigin)
open Tile.Construction.Seed.MacroSeedProgram (seedRelM posCode centreRel)
open Tile.Construction.Seed.MacroSeedDecode (placeR5)
open Tile.Construction.Seed.MacroSeedBranch (branchTemplates)
open Tile.Construction.Seed.MacroSeedValid

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex

/-! ## 1. Keyed manifests -/

/-- A signed triple as a position. -/
def toPos (t : ℤ × ℤ × ℤ) : Position 3 := ![t.1, t.2.1, t.2.2]

/-- The centre component: `SEEDC` at `(0,0,-14)` and the trunk with its hub. -/
def centreK (mask : Fin 4 → Bool) : List ((ℤ × ℤ × ℤ) × Entry) :=
  ((0, 0, -14), seedcE) ::
    (List.range 18).map fun j : ℕ => ((0, 0, -15 - (j : ℤ)), trunkT mask j)

/-- The side-`S` lane. -/
def laneK (n : ℕ) : List ((ℤ × ℤ × ℤ) × Entry) :=
  (List.range (laneY n).toNat).map (fun j : ℕ => ((0, (j : ℤ) + 1, -32), northT n j)) ++
    (List.range (-laneX n).toNat).map
      (fun j : ℕ => ((-((j : ℤ) + 1), laneY n, -32), westT n j)) ++
      (List.range 38).map (fun j : ℕ => ((laneX n, laneY n, -31 + (j : ℤ)), riserE))

/-- The residue origin as a triple. -/
def resOriginT (n : ℕ) : ℤ × ℤ × ℤ :=
  (-(32 * (Tile.Construction.Model.Scale.wordLengthR5 n : ℤ) + 17),
      Tile.Construction.Model.Repr.halfScale n + 97, 0)

/-- The side-`S` residue branch of word `w`. -/
def resK (n : ℕ) (w : List Bool) : List ((ℤ × ℤ × ℤ) × Entry) :=
  (List.range w.length).flatMap fun i =>
    (colTemplate branchTemplates w i).map fun e =>
      (((resOriginT n).1 + (32 * (i : ℤ) + e.x), (resOriginT n).2.1 + e.y,
        (resOriginT n).2.2 + e.z), e)

/-- One side-`S` piece. -/
def pieceK (n : ℕ) (w : List Bool) : List ((ℤ × ℤ × ℤ) × Entry) := laneK n ++ resK n w

/-- **The keyed relative manifest**: centre (side `0`) and each active side `k`. -/
def keyedRel (n : ℕ) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool) :
    List ((ℤ × ℤ × ℤ) × Fin 4 × Entry) :=
  (centreK mask).map (fun c => (c.1, 0, c.2)) ++
    (List.finRange 4).flatMap fun k =>
      if mask k then (pieceK n (words k)).map (fun c => (c.1, k, c.2)) else []

/-- The physical tile of a keyed cell. -/
def keyTile (k : Fin 4) (e : Entry) : PhysicalTile 3 String :=
  mapTile (Tile.Construction.Seed.Inventory.runtimeLabel ∘ sideLabel k) (rotateTile (qt k) e.tile)

/-- The quarter turn `rho k` on triples. -/
def rhoT (k : Fin 4) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  match k with
  | 0 => (t.1, t.2.1, t.2.2)
  | 1 => (-t.2.1, t.1, t.2.2)
  | 2 => (-t.1, -t.2.1, t.2.2)
  | 3 => (t.2.1, -t.1, t.2.2)

/-- The placement `placeR5` on triples, from the block origin `(a, b)`. -/
def placeT (n : ℕ) (a b : ℤ) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  ((Tile.Construction.Model.Scale.scaleR5 n : ℤ) * a +
      (Tile.Construction.Model.Repr.halfScale n + t.1),
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) * b +
        (Tile.Construction.Model.Repr.halfScale n + t.2.1),
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) * 0 +
        (Tile.Construction.Model.Repr.halfScale n + t.2.2))

/-! ## 2. Exactness -/

theorem centreM_eq (mask : Fin 4 → Bool) :
    centreM mask = (centreK mask).map fun c => (⟨toPos c.1, c.2.tile⟩ : SeedCell 3 ℕ) := by
  unfold centreM centreK
  simp only [List.map_cons, List.map_map]
  first
    | rfl
    | (congr 1
       all_goals first
         | rfl
         | (congr 1; funext i; fin_cases i <;> rfl)
         | (apply List.map_congr_left; intro j _; rfl))

theorem laneM_eq (n : ℕ) :
    laneM n = (laneK n).map fun c => (⟨toPos c.1, c.2.tile⟩ : SeedCell 3 ℕ) := by
  unfold laneM laneK
  simp only [List.map_append, List.map_map]
  rfl

theorem resM_eq (n : ℕ) (w : List Bool) :
    resM n w = (resK n w).map fun c => (⟨toPos c.1, c.2.tile⟩ : SeedCell 3 ℕ) := by
  unfold resK
  simp only [resM, seedManifest, Tile.Construction.Seed.Columns.column, List.map_flatMap,
      List.map_map]
  apply List.flatMap_congr
  intro i _
  apply List.map_congr_left
  intro e _
  simp only [colCell, Function.comp_apply]
  congr 1
  funext a
  fin_cases a <;>
    simp [cellPos, toPos, resOriginT, resOrigin, Tile.Construction.Seed.MacroSeedCensus.pos,
      Tile.Construction.Seed.Columns.pos, Tile.Construction.Chain.RetentionHome.Lz] <;> ring

theorem pieceM_eq (n : ℕ) (w : List Bool) :
    pieceM n w = (pieceK n w).map fun c => (⟨toPos c.1, c.2.tile⟩ : SeedCell 3 ℕ) := by
  unfold pieceM pieceK
  rw [laneM_eq, resM_eq, List.map_append]

theorem placeR5_rho (n : ℕ) (y₀ : Position 2) (k : Fin 4) (t : ℤ × ℤ × ℤ) :
    placeR5 n y₀ (rho k (toPos t)) = toPos (placeT n (y₀ 0) (y₀ 1) (rhoT k t)) := by
  funext i
  fin_cases k <;> fin_cases i <;>
    simp [placeR5, rho, rhoT, placeT, toPos, Position.translate, Blocks.origin,
      Blocks.scaleInt, Tile.Construction.Model.Repr.frameShift,
          Tile.Construction.Model.Repr.blockScale, Tile.Construction.Seed.MacroSeedCensus.pos,
      Tile.Construction.Encoding.GridLayout.slice, Blocks.SliceEmbedding.plane2In3,
          Tile.Construction.Race.Generated.pos,
      PNat.mk_coe] <;> ring

/-- **The emitted manifest is the keyed manifest.** -/
theorem fullM_eq_keyed (n : ℕ) (y₀ : Position 2) (mask : Fin 4 → Bool)
    (words : Fin 4 → List Bool) :
    fullM Tile.Construction.Seed.Inventory.runtimeLabel n y₀ mask words =
      (keyedRel n mask words).map fun c =>
        (⟨toPos (placeT n (y₀ 0) (y₀ 1) (rhoT c.2.1 c.1)), keyTile c.2.1 c.2.2⟩ :
          SeedCell 3 String) := by
  unfold fullM keyedRel
  rw [List.map_append, List.map_map, List.map_flatMap]
  congr 1
  · unfold movedM
    rw [centreM_eq, List.map_map]
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_apply, moveCell]
    rw [move_zero_eq, ← placeR5_rho, rho_zero]
    rfl
  · congr 1
    funext k
    by_cases hm : mask k = true
    · rw [if_pos hm, if_pos hm, List.map_map]
      unfold movedM
      rw [pieceM_eq, List.map_map]
      apply List.map_congr_left
      intro c _
      simp only [Function.comp_apply, moveCell]
      rw [move_eq, ← placeR5_rho]
      rfl
    · rw [if_neg hm, if_neg hm]
      rfl

/-- The platform id of a keyed cell. -/
noncomputable def idFun (k : Fin 4) (e : Entry) : ℕ :=
  tidOf Tile.Construction.Platform.Platform.tileIndex (some (keyTile k e))

/-- The keyed cell as a runtime placement. -/
noncomputable def placement (n : ℕ) (a b : ℤ) (c : (ℤ × ℤ × ℤ) × Fin 4 × Entry) :
    SeedPlacementCode :=
  ⟨[(placeT n a b (rhoT c.2.1 c.1)).1, (placeT n a b (rhoT c.2.1 c.1)).2.1,
    (placeT n a b (rhoT c.2.1 c.1)).2.2], idFun c.2.1 c.2.2⟩

/-- **The emitted seed list is the keyed list.** -/
theorem seed_eq_keyed (scalePred : ℕ) (decoder : List (Option ℕ)) (n : ℕ)
    (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    (Tile.Construction.Seed.Seed.program scalePred decoder n y₀ mask words).seed =
      (keyedRel n mask words).map (placement n (y₀ 0) (y₀ 1)) := by
  have hseed := r5ValidProgram_seed (index := Tile.Construction.Platform.Platform.tileIndex)
    (ι := Tile.Construction.Seed.Inventory.runtimeLabel) (n := n) (y₀ := y₀) (mask := mask)
        (words := words)
    scalePred decoder
  change (r5ValidProgram scalePred decoder Tile.Construction.Platform.Platform.tileIndex
    Tile.Construction.Seed.Inventory.runtimeLabel n y₀ mask words).seed = _
  rw [hseed]
  have hpos := fullM_pos Tile.Construction.Seed.Inventory.runtimeLabel n y₀ mask words
  have hnodup := fullM_nodup (ι := Tile.Construction.Seed.Inventory.runtimeLabel) (y₀ := y₀)
      (mask := mask) hlen
  set M := fullM Tile.Construction.Seed.Inventory.runtimeLabel n y₀ mask words with hM
  have hstep : (centreRel :: seedRelM n words mask).map (fun r =>
      (⟨posCode (placeR5 n y₀ r), r5Tid Tile.Construction.Platform.Platform.tileIndex
          Tile.Construction.Seed.Inventory.runtimeLabel
        n y₀ mask words r⟩ : SeedPlacementCode)) =
      M.map (fun c => (⟨posCode c.position, tidOf Tile.Construction.Platform.Platform.tileIndex
                          (M.raw c.position)⟩ :
        SeedPlacementCode)) := by
    have hcomp : (fun c : SeedCell 3 String => (⟨posCode c.position,
        tidOf Tile.Construction.Platform.Platform.tileIndex (M.raw c.position)⟩ :
            SeedPlacementCode)) =
        (fun p => (⟨posCode p, tidOf Tile.Construction.Platform.Platform.tileIndex (M.raw p)⟩ :
                    SeedPlacementCode)) ∘
          SeedCell.position := by
      funext c
      simp only [Function.comp_apply]
    rw [hcomp, ← List.map_map, hpos, List.map_map]
    rfl
  rw [hstep]
  have hraw : M.map (fun c => (⟨posCode c.position,
      tidOf Tile.Construction.Platform.Platform.tileIndex (M.raw c.position)⟩ :
          SeedPlacementCode)) =
      M.map (fun c => (⟨posCode c.position,
        tidOf Tile.Construction.Platform.Platform.tileIndex (some c.tile)⟩ :
            SeedPlacementCode)) := by
    apply List.map_congr_left
    intro c hc
    rw [Manifest.raw_apply_of_mem_of_position_nodup hc hnodup]
  rw [hraw, hM, fullM_eq_keyed, List.map_map]
  rfl

/-! ## 3. Ids through a fixed entry list -/

/-- Every template entry the construction can use. -/
noncomputable def allEntries : List Entry :=
  [seedcE, trunkE, northE, turnE, westE, cornerE, riserE] ++
    (Finset.univ : Finset (Fin 4 → Bool)).toList.map hubE ++
      ([false, true].flatMap fun b => [false, true].flatMap fun f =>
        [false, true].flatMap fun l => branchTemplates b f l)

theorem branch_mem_allEntries {b f l : Bool} {e : Entry} (he : e ∈ branchTemplates b f l) :
    e ∈ allEntries := by
  unfold allEntries
  apply List.mem_append_right
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨b, by cases b <;> simp, f, by cases f <;> simp, l, by cases l <;> simp, he⟩

theorem keyedRel_mem (n : ℕ) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (c : (ℤ × ℤ × ℤ) × Fin 4 × Entry) (hc : c ∈ keyedRel n mask words) :
    c.2.2 ∈ allEntries := by
  have hfix : ∀ e ∈ [seedcE, trunkE, northE, turnE, westE, cornerE, riserE], e ∈ allEntries :=
    fun e he => List.mem_append_left _ (List.mem_append_left _ he)
  have hhub : ∀ m, hubE m ∈ allEntries := fun m =>
    List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨m, Finset.mem_toList.mpr (Finset.mem_univ m), rfl⟩))
  have hpiece : ∀ w, ∀ c ∈ pieceK n w, c.2 ∈ allEntries := by
    intro w c hc
    unfold pieceK laneK resK at hc
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hc
    rcases hc with ((⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩) | ⟨i, _, e, he, rfl⟩
    · unfold northT; split <;> exact hfix _ (by simp)
    · unfold westT; split <;> exact hfix _ (by simp)
    · exact hfix _ (by simp)
    · exact branch_mem_allEntries he
  unfold keyedRel at hc
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hc
  rcases hc with ⟨d, hd, rfl⟩ | ⟨k, _, hk⟩
  · unfold centreK at hd
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hd
    rcases hd with rfl | ⟨j, _, rfl⟩
    · exact hfix _ (by simp)
    · unfold trunkT; split
      · exact hhub mask
      · exact hfix _ (by simp)
  · split at hk
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hk
      exact hpiece _ d hd
    · simp at hk

/-- The id of a keyed cell, read from the fixed list of entries. -/
noncomputable def idLookup (k : Fin 4) (e : Entry) : ℕ :=
  (allEntries.map (idFun k)).getD (allEntries.idxOf e) 0

theorem idLookup_eq (k : Fin 4) {e : Entry} (he : e ∈ allEntries) : idLookup k e = idFun k e := by
  unfold idLookup
  have hlt : allEntries.idxOf e < allEntries.length := List.idxOf_lt_length_iff.mpr he
  rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_idxOf]

/-- The placement with looked-up ids. -/
noncomputable def placementL (n : ℕ) (a b : ℤ) (c : (ℤ × ℤ × ℤ) × Fin 4 × Entry) :
    SeedPlacementCode :=
  ⟨[(placeT n a b (rhoT c.2.1 c.1)).1, (placeT n a b (rhoT c.2.1 c.1)).2.1,
    (placeT n a b (rhoT c.2.1 c.1)).2.2], idLookup c.2.1 c.2.2⟩

/-! ## 4. The singleton native seed from raw data -/

open Tile.Construction.Seed.WordsPrimrec

/-- The first seed entry's coordinates. -/
def headCoords (code : CanonicalTargetCode 2) : List ℤ := (code.seed.headD (⟨[]⟩, 0)).1.coords

/-- **The native seed list, from the code alone.** -/
noncomputable def nativeSeedRaw (code : CanonicalTargetCode 2) : List SeedPlacementCode :=
  (keyedRel code.tiles.length (fun k => maskRaw code k) (fun k => wordsRaw code k)).map
    (placementL code.tiles.length ((headCoords code).getD 0 0) ((headCoords code).getD 1 0))

/-- **The installed native seed is the raw seed.** -/
theorem program_seed_eq_raw (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ)) :
    (Tile.Construction.Platform.Construction.codeData code hcode hseed scalePred
        decoder).program.seed =
      nativeSeedRaw code := by
  rw [Tile.Construction.Platform.Construction.program_eq]
  let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
  have hentry : code.seed.headD (⟨[]⟩, 0) = input.entry := by
    rw [input.seed_eq]; rfl
  show (Tile.Construction.Seed.Seed.program scalePred decoder code.tiles.length input.origin
    (input.mask hcode) (input.words hcode)).seed = _
  rw [seed_eq_keyed scalePred decoder code.tiles.length input.origin _ _
    (input.words_length hcode), mask_eq_raw code hcode hseed, words_eq_raw code hcode hseed]
  unfold nativeSeedRaw headCoords
  rw [hentry]
  apply List.map_congr_left
  intro c hc
  unfold placement placementL
  rw [idLookup_eq _ (keyedRel_mem _ _ _ c hc)]
  rfl

#print axioms fullM_eq_keyed
#print axioms seed_eq_keyed
#print axioms keyedRel_mem
#print axioms program_seed_eq_raw

end Tile.Construction.Native.SeedRaw
