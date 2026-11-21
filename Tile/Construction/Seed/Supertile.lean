/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Encoding.GridLayout
import Tile.Construction.Seed.SupertileGeometry
import Tile.Construction.Platform.Spec
import Tile.Simulation.ProgramData

/-!
# The C7 seed supertile

The paper's seed supertile is one hard-coded macroblock: a special centre
tile, four spokes running out to the four supersides, and, on each superside,
exactly what an output row of that side *would* have written — the Figure 13
marked list of the target seed tile's binding set across that side.  Because
an output row writes one row **outside** its own block
(`Tile.Construction.Encoding.GridLayout.neighbour_superside`), the seed's four written supersides live in
the four blocks adjacent to the seed block; the seed assembly therefore spans
five macroblocks and has to be connected across their boundaries.

## Shape

The occupied cells form a three-dimensional plus sign with a stem:

* the **stem** is the column `(mid, mid, z)` for `z = 0, …, 4`; its bottom cell
  `z = 0` is `Tile.Construction.Encoding.GridLayout.centerCell` and carries the special seed centre tile,
  its top cell `z = 4` is the *hub*, in the strip plane;
* each side's **radial arm** runs, in that side's frame, from depth `mid - 1`
  (adjacent to the hub) out to depth `0`, along the centre column `u = mid`;
* each side's **band** continues one further cell outward — which is already
  the neighbouring block's superside row — and then runs along that row from
  `u = mid` to `u = slotU (entriesPerSide - 1)`, the last superside slot.  At
  the `cp`-aligned slots the band carries the Figure 13 mark tile of the
  corresponding entry; every other band cell is a fixture blocker.

Each of the three families is a straight run of unit steps, each run touches
the next, and all four radial arms touch the hub, so the whole placed set is
grid connected by three one-dimensional inductions.  With
`PlatformSpec.seedFixture_bond` — the one glue hypothesis of the abstract
platform — the same three inductions give *positive-bond* connectivity, hence
`ATAM.IsAssembly` and, by `ATAM.stable_one_of_bindingConnected`,
`ATAM.Stable 1`.  Those are exactly the two semantic clauses of
`Simulation.ProgramData.SeedValid`.

This file is pure seed construction: no decoder, no readers, no compiler.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.Supertile

open Tile.ATAM
open Tile.Geometry
open Tile.Simulation
open Tile.Construction.Encoding.GridLayout
open Tile.Construction.Encoding.TileSetEncoder (Side4)

variable (n : ℕ)

/-! ## 5. The placed tiles -/

section Tiles

open Tile.Construction.Encoding.SideEncoder (Mark)

variable (P : Tile.Construction.Platform.Spec)

/-- Which superside entry, if any, a band cell carries.  Band cell `k` of a
side sits at column `mid + k`; entry `j` of the written superside sits at
column `slotU (entriesPerSide - 1 - j)`, which is `mid + (4 * entriesPerSide -
4 - 8 * j)`. -/
def bandEntry (k : ℕ) : Option (Fin n) :=
  if h : k ≤ 4 * entriesPerSide n - 4 ∧
      (4 * entriesPerSide n - 4 - k) % 8 = 0 ∧
      (4 * entriesPerSide n - 4 - k) / 8 < n then
    some ⟨(4 * entriesPerSide n - 4 - k) / 8, h.2.2⟩
  else none

variable (mk : Side4 → Fin n → Mark) (present : Side4 → Bool)

/-- The Figure 13 mark a placed cell carries: a band cell at a `cp`-aligned
slot carries its superside entry's mark, and nothing else carries data. -/
def markOfCell : SeedCell n → Option Mark
  | .stem _ => none
  | .radial _ _ => none
  | .band s k => (bandEntry n (k : ℕ)).map (mk s)

/-- **The tile the seed places at one of its cells**: the pattern tile of that
cell's own boundary pattern, carrying the cell's Figure 13 mark on the reserved
data face.

This is the ERRATA F5 repair.  The refuted interface put one `spoke` at every
stem and arm cell, so the tile at the top of the stem showed the same upward
glue as the tile below it and the column grew forever; here the tile is indexed
by which of the cell's six faces face another placed cell, so the top of the
stem is blank upward (`patternOf_hub_up`) and there is nothing to extend. -/
def tileOf : SeedCell n → Tile.Construction.Platform.Spec.Tile' P
  | .stem k =>
      if (k : ℕ) = 0 then P.seedCenter
      else P.seedMarkedTile (patternOf n present (.stem k)) none
  | .radial s k =>
      P.seedMarkedTile (patternOf n present (.radial s k)) none
  | .band s k =>
      P.seedMarkedTile (patternOf n present (.band s k))
        (markOfCell n mk (.band s k))

@[simp]
theorem tileOf_centre : tileOf n P mk present (centre n) = P.seedCenter := rfl

theorem tileOf_stem_succ {k : Fin 5} (h : (k : ℕ) ≠ 0) :
    tileOf n P mk present (.stem k)
      = P.seedTemplate (patternOf n present (.stem k)) := by
  rw [tileOf, if_neg h, P.seedMarkedTile_none]

/-- Away from the centre the seed places a pattern tile with its payload. -/
theorem tileOf_eq_marked {c : SeedCell n} (hc : c ≠ centre n) :
    tileOf n P mk present c
      = P.seedMarkedTile (patternOf n present c) (markOfCell n mk c) := by
  cases c with
  | stem k =>
      have hk : (k : ℕ) ≠ 0 := fun h => hc (congrArg _ (Fin.ext h))
      rw [tileOf, if_neg hk]
      rfl
  | radial s k => rfl
  | band s k => rfl

theorem tileOf_mem (c : SeedCell n) :
    tileOf n P mk present c ∈ P.platform.tileSet := by
  cases c with
  | stem k =>
      by_cases h : (k : ℕ) = 0
      · rw [tileOf, if_pos h]; exact P.seedCenter_mem
      · rw [tileOf, if_neg h]; exact P.seedMarkedTile_mem _ _
  | radial s k => exact P.seedMarkedTile_mem _ _
  | band s k => exact P.seedMarkedTile_mem _ _

/-- **Two placed cells that name each other internal are positively bonded.**
The payload rides on a reserved face and changes no bond
(`PlatformSpec.seedMarkedTile_bond_eq`), so this is the pattern tiles' own
`PlatformSpec.seedTemplate_bond` and nothing else. -/
theorem tileOf_bond {c d : SeedCell n} (hc0 : c ≠ centre n) (hd0 : d ≠ centre n)
    (e : Direction 3)
    (hc : patternOf n present c e = 1)
    (hd : patternOf n present d e.opposite = 1) :
    0 < bondStrength P.law (tileOf n P mk present c)
      (tileOf n P mk present d) e := by
  rw [tileOf_eq_marked n P mk present hc0, tileOf_eq_marked n P mk present hd0,
    P.seedMarkedTile_bond_eq]
  exact P.seedTemplate_bond hc hd

/-- **The centre bonds to the cell above it.**  The one place the platform's
own `seedCenter` meets a pattern tile, from `PlatformSpec.seedCenter_up`. -/
theorem tileOf_bond_centre {d : SeedCell n} (hd0 : d ≠ centre n)
    (hd : patternOf n present d (⟨2, .negative⟩ : Direction 3) = 1)
    (hm : markOfCell n mk d = none) :
    0 < bondStrength P.law (tileOf n P mk present (centre n))
      (tileOf n P mk present d) (⟨2, .positive⟩ : Direction 3) := by
  have key : tileOf n P mk present d
      = P.seedTemplate (patternOf n present d) := by
    rw [tileOf_eq_marked n P mk present hd0, hm, P.seedMarkedTile_none]
  rw [tileOf_centre, key]
  exact P.seedCenter_bond hd

/-- **A face the pattern calls blank really is blank on the placed tile.**  The
reserved data face is excluded because the payload rides there. -/
theorem tileOf_face_of_zero {c : SeedCell n} (hc0 : c ≠ centre n)
    {e : Direction 3} (hup : e ≠ Tile.Construction.Platform.Spec.seedUp)
    (h0 : patternOf n present c e = 0) :
    tileOf n P mk present c e = none := by
  rw [tileOf_eq_marked n P mk present hc0, P.seedMarkedTile_off_up _ _ hup,
    P.seedTemplate_none h0]

/-- **Every face of a placed cell that points at an empty cell is blank**,
except the reserved data face, which no stocked tile answers
(`PlatformSpec.seedMarkedTile_up_bond_zero`).  This is exactly the statement
the refuted `SeedBondSpec` clauses make false. -/
theorem tileOf_face_none {c : SeedCell n} (hc0 : c ≠ centre n)
    (hc : sidePresent n present c = true)
    {e : Direction 3} (hup : e ≠ Tile.Construction.Platform.Spec.seedUp)
    (hempty : ∀ d : SeedCell n, sidePresent n present d = true →
      seedPos n d ≠ Position.translate e.step (seedPos n c)) :
    tileOf n P mk present c e = none := by
  have h1 : patternOf n present c e ≠ 1 := by
    intro hh
    obtain ⟨d, hd, hpos⟩ := patternOf_neighbour n hc hh
    exact hempty d hd hpos
  have h2 := patternOf_ne_two n present c e
  have h0 : patternOf n present c e = 0 := by
    revert h1 h2
    generalize patternOf n present c e = v
    revert v
    decide
  exact tileOf_face_of_zero n P mk present hc0 hup h0

/-! ## 6. The serialized seed placements -/

/-- One runtime placement of the seed supertile. -/
def placement (c : SeedCell n) : SeedPlacementCode where
  coords := [seedPos n c 0, seedPos n c 1, seedPos n c 2]
  tileId := (P.index.idOf (tileOf n P mk present c) (tileOf_mem n P mk present c) : ℕ)

/-- **The compiler's seed placement list**, for the sides actually written. -/
def seedPlacements : List SeedPlacementCode :=
  (cellList n present).map (placement n P mk present)

@[simp]
theorem placement_position (c : SeedCell n) :
    (placement n P mk present c).position 3 = seedPos n c := by
  funext i
  fin_cases i <;> rfl

@[simp]
theorem placement_coords_length (c : SeedCell n) :
    (placement n P mk present c).coords.length = 3 := rfl

theorem placement_tileId_lt (c : SeedCell n) :
    (placement n P mk present c).tileId < P.index.tileCount :=
  (P.index.idOf (tileOf n P mk present c) (tileOf_mem n P mk present c)).isLt

@[simp]
theorem decodeTileId_placement (c : SeedCell n) :
    P.index.decodeTileId (placement n P mk present c).tileId = tileOf n P mk present c := by
  rw [P.index.decodeTileId_of_lt (placement_tileId_lt n P mk present c)]
  have h : (⟨(placement n P mk present c).tileId, placement_tileId_lt n P mk present c⟩ :
      Fin P.index.tileCount)
      = P.index.idOf (tileOf n P mk present c) (tileOf_mem n P mk present c) := rfl
  rw [h, PlatformTileIndex.tileOf_idOf]

/-- The serialized placements occupy pairwise distinct cells. -/
theorem seedPlacements_nodup :
    ((seedPlacements n P mk present).map fun e => e.position 3).Nodup := by
  have hmap : ((seedPlacements n P mk present).map fun e => e.position 3)
      = (cellList n present).map (seedPos n) := by
    simp only [seedPlacements, List.map_map]
    exact List.map_congr_left fun c _ => placement_position n P mk present c
  rw [hmap]
  exact (cellList_nodup n present).map (seedPos_injective n)

/-! ## 7. The decoded raw seed -/

/-- The raw simulator assembly the compiler's seed placements decode to. -/
def rawSeed : RawAssembly 3 (GluePort P.Label) :=
  (ProgramData.mk 0 (seedPlacements n P mk present) []).decodeSeed P.index

/-- Every placed cell is occupied by its intended tile. -/
theorem rawSeed_apply {c : SeedCell n}
    (hc : sidePresent n present c = true) :
    rawSeed n P mk present (seedPos n c) = some (tileOf n P mk present c) := by
  have hmem : placement n P mk present c ∈ seedPlacements n P mk present :=
    List.mem_map_of_mem ((mem_cellList_iff n present c).mpr hc)
  have hnodup :
      (((ProgramData.mk 0 (seedPlacements n P mk present) []).seed).map
        fun e => e.position 3).Nodup := seedPlacements_nodup n P mk present
  have h := ProgramData.decodeSeed_eq_of_mem_of_nodup (d := 3)
    (program := ProgramData.mk 0 (seedPlacements n P mk present) [])
    (index := P.index) hmem hnodup
  rw [placement_position, decodeTileId_placement] at h
  exact h

/-- Only placed cells are occupied. -/
theorem rawSeed_eq_none {p : Position 3}
    (h : ∀ c : SeedCell n, sidePresent n present c = true → seedPos n c ≠ p) :
    rawSeed n P mk present p = none := by
  by_contra hne
  rcases hp : rawSeed n P mk present p with _ | tile
  · exact hne hp
  · rcases ProgramData.decodeSeed_eq_some (d := 3)
      (program := ProgramData.mk 0 (seedPlacements n P mk present) [])
      (index := P.index) hp with ⟨entry, hmem, hpos, -⟩
    simp only [seedPlacements, List.mem_map] at hmem
    obtain ⟨c, hc, rfl⟩ := hmem
    exact h c ((mem_cellList_iff n present c).mp hc)
      (by rw [← placement_position n P mk present c]; exact hpos)

theorem rawSeed_mem_support {c : SeedCell n}
    (hc : sidePresent n present c = true) :
    seedPos n c ∈ (rawSeed n P mk present).support := by
  simp only [Configuration.support, Set.mem_setOf_eq, rawSeed_apply n P mk present hc]
  exact Option.some_ne_none _

theorem rawSeed_support_eq :
    (rawSeed n P mk present).support
      = {p | ∃ c : SeedCell n, sidePresent n present c = true ∧
          seedPos n c = p} := by
  ext p
  constructor
  · intro hp
    by_contra hnot
    exact hp (rawSeed_eq_none n P mk present fun c hc hpc => hnot ⟨c, hc, hpc⟩)
  · rintro ⟨c, hc, rfl⟩
    exact rawSeed_mem_support n P mk present hc

end Tiles

/-! ## 8. Positive-bond connectivity, assembly, and stability -/

section Connectivity

open Tile.Construction.Encoding.SideEncoder (Mark)

variable (P : Tile.Construction.Platform.Spec) (mk : Side4 → Fin n → Mark)
  (present : Side4 → Bool)

/-- Two placed cells one unit step apart carry a positive bond, given that the
tiles placed there bond across that face.  The bond comes from the cells' own
boundary patterns (`tileOf_bond`); no clause of the record is consulted. -/
theorem bonded_of_step {c d : SeedCell n} (e : Direction 3)
    (hstep : seedPos n d = Position.translate e.step (seedPos n c))
    (hc : sidePresent n present c = true)
    (hd : sidePresent n present d = true)
    (hb : 0 < bondStrength P.law (tileOf n P mk present c)
      (tileOf n P mk present d) e) :
    Bonded P.platform.glue.interactionLaw (rawSeed n P mk present)
      (seedPos n c) (seedPos n d) := by
  refine ⟨⟨seedPos n c, e⟩, rfl, hstep.symm, ?_⟩
  change 0 < faceStrength P.platform.glue.interactionLaw
    (rawSeed n P mk present) ⟨seedPos n c, e⟩
  have hcell : rawSeed n P mk present (Face.cell ⟨seedPos n c, e⟩)
      = some (tileOf n P mk present c) := rawSeed_apply n P mk present hc
  have hnbr : rawSeed n P mk present (Face.neighbor ⟨seedPos n c, e⟩)
      = some (tileOf n P mk present d) := by
    change rawSeed n P mk present
      (Position.translate e.step (seedPos n c)) = _
    rw [← hstep]
    exact rawSeed_apply n P mk present hd
  rw [faceStrength, hcell, hnbr]
  exact hb

/-- The support-restricted positive-bond edge relation of the decoded seed. -/
def Edge : Position 3 → Position 3 → Prop :=
  Geometry.RestrictedEdge
    (Bonded P.platform.glue.interactionLaw (rawSeed n P mk present))
    (rawSeed n P mk present).support

theorem edge_symm {x y : Position 3} (h : Edge n P mk present x y) :
    Edge n P mk present y x := ⟨h.2.1, h.1, h.2.2.symm⟩

theorem edge_of_step {c d : SeedCell n} (e : Direction 3)
    (hstep : seedPos n d = Position.translate e.step (seedPos n c))
    (hc : sidePresent n present c = true)
    (hd : sidePresent n present d = true)
    (hb : 0 < bondStrength P.law (tileOf n P mk present c)
      (tileOf n P mk present d) e) :
    Edge n P mk present (seedPos n c) (seedPos n d) :=
  ⟨rawSeed_mem_support n P mk present hc,
    rawSeed_mem_support n P mk present hd,
    bonded_of_step n P mk present e hstep hc hd hb⟩

/-- The workhorse: an edge between two placed cells that name each other
internal.  Every edge of the seed below is an instance of it. -/
theorem edge_of_pattern {c d : SeedCell n} (hc0 : c ≠ centre n)
    (hd0 : d ≠ centre n) (e : Direction 3)
    (hstep : seedPos n d = Position.translate e.step (seedPos n c))
    (hc : sidePresent n present c = true)
    (hd : sidePresent n present d = true)
    (hpc : patternOf n present c e = 1)
    (hpd : patternOf n present d e.opposite = 1) :
    Edge n P mk present (seedPos n c) (seedPos n d) :=
  edge_of_step n P mk present e hstep hc hd
    (tileOf_bond n P mk present hc0 hd0 e hpc hpd)

/-- The base edge of the stem: the platform's centre tile to the cell above. -/
theorem edge_of_centre {d : SeedCell n} (hd0 : d ≠ centre n)
    (hstep : seedPos n d
      = Position.translate (⟨2, .positive⟩ : Direction 3).step
          (seedPos n (centre n)))
    (hd : sidePresent n present d = true)
    (hpd : patternOf n present d (⟨2, .negative⟩ : Direction 3) = 1)
    (hm : markOfCell n mk d = none) :
    Edge n P mk present (seedPos n (centre n)) (seedPos n d) :=
  edge_of_step n P mk present _ hstep rfl hd
    (tileOf_bond_centre n P mk present hd0 hpd hm)

/-- One step up the stem, whether or not it starts at the centre. -/
theorem stem_edge {k k' : Fin 5} (h : (k' : ℕ) = (k : ℕ) + 1) :
    Edge n P mk present (seedPos n (.stem k)) (seedPos n (.stem k')) := by
  have hk'lt := k'.isLt
  have hk' : (k' : ℕ) ≠ 0 := by omega
  have hd0 : (SeedCell.stem k' : SeedCell n) ≠ centre n := stem_ne_centre n hk'
  have hstep := stem_step n k k' h
  by_cases hk : (k : ℕ) = 0
  · have hc : (SeedCell.stem k : SeedCell n) = centre n :=
      congrArg _ (Fin.ext hk)
    rw [hc] at hstep ⊢
    exact edge_of_centre n P mk present hd0 hstep rfl
      (patternOf_stem_down n present hk') rfl
  · exact edge_of_pattern n P mk present (stem_ne_centre n hk) hd0 _ hstep
      rfl rfl (patternOf_stem_up n present (by omega))
      (patternOf_stem_down n present hk')

/-- Reachability inside the seed's positive-bond graph. -/
abbrev Reach (x y : Position 3) : Prop :=
  Relation.ReflTransGen (Edge n P mk present) x y

/-- Every stem cell reaches the hub, walking up the centre column. -/
theorem stem_reach : ∀ (j : ℕ) (h : j < 5),
    Reach n P mk present (seedPos n (.stem ⟨4 - j, by omega⟩))
      (seedPos n (hub n)) := by
  intro j
  induction j with
  | zero => intro _; exact Relation.ReflTransGen.refl
  | succ j ih =>
      intro h
      have hstep : ((⟨4 - j, by omega⟩ : Fin 5) : ℕ)
          = ((⟨4 - (j + 1), by omega⟩ : Fin 5) : ℕ) + 1 := by
        change 4 - j = 4 - (j + 1) + 1
        omega
      exact Relation.ReflTransGen.head
        (stem_edge n P mk present hstep)
        (ih (by omega))

/-- Every radial-arm cell of a written side reaches the hub. -/
theorem radial_reach (s : Side4) (hs : present s = true) :
    ∀ (j : ℕ) (h : j < midNat n),
      Reach n P mk present
        (seedPos n (.radial s ⟨midNat n - 1 - j, by omega⟩))
        (seedPos n (hub n)) := by
  have hpos := midNat_pos n
  intro j
  induction j with
  | zero =>
      intro _
      exact Relation.ReflTransGen.single
        (edge_of_pattern n P mk present (radial_ne_centre n s _)
          (hub_ne_centre n) _
          (radial_hub_step n s ⟨midNat n - 1 - 0, by omega⟩
            (by change midNat n - 1 - 0 + 1 = midNat n; omega))
          hs rfl
          (patternOf_radial_arm n present s _)
          (by rw [armDir_opposite]; exact patternOf_hub n present hs))
  | succ j ih =>
      intro h
      have hstep : ((⟨midNat n - 1 - j, by omega⟩ : Fin (midNat n)) : ℕ)
          = ((⟨midNat n - 1 - (j + 1), by omega⟩ : Fin (midNat n)) : ℕ)
            + 1 := by
        change midNat n - 1 - j = midNat n - 1 - (j + 1) + 1
        omega
      exact Relation.ReflTransGen.head
        (edge_of_pattern n P mk present (radial_ne_centre n s _)
          (radial_ne_centre n s _) _
          (radial_step n s ⟨midNat n - 1 - (j + 1), by omega⟩
            ⟨midNat n - 1 - j, by omega⟩ hstep)
          hs hs
          (patternOf_radial_arm n present s _)
          (by
            rw [armDir_opposite]
            refine patternOf_radial_junction n present ?_
            rintro ⟨h0, -⟩
            change midNat n - 1 - j = 0 at h0
            omega))
        (ih (by omega))

/-- Every band cell of a written side reaches its arm. -/
theorem band_reach (s : Side4) (hs : present s = true) :
    ∀ (j : ℕ) (h : j < bandLen n),
      Reach n P mk present (seedPos n (.band s ⟨j, h⟩))
        (seedPos n (.radial s ⟨0, midNat_pos n⟩)) := by
  intro j
  induction j with
  | zero =>
      intro h
      exact Relation.ReflTransGen.single
        (edge_symm n P mk present
          (edge_of_pattern n P mk present (radial_ne_centre n s _)
            (band_ne_centre n s _) _
            (junction_step n s ⟨0, midNat_pos n⟩ ⟨0, h⟩ rfl rfl) hs hs
            (patternOf_radial_junction n present (by rintro ⟨-, hb⟩; omega))
            (by
              rw [junctionDir_opposite]
              exact patternOf_band_junction n present rfl)))
  | succ j ih =>
      intro h
      have hstep : ((⟨j + 1, h⟩ : Fin (bandLen n)) : ℕ)
          = ((⟨j, by omega⟩ : Fin (bandLen n)) : ℕ) + 1 := rfl
      exact Relation.ReflTransGen.head
        (edge_symm n P mk present
          (edge_of_pattern n P mk present (band_ne_centre n s _)
            (band_ne_centre n s _) _
            (band_step n s ⟨j, by omega⟩ ⟨j + 1, h⟩ hstep) hs hs
            (patternOf_band_next n present (by change j + 1 ≠ bandLen n; omega))
            (patternOf_band_prev n present (by change j + 1 ≠ 0; omega))))
        (ih (by omega))

/-- **Every placed cell reaches the hub through positive bonds.** -/
theorem reach_hub {c : SeedCell n} (hc : sidePresent n present c = true) :
    Reach n P mk present (seedPos n c) (seedPos n (hub n)) := by
  cases c with
  | stem k =>
      have h := stem_reach n P mk present (4 - (k : ℕ)) (by omega)
      have hk : (⟨4 - (4 - (k : ℕ)), by omega⟩ : Fin 5) = k :=
        Fin.ext (by change 4 - (4 - (k : ℕ)) = (k : ℕ); have := k.isLt; omega)
      rwa [hk] at h
  | radial s k =>
      have hlt := k.isLt
      have hs : present s = true := hc
      have h := radial_reach n P mk present s hs (midNat n - 1 - (k : ℕ))
        (by omega)
      have hk : (⟨midNat n - 1 - (midNat n - 1 - (k : ℕ)), by omega⟩ :
          Fin (midNat n)) = k :=
        Fin.ext (by
          change midNat n - 1 - (midNat n - 1 - (k : ℕ)) = (k : ℕ)
          omega)
      rwa [hk] at h
  | band s k =>
      have hlt := k.isLt
      have hs : present s = true := hc
      have hb := band_reach n P mk present s hs (k : ℕ) hlt
      have hk : (⟨(k : ℕ), hlt⟩ : Fin (bandLen n)) = k := Fin.ext rfl
      rw [hk] at hb
      refine hb.trans ?_
      have h := radial_reach n P mk present s hs (midNat n - 1)
        (by have := midNat_pos n; omega)
      have hk' : (⟨midNat n - 1 - (midNat n - 1), by
          have := midNat_pos n; omega⟩ : Fin (midNat n))
          = ⟨0, midNat_pos n⟩ :=
        Fin.ext (by change midNat n - 1 - (midNat n - 1) = 0; omega)
      rwa [hk'] at h

/-- **The decoded seed is positive-bond connected.** -/
theorem rawSeed_bindingConnected :
    BindingConnected P.platform.glue.interactionLaw
      (rawSeed n P mk present) := by
  intro x hx y hy
  rw [rawSeed_support_eq] at hx hy
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  refine (reach_hub n P mk present hc).trans ?_
  exact Geometry.reflTransGen_symm_of_symm
    (fun _ _ h => edge_symm n P mk present h) (reach_hub n P mk present hd)

/-- The decoded seed is a nonempty grid-connected assembly. -/
theorem rawSeed_isAssembly : IsAssembly (rawSeed n P mk present) := by
  refine ⟨⟨seedPos n (centre n),
    rawSeed_mem_support n P mk present (c := centre n) rfl⟩, ?_⟩
  intro x hx y hy
  refine Relation.ReflTransGen.mono ?_ x y
    (rawSeed_bindingConnected n P mk present hx hy)
  intro a b hab
  exact ⟨hab.1, hab.2.1, hab.2.2.adjacent⟩

/-- The decoded seed is stable at temperature one. -/
theorem rawSeed_stable :
    Stable 1 P.platform.glue.interactionLaw (rawSeed n P mk present) :=
  stable_one_of_bindingConnected (rawSeed_bindingConnected n P mk present)

/-! ## 9. Seed validity -/

/-- **`SeedValid` for every program carrying the compiler's seed list.** -/
theorem seedValid {program : ProgramData}
    (hseed : program.seed = seedPlacements n P mk present) :
    program.SeedValid P.index 1 := by
  have hdecode : program.decodeSeed P.index = rawSeed n P mk present :=
    ProgramData.decodeSeed_eq_of_seed_eq (d := 3) P.index (second :=
      ProgramData.mk 0 (seedPlacements n P mk present) []) hseed
  refine
    { coords_length := ?_
      tileId_lt := ?_
      positions_nodup := ?_
      isAssembly := ?_
      stable := ?_ }
  · intro entry hmem
    rw [hseed] at hmem
    simp only [seedPlacements, List.mem_map] at hmem
    obtain ⟨c, -, rfl⟩ := hmem
    exact placement_coords_length n P mk present c
  · intro entry hmem
    rw [hseed] at hmem
    simp only [seedPlacements, List.mem_map] at hmem
    obtain ⟨c, -, rfl⟩ := hmem
    exact placement_tileId_lt n P mk present c
  · rw [hseed]
    exact seedPlacements_nodup n P mk present
  · rw [hdecode]
    exact rawSeed_isAssembly n P mk present
  · rw [hdecode]
    exact rawSeed_stable n P mk present

end Connectivity

/-! ## 10. The seed writes exactly the output supersides of the written sides -/

section Superside

open Tile.Construction.Encoding.SideEncoder (Mark)

variable (P : Tile.Construction.Platform.Spec) (mk : Side4 → Fin n → Mark)
  (present : Side4 → Bool)

theorem five_mul_le_entriesPerSide (hn : 0 < n) : 5 * n ≤ entriesPerSide n := by
  have h1 : 4 * n ≤ encFields n := by
    simp only [encFields]
    omega
  have h2 : n * (4 * n) ≤ n * encFields n := Nat.mul_le_mul_left n h1
  have h3 : 1 * (4 * n) ≤ n * (4 * n) := Nat.mul_le_mul_right _ hn
  simp only [one_mul] at h3
  simp only [entriesPerSide]
  omega

/-- The band offset carrying superside entry `j`. -/
def entryOffset (j : Fin n) : ℕ := 4 * entriesPerSide n - 4 - 8 * (j : ℕ)

theorem eight_mul_le (hn : 0 < n) (j : Fin n) :
    8 * (j : ℕ) ≤ 4 * entriesPerSide n - 4 := by
  have h5 := five_mul_le_entriesPerSide n hn
  have hj := j.isLt
  omega

theorem entryOffset_lt (hn : 0 < n) (j : Fin n) :
    entryOffset n j < bandLen n := by
  have h8 := eight_mul_le n hn j
  have h5 := five_mul_le_entriesPerSide n hn
  have hj := j.isLt
  simp only [entryOffset, bandLen]
  omega

theorem bandEntry_entryOffset (hn : 0 < n) (j : Fin n) :
    bandEntry n (entryOffset n j) = some j := by
  have hle := eight_mul_le n hn j
  have hsub : 4 * entriesPerSide n - 4 - entryOffset n j = 8 * (j : ℕ) := by
    simp only [entryOffset]
    omega
  have hlt : entryOffset n j ≤ 4 * entriesPerSide n - 4 := by
    simp only [entryOffset]
    omega
  have hmod : (4 * entriesPerSide n - 4 - entryOffset n j) % 8 = 0 := by
    rw [hsub]
    omega
  have hdiv : (4 * entriesPerSide n - 4 - entryOffset n j) / 8 = (j : ℕ) := by
    rw [hsub]
    omega
  have hj : (4 * entriesPerSide n - 4 - entryOffset n j) / 8 < n := by
    rw [hdiv]
    exact j.isLt
  have hcond : entryOffset n j ≤ 4 * entriesPerSide n - 4 ∧
      (4 * entriesPerSide n - 4 - entryOffset n j) % 8 = 0 ∧
      (4 * entriesPerSide n - 4 - entryOffset n j) / 8 < n := ⟨hlt, hmod, hj⟩
  rw [bandEntry, dif_pos hcond]
  refine congrArg some (Fin.ext ?_)
  change (4 * entriesPerSide n - 4 - entryOffset n j) / 8 = (j : ℕ)
  exact hdiv

/-- The band cell carrying entry `j` sits exactly at that entry's output cell:
one row outside the seed block, in the neighbour's superside word. -/
theorem seedPos_entry (hn : 0 < n) (s : Side4) (j : Fin n) :
    seedPos n (.band s ⟨entryOffset n j, entryOffset_lt n hn j⟩)
      = outCell n s j := by
  have hle := eight_mul_le n hn j
  have h5 := five_mul_le_entriesPerSide n hn
  have hjlt := j.isLt
  have hcast : ((entryOffset n j : ℕ) : ℤ)
      = 4 * (entriesPerSide n : ℤ) - 4 - 8 * ((j : ℕ) : ℤ) := by
    simp only [entryOffset]
    omega
  rw [seedPos_band, outCell]
  congr 1
  rw [hcast]
  simp only [mid, slotU, cp, gap, sideCols, margin]
  push_cast
  ring

/-- **The seed places the Figure 13 mark tile of entry `j` of a written side
`s` exactly at the cell an output row of that side would have written**, which
by `Tile.Construction.Encoding.GridLayout.neighbour_superside` is entry `j` of the facing superside word
of the neighbouring supertile. -/
theorem rawSeed_outCell (hn : 0 < n) (s : Side4) (hs : present s = true)
    (j : Fin n) :
    rawSeed n P mk present (outCell n s j)
      = some (tileOf n P mk present
          (.band s ⟨entryOffset n j, entryOffset_lt n hn j⟩)) := by
  rw [← seedPos_entry n hn s j,
    rawSeed_apply n P mk present (c := .band s
      ⟨entryOffset n j, entryOffset_lt n hn j⟩) hs]

/-- A side that is not written carries no seed tile at its output cells. -/
theorem rawSeed_outCell_absent (hn : 0 < n) (s : Side4)
    (hs : present s = false) (j : Fin n) :
    rawSeed n P mk present (outCell n s j) = none := by
  rw [← seedPos_entry n hn s j]
  refine rawSeed_eq_none n P mk present fun c hc hpc => ?_
  have heq := seedPos_injective n hpc
  subst heq
  have hp : present s = true := hc
  rw [hs] at hp
  exact absurd hp (by simp)

end Superside

/-! ## 11. Axiom audit -/

section Audit

#print axioms seedPos_injective
#print axioms fullCellList_nodup
#print axioms cellList_nodup
#print axioms seedPlacements_nodup
#print axioms rawSeed_bindingConnected
#print axioms rawSeed_isAssembly
#print axioms rawSeed_stable
#print axioms seedValid
#print axioms rawSeed_outCell
#print axioms rawSeed_outCell_absent

end Audit

end Tile.Construction.Seed.Supertile
