/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Seed.SupertileGeometry

/-!
# The seed's occupied sites, its declared ports, and the boundary pattern

Three pieces of pure geometry, none of which mentions a tile family:

* `a60_sites`, the lattice points the seed supertile occupies, and the two
  facts about it that every later argument uses -- membership is exactly "some
  present cell sits here", and every site has height at most four;
* `a61_Ports`, the caller's finite list of faces at which the seed hands off,
  with the two well-formedness conditions (the source is occupied, the target
  is not) and the targets those faces point at;
* `a62_mask`, the boundary pattern of a site: on each face, `1` if another
  occupied site is there, `2` if the caller declared a port, `0` otherwise --
  and `a62_region`, the sites together with the port targets.

These used to be spread across `RepairedSeedFixture`, `OpenSeedFrontier` and
`ContainedGrowth`, all of which sit downstream of the section 4 compiler.  That
was the wrong side of the edge for the F5 repair: the compiler's own seed has
to be placed by boundary pattern, so the compiler has to be able to name the
pattern.  They move here, keeping their names and namespaces, so every existing
reference is unchanged and nothing is duplicated.

The boundary pattern is the whole repair in one definition.  The refuted
interface gives every stem and arm cell the same `spoke` tile, so the tile at
the top of the column shows the same upward glue as the tile below it and the
column extends forever.  A cell placed by `a62_mask` shows an upward glue only
when `a62_mask` says a site is up there, so the top of the column is blank and
there is nothing to extend.
-/

set_option autoImplicit false

open Tile.ATAM Tile.Geometry
open Tile.Construction.Encoding.TileSetEncoder (Side4)

namespace Tile.Construction.Seed.RepairedSeedFixture

noncomputable section

variable (n : Nat) (present : Side4 → Bool)

/-- Exactly the existing seed geometry, without referring to old tile identities. -/
def a60_sites : Finset (Position 3) :=
  ((Tile.Construction.Seed.Supertile.cellList n present).map
      (Tile.Construction.Seed.Supertile.seedPos n)).toFinset

theorem a60_mem_sites (p : Position 3) : p ∈ a60_sites n present ↔
    ∃ c : Tile.Construction.Seed.Supertile.SeedCell n,
        Tile.Construction.Seed.Supertile.sidePresent n present c = true ∧
      Tile.Construction.Seed.Supertile.seedPos n c = p := by
  simp only [a60_sites, List.mem_toFinset, List.mem_map,
      Tile.Construction.Seed.Supertile.mem_cellList_iff]

theorem a60_sites_height (p : Position 3) (hp : p ∈ a60_sites n present) : p 2 ≤ 4 := by
  obtain ⟨c, _, rfl⟩ := (a60_mem_sites n present p).mp hp
  cases c with
  | stem k => change (k.val : Int) ≤ 4; have := k.isLt; omega
  | radial s k => cases s <;> change (4 : Int) ≤ 4 <;> omega
  | band s k => cases s <;> change (4 : Int) ≤ 4 <;> omega

end

end Tile.Construction.Seed.RepairedSeedFixture

namespace Tile.Construction.Seed.OpenSeedFrontier

open Tile.Construction.Seed.RepairedSeedFixture

noncomputable section

/-- The position a caller-supplied output face points into. -/
def a61_target (f : Position 3 × Direction 3) : Position 3 := Position.translate f.2.step f.1

/-- Finite data plus ordinary geometric well-formedness. No census or
frontier theorem is assumed in this record. -/
structure a61_Ports (n : Nat) (present : Side4 → Bool) where
  faces : Finset (Position 3 × Direction 3)
  source_occupied : ∀ f ∈ faces, f.1 ∈ a60_sites n present
  target_empty : ∀ f ∈ faces, a61_target f ∉ a60_sites n present

variable (n : Nat) (present : Side4 → Bool) (ports : a61_Ports n present)

/-- The designated frontier is the image of data supplied by the caller. -/
def a61_targets : Finset (Position 3) := ports.faces.image a61_target

end

end Tile.Construction.Seed.OpenSeedFrontier

namespace Tile.Construction.Seed.ContainedGrowth

open Tile.Construction.Seed.RepairedSeedFixture
open Tile.Construction.Seed.OpenSeedFrontier

noncomputable section

variable (n : Nat) (present : Side4 → Bool) (ports : a61_Ports n present)

/-- **The boundary pattern of a site.**  Per face: internal when another
occupied site is across it, an open socket when the caller declared a port
there, blank otherwise.  A terminal cell is blank on its outward faces by
construction, which is exactly what the refuted interface could not express. -/
def a62_mask (p : Position 3) (e : Direction 3) : Fin 3 :=
  if Position.translate e.step p ∈ a60_sites n present then 1
  else if (p,e) ∈ ports.faces then 2 else 0

/-- The sites, together with the cells the declared ports point at. -/
def a62_region : Set (Position 3) :=
  (a60_sites n present : Set _) ∪ (a61_targets n present ports : Set _)

end

end Tile.Construction.Seed.ContainedGrowth
