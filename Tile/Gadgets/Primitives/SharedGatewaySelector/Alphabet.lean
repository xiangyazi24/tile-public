/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Checker.Reflection
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases

/-!
# The shared-gateway selector: alphabet, inventory, and system

A three-dimensional temperature-one primitive whose two branches compete for
**one** lattice cell. It is the smallest gadget that exercises the
conflict-classification interface of `Tile/Gadgets/Contract.lean`
non-vacuously: in the declared start state two *different* tile types are
simultaneously legal at the *same* position, and whichever is placed first
excludes the other forever by ordinary vacancy and monotonicity.

**Certified reimplementation, not a transcription**, per the labelling rule of
`UNDERSTANDING.md`.
The source describes a selector / center-mutex idea in Section 4 but fixes no
tile table and no coordinates, so nothing here formalises a construction the
paper supplied. This is a bounded M7 component: it is not the parametric
supertile and it is not Theorem 1.3.

## Why the competition is real

The hub exposes the gateway glue `G` on exactly one face, its `+x` face, and
**both** selector tiles carry `G` on their `-x` face. A tile bonding through
its `-x` face to a producer of `G` can therefore sit at exactly one cell — the
cell immediately east of the hub — so the two selectors do not merely coexist
in the inventory, they contend for a single position.

Nothing keeps them apart. There is no environment fact at the gateway, no
blocker, and no mode: the nondeterminism is intrinsic to the tile system rather
than supplied by an immutable environment. That is the difference between this
primitive and the bit reader, whose branch choice is decided by an environment
mode before the run starts.

## Why the loser can never appear

`System.CanAttach` requires `Configuration.Vacant`, and no aTAM step ever
empties a cell. Once one selector occupies the gateway the other fails the
vacancy clause at that cell, and it fails it at every later state of every
run. The exclusion is therefore a consequence of the assembly semantics, not a
mutex predicate added to the model.

## The six tiles

Two of them are the seed pair — a `hub` carrying the gateway glue and an
`entrance` in the collar west of it — two are the competing selectors, and two
are the branch outputs.

The entrance is a genuinely occupied collar cell rather than a label on the
hub. Every face of a core cell has its far side inside the owned region, so a
port declared at a core cell could never be outward and the port audit would be
vacuous. With the entrance at `(-1,0,0)` its `-x` face crosses into
`(-2,0,0)`, which the gadget does not own.

Glue matching is by equal label on both sides
(`bond (some a) (some b) = if a = b then strength a else 0`), and every glue
here has strength `1` at temperature `1`, so one matching face suffices.
-/

namespace Tile
namespace Gadgets
namespace SharedGatewaySelector

open Tile.ATAM

/-! ## 1. Glues -/

/-- The seven glue identities of the selector.

`G` is the shared gateway glue: it is what makes the two selector tiles
competitors rather than independent branches. -/
inductive Glue
  | G    -- hub ↔ either selector, at the shared gateway
  | B0   -- selector₀ ↔ branch-0 output
  | B1   -- selector₁ ↔ branch-1 output
  | O0   -- the branch-0 output glue, exposed outward
  | O1   -- the branch-1 output glue, exposed outward
  | E    -- hub ↔ entrance
  | OE   -- the entrance glue, exposed outward
  deriving DecidableEq, Repr

/-- Explicit finite enumeration for Lean 4.33's restricted transparency when
the enum deriver builds its carrier through a list-to-multiset coercion. -/
instance : Fintype Glue where
  elems := {.G, .B0, .B1, .O0, .O1, .E, .OE}
  complete g := by cases g <;> simp

/-- Every glue has strength one; the system runs at temperature one. -/
def gluePhysics : GluePhysics Glue where
  strength := fun _ => 1

/-! ## 2. The six oriented unit directions of `ℤ³` -/

/-- `+x`. -/ def xp : Geometry.Direction 3 := ⟨0, .positive⟩
/-- `-x`. -/ def xm : Geometry.Direction 3 := ⟨0, .negative⟩
/-- `+y`. -/ def yp : Geometry.Direction 3 := ⟨1, .positive⟩
/-- `-y`. -/ def ym : Geometry.Direction 3 := ⟨1, .negative⟩
/-- `+z`. -/ def zp : Geometry.Direction 3 := ⟨2, .positive⟩
/-- `-z`. -/ def zm : Geometry.Direction 3 := ⟨2, .negative⟩

/-- All six directions, as data, so that no argument below can silently reason
about four faces in a three-dimensional lattice. -/
def allDirections : Finset (Geometry.Direction 3) := Finset.univ

theorem card_allDirections : allDirections.card = 6 := by decide

/-! ## 3. The six tiles

Each tile is a total function on the six directions; every face not named is
`none`. -/

/-- The hub: the producer of the gateway glue, and half of the seed. Its `+x`
face carries `G`, which is the single cause of the same-cell race. -/
def hubTile : TileType 3 (GluePort Glue) := fun e =>
  if e = xp then some .G else if e = xm then some .E else none

/-- The entrance, in the collar west of the hub. It bonds to the hub through
`E` and exposes `OE` on its outward `-x` face, so the declared entrance port is
a real occupied cell with real positive glue crossing the boundary. -/
def entranceTile : TileType 3 (GluePort Glue) := fun e =>
  if e = xp then some .E else if e = xm then some .OE else none

/-- Branch-0 selector. Enters the gateway through `G` and turns the run
downward by exposing `B0`. -/
def select0Tile : TileType 3 (GluePort Glue) := fun e =>
  if e = xm then some .G else if e = zm then some .B0 else none

/-- Branch-1 selector. Enters the **same** gateway through the **same** glue
`G`, and turns the run upward by exposing `B1`. It differs from `select0Tile`
only in which branch glue it exposes and in which direction. -/
def select1Tile : TileType 3 (GluePort Glue) := fun e =>
  if e = xm then some .G else if e = zp then some .B1 else none

/-- The branch-0 output. Consumes `B0` and exposes the observable `O0`. -/
def out0Tile : TileType 3 (GluePort Glue) := fun e =>
  if e = zp then some .B0 else if e = xp then some .O0 else none

/-- The branch-1 output. Consumes `B1` and exposes the observable `O1`. -/
def out1Tile : TileType 3 (GluePort Glue) := fun e =>
  if e = zm then some .B1 else if e = xp then some .O1 else none

/-- The one inventory, fixed for the whole run and identical on both branches.
Both selectors are present in every state, including the two states in which
one of them has already lost. -/
def tileSet : Finset (TileType 3 (GluePort Glue)) :=
  {hubTile, entranceTile, select0Tile, select1Tile, out0Tile, out1Tile}

/-- The inventory has six tiles. Recorded as a checked fact rather than counted
by eye. -/
theorem card_tileSet : tileSet.card = 6 := by decide

/-- The alphabet has seven glues, checked by the kernel. -/
theorem card_glue : Fintype.card Glue = 7 := by decide

/-- **The two selectors are genuinely different tile types.** Without this the
"competition" would be one tile listed twice. -/
theorem select0Tile_ne_select1Tile : select0Tile ≠ select1Tile := by decide

theorem hubTile_mem_tileSet : hubTile ∈ tileSet := by decide
theorem entranceTile_mem_tileSet : entranceTile ∈ tileSet := by decide
theorem select0Tile_mem_tileSet : select0Tile ∈ tileSet := by decide
theorem select1Tile_mem_tileSet : select1Tile ∈ tileSet := by decide
theorem out0Tile_mem_tileSet : out0Tile ∈ tileSet := by decide
theorem out1Tile_mem_tileSet : out1Tile ∈ tileSet := by decide

/-- Membership in the inventory, unpacked into the six concrete alternatives.
Every structural candidate argument starts here. -/
theorem mem_tileSet_iff (t : TileType 3 (GluePort Glue)) :
    t ∈ tileSet ↔
      t = hubTile ∨ t = entranceTile ∨ t = select0Tile ∨ t = select1Tile ∨
        t = out0Tile ∨ t = out1Tile := by
  simp [tileSet]

/-! ## 4. Coordinates of the seed

The seed cells are named here rather than in `Geometry.lean` because the raw
seed configuration, which the `System` structure needs, must be defined before
the footprint that talks about it. -/

/-- A lattice point of `ℤ³`, written in Cartesian order. -/
def pt (a b c : ℤ) : Geometry.Position 3 := ![a, b, c]

/-- The hub cell, the producer of the gateway glue. -/
def hubCell : Geometry.Position 3 := pt 0 0 0
/-- The entrance cell, in the collar west of the hub. -/
def entranceCell : Geometry.Position 3 := pt (-1) 0 0
/-- **The shared gateway.** Both selectors compete for this one cell. -/
def gateCell : Geometry.Position 3 := pt 1 0 0
/-- The branch-0 output cell. -/
def out0Cell : Geometry.Position 3 := pt 1 0 (-1)
/-- The branch-1 output cell. -/
def out1Cell : Geometry.Position 3 := pt 1 0 1
/-- Where the entrance glue points, outside the owned region. -/
def entranceOutCell : Geometry.Position 3 := pt (-2) 0 0
/-- Where the branch-0 output glue points, outside the owned region. -/
def out0OutCell : Geometry.Position 3 := pt 2 0 (-1)
/-- Where the branch-1 output glue points, outside the owned region. -/
def out1OutCell : Geometry.Position 3 := pt 2 0 1

/-! ### Pairwise distinctness of the five cells the gadget can occupy

Each pair differs in an explicit coordinate. These feed every `simp` that has
to resolve the `if` chain of a configuration. -/

private theorem ne_of_coord {p q : Geometry.Position 3} (i : Fin 3)
    (h : p i ≠ q i) : p ≠ q := fun heq => h (congrFun heq i)

@[simp] theorem entranceCell_ne_hubCell : entranceCell ≠ hubCell :=
  ne_of_coord 0 (by simp [entranceCell, hubCell, pt])
@[simp] theorem gateCell_ne_hubCell : gateCell ≠ hubCell :=
  ne_of_coord 0 (by simp [gateCell, hubCell, pt])
@[simp] theorem gateCell_ne_entranceCell : gateCell ≠ entranceCell :=
  ne_of_coord 0 (by simp [gateCell, entranceCell, pt])
@[simp] theorem out0Cell_ne_hubCell : out0Cell ≠ hubCell :=
  ne_of_coord 2 (by simp [out0Cell, hubCell, pt])
@[simp] theorem out0Cell_ne_entranceCell : out0Cell ≠ entranceCell :=
  ne_of_coord 0 (by simp [out0Cell, entranceCell, pt])
@[simp] theorem out0Cell_ne_gateCell : out0Cell ≠ gateCell :=
  ne_of_coord 2 (by simp [out0Cell, gateCell, pt])
@[simp] theorem out1Cell_ne_hubCell : out1Cell ≠ hubCell :=
  ne_of_coord 2 (by simp [out1Cell, hubCell, pt])
@[simp] theorem out1Cell_ne_entranceCell : out1Cell ≠ entranceCell :=
  ne_of_coord 0 (by simp [out1Cell, entranceCell, pt])
@[simp] theorem out1Cell_ne_gateCell : out1Cell ≠ gateCell :=
  ne_of_coord 2 (by simp [out1Cell, gateCell, pt])
@[simp] theorem out1Cell_ne_out0Cell : out1Cell ≠ out0Cell :=
  ne_of_coord 2 (by simp [out1Cell, out0Cell, pt])

/-! ## 5. The seed, and the system

The seed is the hub together with the entrance, joined by the single `E`
bond. At temperature one stability is exactly binding-connectedness, so a
two-cell seed needs that one bond and nothing more. -/

/-- The seed configuration: hub and entrance. -/
def rawSeed : RawAssembly 3 (GluePort Glue) := fun p =>
  if p = hubCell then some hubTile
  else if p = entranceCell then some entranceTile
  else none

@[simp] theorem rawSeed_hub : rawSeed hubCell = some hubTile := by
  simp [rawSeed]

@[simp] theorem rawSeed_entrance : rawSeed entranceCell = some entranceTile := by
  simp [rawSeed]

theorem rawSeed_of_ne {p : Geometry.Position 3} (h1 : p ≠ hubCell)
    (h2 : p ≠ entranceCell) : rawSeed p = none := by
  simp [rawSeed, h1, h2]

/-- The two occupied cells of the seed. -/
def seedCells : Set (Geometry.Position 3) := {hubCell, entranceCell}

theorem rawSeed_support : rawSeed.support = seedCells := by
  ext q
  simp only [Configuration.support, Set.mem_setOf_eq, seedCells,
    Set.mem_insert_iff, Set.mem_singleton_iff, rawSeed]
  by_cases h1 : q = hubCell
  · subst h1; simp
  · by_cases h2 : q = entranceCell
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem rawSeed_finite : rawSeed.support.Finite := by
  rw [rawSeed_support]
  exact (Set.finite_singleton _).insert _

/-- The hub and the entrance really are one grid step apart. -/
theorem step_hub_entrance :
    entranceCell = Geometry.Position.translate xm.step hubCell := by
  funext i; fin_cases i <;>
    simp [entranceCell, hubCell, pt, xm, Geometry.Position.translate,
      Geometry.Direction.step, Geometry.AxisSign.coefficient]

/-- **The seed's single bond**, through `E`. -/
theorem bond_hub_entrance :
    ATAM.Bonded gluePhysics.interactionLaw rawSeed hubCell entranceCell := by
  refine ⟨Geometry.Face.mk hubCell xm, rfl, step_hub_entrance.symm, ?_⟩
  unfold PositiveBond
  decide

private theorem mem_seed_hub : hubCell ∈ seedCells := by simp [seedCells]
private theorem mem_seed_entrance : entranceCell ∈ seedCells := by
  simp [seedCells]

private abbrev Eseed : Geometry.Position 3 → Geometry.Position 3 → Prop :=
  Geometry.RestrictedEdge (ATAM.Bonded gluePhysics.interactionLaw rawSeed)
    seedCells

private theorem Eseed_hub_entrance : Eseed hubCell entranceCell :=
  ⟨mem_seed_hub, mem_seed_entrance, bond_hub_entrance⟩

private theorem Eseed_entrance_hub : Eseed entranceCell hubCell :=
  ⟨mem_seed_entrance, mem_seed_hub, bond_hub_entrance.symm⟩

/-- **The seed is binding-connected.** -/
theorem rawSeed_bindingConnected :
    ATAM.BindingConnected gluePhysics.interactionLaw rawSeed := by
  rw [ATAM.BindingConnected, rawSeed_support]
  intro x hx y hy
  simp only [seedCells, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single Eseed_hub_entrance
  · exact Relation.ReflTransGen.single Eseed_entrance_hub
  · exact Relation.ReflTransGen.refl

/-- **The seed is stable at temperature one.** Not hand-rolled: at temperature
one stability is exactly binding-connectedness. -/
theorem rawSeed_stable : Stable 1 gluePhysics.interactionLaw rawSeed :=
  ATAM.stable_one_of_bindingConnected rawSeed_bindingConnected

/-- **The seed is an assembly**: the same two cells, read through grid adjacency
instead of bonds. -/
theorem rawSeed_isAssembly : IsAssembly rawSeed := by
  refine ⟨?_, ?_⟩
  · rw [rawSeed_support]; exact ⟨hubCell, mem_seed_hub⟩
  · rw [rawSeed_support]
    have hstep : Geometry.Adjacent hubCell entranceCell := by
      rw [step_hub_entrance]
      exact Geometry.Adjacent.of_step hubCell xm
    have hadj : Geometry.RestrictedEdge Geometry.Adjacent seedCells hubCell
        entranceCell :=
      ⟨mem_seed_hub, mem_seed_entrance, hstep⟩
    have hadj' : Geometry.RestrictedEdge Geometry.Adjacent seedCells
        entranceCell hubCell :=
      ⟨mem_seed_entrance, mem_seed_hub, hstep.symm⟩
    intro x hx y hy
    simp only [seedCells, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hadj
    · exact Relation.ReflTransGen.single hadj'
    · exact Relation.ReflTransGen.refl

theorem rawSeed_usesOnly : UsesOnly tileSet rawSeed := by
  intro q candidate hq
  by_cases h1 : q = hubCell
  · subst h1
    rw [rawSeed_hub] at hq
    rw [← Option.some.inj hq]
    exact hubTile_mem_tileSet
  · by_cases h2 : q = entranceCell
    · subst h2
      rw [rawSeed_entrance] at hq
      rw [← Option.some.inj hq]
      exact entranceTile_mem_tileSet
    · rw [rawSeed_of_ne h1 h2] at hq
      exact absurd hq (by simp)

/-- **The one fixed temperature-one system.** Both branches, both traces, and
the certificate all live in it; nothing below ever enlarges the inventory. -/
def selSystem : System 3 Glue where
  glue := gluePhysics
  tileSet := tileSet
  seed := rawSeed
  temperature := 1
  temperature_pos := by decide
  seed_finite := rawSeed_finite
  seed_isAssembly := rawSeed_isAssembly
  seed_usesOnly := rawSeed_usesOnly
  seed_stable := rawSeed_stable

@[simp] theorem selSystem_temperature : selSystem.temperature = 1 := rfl
@[simp] theorem selSystem_tileSet : selSystem.tileSet = tileSet := rfl
@[simp] theorem selSystem_glue : selSystem.glue = gluePhysics := rfl

end SharedGatewaySelector
end Gadgets
end Tile
