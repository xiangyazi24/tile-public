/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Checker.Reflection
import Mathlib.Tactic.DeriveFintype

/-!
# The bit-reader alphabet, tile inventory, and system

First concrete constant primitive for the positive construction: a
three-dimensional temperature-one binary geometry reader in the spirit of
Figures 8–10.

**Certified reimplementation, not a transcription.** The source gives no exact
tile table and no coordinates, so nothing here formalises a construction the
paper supplied. Labelled per `UNDERSTANDING.md:1111`. No claim is made about a
multi-bit read-write gadget, the fixed universal tile set, or Theorem 1.3.

## The inventory, and why it has ten tiles

Four tiles do the reading — an `arm` at the origin, an `entrance` in the collar
west of it, and the two branch outputs — and six implement the *bit-selecting
stable support* that distinguishes the two environment modes.

The entrance is a real occupied collar cell rather than a label on the arm. A
core cell's faces can never be outward, so an entrance in the core would make
the entrance half of the port audit vacuous.

The support exists because of a constraint that is easy to miss: `System.State`
carries `Stable temperature`, so a blocker cannot simply be an inert cell
dropped next to the path; the cut isolating it would have weight `0 < 1`. A
blocker must be bonded.

That bond has to be chosen carefully. A tile bonded through a glue that is
*still exposed somewhere while the target cell is vacant* can also be placed
there dynamically — so bonding the blocker through the branch glue would let it
compete for the correct output cell in the other mode, which is exactly what a
losing branch must never do. Note the qualification: it is the persistence of the
supporting neighbourhood that makes a stable position dynamically reachable,
not stability by itself. The construction below is the counterexample to the
unqualified reading, since each blocker is stably bonded yet unplaceable in the
opposite mode.

The resolution is that both modes occupy the **same** selector cell `(0,1,0)`
with **different** tiles. Neither selector can ever be placed dynamically,
because that cell is occupied in both modes; and each selector exposes a
support glue that exists only in its own mode. So each blocker is stably
grounded, and is *unplaceable* in the opposite mode.

Glue matching is by equal label on both sides
(`bond (some a) (some b) = if a = b then strength a else 0`), and every glue
here has strength `1` at temperature `1`, so one matching face suffices.
-/

namespace Tile
namespace Gadgets
namespace BitReader

open Tile.ATAM

/-! ## 1. Glues -/

/-- The eleven glue identities of the reader. -/
inductive Glue
  | U    -- arm ↔ up branch
  | D    -- arm ↔ down branch
  | OU   -- output exposed by the up branch
  | OD   -- output exposed by the down branch
  | SEL  -- arm ↔ selector
  | C0   -- selector₀ ↔ support₀
  | K0   -- support₀ ↔ blocker₀
  | C1   -- selector₁ ↔ support₁
  | K1   -- support₁ ↔ blocker₁
  | E    -- arm ↔ entrance
  | OE   -- the entrance glue exposed outward
  deriving DecidableEq, Repr

/-- Explicit finite enumeration for Lean 4.33's restricted transparency when
the enum deriver builds its carrier through a list-to-multiset coercion. -/
instance : Fintype Glue where
  elems := {.U, .D, .OU, .OD, .SEL, .C0, .K0, .C1, .K1, .E, .OE}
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

/-- All six, as data, so nothing here can silently reason about four faces. -/
def allDirections : Finset (Geometry.Direction 3) := Finset.univ

theorem card_allDirections : allDirections.card = 6 := by decide

/-! ## 3. The ten tiles

Each tile is a total function on the six directions; every face not named is
`none`. -/

/-- The arm, at the origin. It is the system seed. -/
def armTile : TileType 3 (GluePort Glue) := fun e =>
  if e = zp then some .U else if e = zm then some .D
  else if e = yp then some .SEL else if e = xm then some .E else none

/-- The entrance, in the collar west of the arm. It bonds to the arm through
`E` and exposes `OE` on its outward `-x` face, so the entrance port is a real
occupied cell with real positive glue crossing the boundary — not a name given
to a core cell whose faces can never be outward. -/
def entranceTile : TileType 3 (GluePort Glue) := fun e =>
  if e = xp then some .E else if e = xm then some .OE else none

/-- The up branch, exposing output `OU`. -/
def upTile : TileType 3 (GluePort Glue) := fun e =>
  if e = zm then some .U else if e = xp then some .OU else none

/-- The down branch, exposing output `OD`. -/
def downTile : TileType 3 (GluePort Glue) := fun e =>
  if e = zp then some .D else if e = xp then some .OD else none

/-- Mode-0 selector: bonds to the arm, exposes the mode-0 support glue. -/
def sel0Tile : TileType 3 (GluePort Glue) := fun e =>
  if e = ym then some .SEL else if e = zp then some .C0 else none

/-- Mode-0 support: bonds to the selector, grounds the mode-0 blocker. -/
def supp0Tile : TileType 3 (GluePort Glue) := fun e =>
  if e = zm then some .C0 else if e = ym then some .K0 else none

/-- Mode-0 blocker: occupies the up cell. Exposes no output. -/
def block0Tile : TileType 3 (GluePort Glue) := fun e =>
  if e = yp then some .K0 else none

/-- Mode-1 selector. -/
def sel1Tile : TileType 3 (GluePort Glue) := fun e =>
  if e = ym then some .SEL else if e = zm then some .C1 else none

/-- Mode-1 support. -/
def supp1Tile : TileType 3 (GluePort Glue) := fun e =>
  if e = zp then some .C1 else if e = ym then some .K1 else none

/-- Mode-1 blocker: occupies the down cell. Exposes no output. -/
def block1Tile : TileType 3 (GluePort Glue) := fun e =>
  if e = yp then some .K1 else none

/-- The single inventory, shared by both modes. -/
def tileSet : Finset (TileType 3 (GluePort Glue)) :=
  {armTile, entranceTile, upTile, downTile,
   sel0Tile, supp0Tile, block0Tile,
   sel1Tile, supp1Tile, block1Tile}

/-! ## 4. The seed and the system -/

/-- The seed: the arm alone, at the origin. -/
def rawSeed : RawAssembly 3 (GluePort Glue) := fun p =>
  if p = Geometry.Position.origin then some armTile else none

@[simp]
theorem rawSeed_origin : rawSeed Geometry.Position.origin = some armTile := by
  simp [rawSeed]

theorem rawSeed_of_ne {p : Geometry.Position 3}
    (hp : p ≠ Geometry.Position.origin) : rawSeed p = none := by
  simp [rawSeed, hp]

theorem rawSeed_support :
    rawSeed.support = {Geometry.Position.origin} := by
  ext p
  by_cases hp : p = Geometry.Position.origin
  · subst hp; simp [Configuration.support, rawSeed]
  · simp [Configuration.support, rawSeed_of_ne hp, hp]

theorem rawSeed_finite : rawSeed.support.Finite := by
  rw [rawSeed_support]; exact Set.finite_singleton _

theorem rawSeed_isAssembly : IsAssembly rawSeed := by
  rw [IsAssembly, rawSeed_support]
  refine ⟨Set.singleton_nonempty _, ?_⟩
  intro p hp q hq
  simp only [Set.mem_singleton_iff] at hp hq
  subst p; subst q
  exact Relation.ReflTransGen.refl

theorem rawSeed_usesOnly : UsesOnly tileSet rawSeed := by
  intro p candidate hcandidate
  by_cases hp : p = Geometry.Position.origin
  · subst p
    have htile : candidate = armTile :=
      (Option.some.inj (rawSeed_origin.trans hcandidate)).symm
    simp [htile, tileSet]
  · rw [rawSeed_of_ne hp] at hcandidate
    contradiction

theorem rawSeed_stable :
    Stable 1 gluePhysics.interactionLaw rawSeed := by
  intro side hcut
  rcases hcut with ⟨⟨p, hp, hpfalse⟩, ⟨q, hq, hqtrue⟩⟩
  rw [rawSeed_support] at hp hq
  simp only [Set.mem_singleton_iff] at hp hq
  subst p; subst q
  rw [hpfalse] at hqtrue
  contradiction

/-- The temperature-one bit-reader system. -/
def system : System 3 Glue where
  glue := gluePhysics
  tileSet := tileSet
  seed := rawSeed
  temperature := 1
  temperature_pos := by decide
  seed_finite := rawSeed_finite
  seed_isAssembly := rawSeed_isAssembly
  seed_usesOnly := rawSeed_usesOnly
  seed_stable := rawSeed_stable

@[simp] theorem system_temperature : system.temperature = 1 := rfl
@[simp] theorem system_tileSet : system.tileSet = tileSet := rfl
@[simp] theorem system_glue : system.glue = gluePhysics := rfl

/-- The inventory has ten tiles. Recorded as a checked fact, since the response
must quote a real number rather than a count done by eye. -/
theorem card_tileSet : tileSet.card = 10 := by decide

/-- The alphabet has eleven glues. Checked by the kernel rather than counted
from the constructor list. -/
theorem card_glue : Fintype.card Glue = 11 := by decide

end BitReader
end Gadgets
end Tile
