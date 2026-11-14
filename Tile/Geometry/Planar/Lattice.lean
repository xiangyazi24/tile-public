/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Grid
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The common 4× planar microgrid

Plan §7.2 row `Geometry/Planar/Lattice` (decision D9, resolved 3–0 in v7) fixes one
integer lattice on which every planar curve of the MW17/MRW20 geometry is a lattice walk:
the tile at `(x, y)` sits at the microgrid point `(4x, 4y)`, the midpoint of its bond with
the east neighbour at `(4x + 2, 4y)`, and a quarter offset is one microgrid unit.  The
older doubled lattice (tile `(2x, 2y)`) embeds by doubling.

This module contains definitions and incidence adapters only.  It states no Jordan,
separation or contact conclusion; finite parity lives in `Geometry/Planar/CycleParity`.

Microgrid points are pairs `ℤ × ℤ` rather than `Position 2`, so that coordinate facts are
plain linear arithmetic.  `Point.ofPosition` and `unitStep_ofPosition_iff` connect them to
the project's tile positions and `Geometry.Adjacent`.

## Exported declarations (plan §7.10 row `Geometry/Planar/Lattice`; consumers VIS0, GEO*)

* `Tile.Geometry.Planar.Point` — microgrid point (D9 lattice carrier).
* `Tile.Geometry.Planar.Point.ofPosition`, `Tile.Geometry.Planar.Point.ofPosition_injective`
  — adapter from tile positions.
* `Tile.Geometry.Planar.UnitStep`, `Tile.Geometry.Planar.UnitStep.symm`,
  `Tile.Geometry.Planar.UnitStep.irrefl`, `Tile.Geometry.Planar.UnitStep.ne` —
  nearest-neighbour microgrid step.
* `Tile.Geometry.Planar.unitStep_ofPosition_iff` — incidence adapter: `UnitStep` on
  `ofPosition` images is exactly `Geometry.Adjacent`.
* `Tile.Geometry.Planar.stepVector`, `Tile.Geometry.Planar.unitStep_add_stepVector` —
  a tile direction as a unit microgrid vector.
* `Tile.Geometry.Planar.scale4Position` — tile `(x, y)` ↦ `(4x, 4y)`.
* `Tile.Geometry.Planar.scale4Midpoint` — bond midpoint, `(2(x+x'), 2(y+y'))`.
* `Tile.Geometry.Planar.quarterOffset` — one microgrid unit in a tile direction.
* `Tile.Geometry.Planar.scale2Position`, `Tile.Geometry.Planar.scale2Midpoint`,
  `Tile.Geometry.Planar.doubleToScale4`, `Tile.Geometry.Planar.doubleToScale4_scale2Position`,
  `Tile.Geometry.Planar.doubleToScale4_scale2Midpoint` — the 2× lattice embeds by doubling.
* `Tile.Geometry.Planar.scale4Position_injective`, `Tile.Geometry.Planar.scale4Midpoint_comm`.
* `Tile.Geometry.Planar.scale4Segment` with `scale4Segment_zero`, `scale4Segment_one`,
  `scale4Segment_two`, `scale4Segment_four`, `scale4Segment_unitStep` — the four-step
  microgrid segment realizing one tile bond (incidence adapter).
* `Tile.Geometry.Planar.IsTilePoint`, `Tile.Geometry.Planar.isTilePoint_iff`,
  `Tile.Geometry.Planar.scale4Midpoint_not_isTilePoint`,
  `Tile.Geometry.Planar.quarterOffset_not_isTilePoint`,
  `Tile.Geometry.Planar.quarterOffset_ne_scale4Midpoint` — residue separation of tile
  points, bond midpoints and quarter offsets (incidence adapters).
-/

namespace Tile
namespace Geometry
namespace Planar

/-- A point of the common planar microgrid (plan D9: tile `(x, y)` at `(4x, 4y)`). -/
abbrev Point := ℤ × ℤ

namespace Point

/-- The coordinates of a planar tile position, read as a microgrid point at scale one. -/
def ofPosition (p : Position 2) : Point := (p 0, p 1)

@[simp] theorem ofPosition_fst (p : Position 2) : (ofPosition p).1 = p 0 := rfl
@[simp] theorem ofPosition_snd (p : Position 2) : (ofPosition p).2 = p 1 := rfl

theorem ofPosition_injective : Function.Injective ofPosition := by
  intro p q h
  have h0 : p 0 = q 0 := congrArg Prod.fst h
  have h1 : p 1 = q 1 := congrArg Prod.snd h
  funext i
  fin_cases i
  · exact h0
  · exact h1

end Point

/-- Nearest-neighbour unit step of the microgrid, written coordinatewise. -/
def UnitStep (p q : Point) : Prop :=
  (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
    (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 - 1)

instance (p q : Point) : Decidable (UnitStep p q) := by
  unfold UnitStep; infer_instance

namespace UnitStep

theorem symm {p q : Point} (h : UnitStep p q) : UnitStep q p := by
  unfold UnitStep at *; omega

theorem irrefl (p : Point) : ¬UnitStep p p := by
  unfold UnitStep; omega

theorem ne {p q : Point} (h : UnitStep p q) : p ≠ q := by
  rintro rfl; exact irrefl p h

end UnitStep

/-- A tile direction as a unit microgrid vector. -/
def stepVector (e : Direction 2) : Point := Point.ofPosition e.step

theorem stepVector_cases (e : Direction 2) :
    stepVector e = (1, 0) ∨ stepVector e = (-1, 0) ∨
      stepVector e = (0, 1) ∨ stepVector e = (0, -1) := by
  obtain ⟨axis, sign⟩ := e
  fin_cases axis <;> cases sign <;>
    simp [stepVector, Point.ofPosition, Direction.step, AxisSign.coefficient, Pi.single_apply]

theorem unitStep_add_stepVector (x : Point) (e : Direction 2) :
    UnitStep x (x + stepVector e) := by
  obtain ⟨a, b⟩ := x
  rcases stepVector_cases e with h | h | h | h <;> simp [UnitStep, h] <;> omega

/-- **Incidence adapter.** Microgrid unit steps between scale-one images are exactly the
project's grid adjacency of tile positions. -/
theorem unitStep_ofPosition_iff {p q : Position 2} :
    UnitStep (Point.ofPosition p) (Point.ofPosition q) ↔ Adjacent p q := by
  constructor
  · intro h
    have mk : ∀ e : Direction 2, q 0 = p 0 + e.step 0 → q 1 = p 1 + e.step 1 →
        Adjacent p q := by
      intro e h0 h1
      refine ⟨e, ?_⟩
      funext i
      fin_cases i
      · simpa [Position.translate, add_comm] using h0
      · simpa [Position.translate, add_comm] using h1
    simp only [UnitStep, Point.ofPosition_fst, Point.ofPosition_snd] at h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact mk ⟨0, .positive⟩ (by simp [h0, Direction.step, AxisSign.coefficient])
        (by simp [h1, Direction.step])
    · exact mk ⟨0, .negative⟩ (by simp [h0, Direction.step, AxisSign.coefficient, sub_eq_add_neg])
        (by simp [h1, Direction.step])
    · exact mk ⟨1, .positive⟩ (by simp [h0, Direction.step])
        (by simp [h1, Direction.step, AxisSign.coefficient])
    · exact mk ⟨1, .negative⟩ (by simp [h0, Direction.step])
        (by simp [h1, Direction.step, AxisSign.coefficient, sub_eq_add_neg])
  · rintro ⟨e, rfl⟩
    have h := unitStep_add_stepVector (Point.ofPosition p) e
    have heq : Point.ofPosition (Position.translate e.step p) =
        Point.ofPosition p + stepVector e := by
      simp [Point.ofPosition, stepVector, Position.translate, add_comm]
    rw [heq]
    exact h

/-- Tile position `(x, y)` on the 4× microgrid: `(4x, 4y)`. -/
def scale4Position (p : Position 2) : Point := (4 * p 0, 4 * p 1)

/-- Midpoint of the microgrid images of two tile positions; for an east bond
`(x, y)`–`(x + 1, y)` it is `(4x + 2, 4y)`. -/
def scale4Midpoint (p q : Position 2) : Point := (2 * (p 0 + q 0), 2 * (p 1 + q 1))

/-- Offset by one microgrid unit, a quarter tile, in a tile direction. -/
def quarterOffset (e : Direction 2) (x : Point) : Point := x + stepVector e

/-- Tile position on the doubled lattice: `(2x, 2y)`. -/
def scale2Position (p : Position 2) : Point := (2 * p 0, 2 * p 1)

/-- Bond midpoint on the doubled lattice. -/
def scale2Midpoint (p q : Position 2) : Point := (p 0 + q 0, p 1 + q 1)

/-- The doubling map from the 2× lattice into the 4× microgrid. -/
def doubleToScale4 (x : Point) : Point := (2 * x.1, 2 * x.2)

theorem doubleToScale4_scale2Position (p : Position 2) :
    doubleToScale4 (scale2Position p) = scale4Position p := by
  simp only [doubleToScale4, scale2Position, scale4Position, Prod.mk.injEq]
  constructor <;> ring

theorem doubleToScale4_scale2Midpoint (p q : Position 2) :
    doubleToScale4 (scale2Midpoint p q) = scale4Midpoint p q := rfl

theorem scale4Position_injective : Function.Injective scale4Position := by
  intro p q h
  apply Point.ofPosition_injective
  simp only [scale4Position, Prod.mk.injEq] at h
  simp only [Point.ofPosition, Prod.mk.injEq]
  omega

theorem scale4Midpoint_comm (p q : Position 2) : scale4Midpoint p q = scale4Midpoint q p := by
  simp only [scale4Midpoint, add_comm]

/-- The `k`-th microgrid point of the bond leaving tile `p` in direction `e`. -/
def scale4Segment (p : Position 2) (e : Direction 2) (k : ℤ) : Point :=
  scale4Position p + ((k * (stepVector e).1, k * (stepVector e).2) : Point)

theorem scale4Segment_zero (p : Position 2) (e : Direction 2) :
    scale4Segment p e 0 = scale4Position p := by
  simp [scale4Segment]

theorem scale4Segment_one (p : Position 2) (e : Direction 2) :
    scale4Segment p e 1 = quarterOffset e (scale4Position p) := by
  simp [scale4Segment, quarterOffset]

private theorem translate_coords (p : Position 2) (e : Direction 2) :
    Point.ofPosition (Position.translate e.step p) = Point.ofPosition p + stepVector e := by
  simp [Point.ofPosition, stepVector, Position.translate, add_comm]

theorem scale4Segment_two (p : Position 2) (e : Direction 2) :
    scale4Segment p e 2 = scale4Midpoint p (Position.translate e.step p) := by
  have h0 := congrArg Prod.fst (translate_coords p e)
  have h1 := congrArg Prod.snd (translate_coords p e)
  simp only [Point.ofPosition_fst, Point.ofPosition_snd, Prod.fst_add, Prod.snd_add] at h0 h1
  simp only [scale4Segment, scale4Midpoint, scale4Position, h0, h1, Prod.mk_add_mk,
    Prod.mk.injEq]
  constructor <;> ring

theorem scale4Segment_four (p : Position 2) (e : Direction 2) :
    scale4Segment p e 4 = scale4Position (Position.translate e.step p) := by
  have h0 := congrArg Prod.fst (translate_coords p e)
  have h1 := congrArg Prod.snd (translate_coords p e)
  simp only [Point.ofPosition_fst, Point.ofPosition_snd, Prod.fst_add, Prod.snd_add] at h0 h1
  simp only [scale4Segment, scale4Position, h0, h1, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

/-- **Incidence adapter.** Consecutive points of a bond segment are microgrid unit steps,
so a tile path is realized by a microgrid walk four steps per bond. -/
theorem scale4Segment_unitStep (p : Position 2) (e : Direction 2) (k : ℤ) :
    UnitStep (scale4Segment p e k) (scale4Segment p e (k + 1)) := by
  rcases stepVector_cases e with h | h | h | h <;>
    · simp only [scale4Segment, h, UnitStep, Prod.fst_add, Prod.snd_add]; omega

/-- Microgrid points that are images of tile positions. -/
def IsTilePoint (x : Point) : Prop := 4 ∣ x.1 ∧ 4 ∣ x.2

theorem isTilePoint_iff (x : Point) : IsTilePoint x ↔ ∃ p, scale4Position p = x := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨![a, b], ?_⟩
    simp [scale4Position, ← ha, ← hb]
  · rintro ⟨p, rfl⟩
    exact ⟨⟨p 0, rfl⟩, ⟨p 1, rfl⟩⟩

/-- Bond midpoints of adjacent tiles are never tile points. -/
theorem scale4Midpoint_not_isTilePoint {p q : Position 2} (h : Adjacent p q) :
    ¬IsTilePoint (scale4Midpoint p q) := by
  have hs := unitStep_ofPosition_iff.mpr h
  simp only [UnitStep, Point.ofPosition_fst, Point.ofPosition_snd] at hs
  simp only [IsTilePoint, scale4Midpoint]
  omega

/-- Quarter offsets of tile points are never tile points. -/
theorem quarterOffset_not_isTilePoint (e : Direction 2) (r : Position 2) :
    ¬IsTilePoint (quarterOffset e (scale4Position r)) := by
  rcases stepVector_cases e with h | h | h | h <;>
    · simp only [IsTilePoint, quarterOffset, scale4Position, h, Prod.fst_add, Prod.snd_add]
      omega

/-- Quarter offsets of tile points are never bond midpoints of adjacent tiles. -/
theorem quarterOffset_ne_scale4Midpoint (e : Direction 2) (r : Position 2)
    {p q : Position 2} (h : Adjacent p q) :
    quarterOffset e (scale4Position r) ≠ scale4Midpoint p q := by
  have hs := unitStep_ofPosition_iff.mpr h
  simp only [UnitStep, Point.ofPosition_fst, Point.ofPosition_snd] at hs
  rcases stepVector_cases e with he | he | he | he <;>
    · simp only [quarterOffset, scale4Position, scale4Midpoint, he, Prod.mk_add_mk, ne_eq,
        Prod.mk.injEq]
      omega

end Planar
end Geometry
end Tile

#print axioms Tile.Geometry.Planar.unitStep_ofPosition_iff
#print axioms Tile.Geometry.Planar.scale4Segment_two
#print axioms Tile.Geometry.Planar.scale4Segment_four
#print axioms Tile.Geometry.Planar.scale4Segment_unitStep
#print axioms Tile.Geometry.Planar.isTilePoint_iff
#print axioms Tile.Geometry.Planar.quarterOffset_ne_scale4Midpoint
