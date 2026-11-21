/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic
import Tile.Geometry.Position

/-!
# Finite sets of positions lie in a box

A finite set of lattice positions is contained in a cube `[-R, R]^d` for some
natural radius `R`: take the largest absolute coordinate over the finitely many
positions.  This is the noncomputable extent bound used to place a finite
component inside one macroblock without a coordinate-by-coordinate census.
-/

namespace Tile
namespace Geometry

/-- The largest absolute coordinate of a position. -/
def radius {d : ℕ} (p : Position d) : ℕ :=
  Finset.univ.sup fun i : Fin d => (p i).natAbs

theorem natAbs_le_radius {d : ℕ} (p : Position d) (i : Fin d) : (p i).natAbs ≤ radius p :=
  Finset.le_sup (f := fun i : Fin d => (p i).natAbs) (Finset.mem_univ i)

theorem abs_le_of_natAbs_le {x : ℤ} {R : ℕ} (h : x.natAbs ≤ R) : -(R : ℤ) ≤ x ∧ x ≤ R := by
  omega

/-- **Every finite set of positions lies in a box.** -/
theorem finite_exists_box {d : ℕ} {S : Set (Position d)} (hS : S.Finite) :
    ∃ R : ℕ, ∀ p ∈ S, ∀ i : Fin d, -(R : ℤ) ≤ p i ∧ p i ≤ R := by
  classical
  refine ⟨hS.toFinset.sup radius, ?_⟩
  intro p hp i
  apply abs_le_of_natAbs_le
  exact (natAbs_le_radius p i).trans
    (Finset.le_sup (f := radius) (hS.mem_toFinset.mpr hp))

end Geometry
end Tile

#print axioms Tile.Geometry.finite_exists_box
