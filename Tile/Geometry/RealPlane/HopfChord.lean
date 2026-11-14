/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.RealPlane.DirectionFrame
import Tile.Geometry.RealPlane.HopfThreeContinua
import Tile.Geometry.RealPlane.JordanBridge

/-!
# Hopf's missing-chord theorem

Positive missing lengths in a fixed direction are closed under addition. The
three-continua separator supplies this fact in horizontal coordinates; a plane
homeomorphism handles an arbitrary nonzero vector. Positive integer induction
and reversal then give the integer-translate theorem on compact connected sets.
-/

namespace Tile.Geometry.RealPlane.Hopf

open Set

/-- The horizontal instance of Hopf's additive missing-length theorem, on the
Euclidean plane used by the Jordan separation development. -/
theorem disjoint_horizontal_add {S : Set Schoenflies.Plane}
    (hSc : IsCompact S) (hS : IsConnected S) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : Disjoint S ((fun p => p + Schoenflies.Plane.mk a 0) '' S))
    (hB : Disjoint S ((fun p => p + Schoenflies.Plane.mk b 0) '' S)) :
    Disjoint S ((fun p => p + Schoenflies.Plane.mk (a + b) 0) '' S) := by
  let T (t : ℝ) := (fun p => p + Schoenflies.Plane.mk t 0) '' S
  have hTc (t : ℝ) : IsCompact (T t) := hSc.image (by fun_prop)
  have hT (t : ℝ) : IsConnected (T t) := hS.image _ (by fun_prop)
  have hmem (t : ℝ) {p : Schoenflies.Plane} (hp : p ∈ S) :
      p + Schoenflies.Plane.mk t 0 ∈ T t := ⟨p, hp, rfl⟩
  obtain ⟨xmin, hxmin, hxminBound⟩ := hSc.exists_isMinOn hS.1
    (Schoenflies.Plane.continuous_coord 0).continuousOn
  obtain ⟨xmax, hxmax, hxmaxBound⟩ := hSc.exists_isMaxOn hS.1
    (Schoenflies.Plane.continuous_coord 0).continuousOn
  obtain ⟨ymin, hymin, hyminBound⟩ := hSc.exists_isMinOn hS.1
    (Schoenflies.Plane.continuous_coord 1).continuousOn
  obtain ⟨ymax, hymax, hymaxBound⟩ := hSc.exists_isMaxOn hS.1
    (Schoenflies.Plane.continuous_coord 1).continuousOn
  have hMR : Disjoint (T a) (T (a + b)) := by
    apply Set.disjoint_left.mpr
    rintro p ⟨u, hu, hup⟩ ⟨w, hw, hwp⟩
    have heq : u = w + Schoenflies.Plane.mk b 0 := by
      have hh := hup.trans hwp.symm
      ext i
      fin_cases i
      · have h0 := congrArg (fun q : Schoenflies.Plane => q 0) hh
        change u 0 + a = w 0 + (a + b) at h0
        change u 0 = w 0 + b
        linarith only [h0]
      · have h1 := congrArg (fun q : Schoenflies.Plane => q 1) hh
        change u 1 + 0 = w 1 + 0 at h1
        change u 1 = w 1 + 0
        linarith only [h1]
    exact Set.disjoint_left.mp hB hu ⟨w, hw, heq.symm⟩
  apply three_continua hSc (hTc a) (hTc (a + b)) hS (hT a) (hT (a + b)) hA.symm hMR
    hxmin (hmem (a + b) hxmax) (hmem a hymin) (hmem a hymax)
  · intro p hp
    rcases hp with (hp | hp) | hp
    · exact isMinOn_iff.mp hxminBound p hp
    · rcases hp with ⟨q, hq, rfl⟩
      change xmin 0 ≤ q 0 + a
      linarith only [isMinOn_iff.mp hxminBound q hq, ha]
    · rcases hp with ⟨q, hq, rfl⟩
      change xmin 0 ≤ q 0 + (a + b)
      linarith only [isMinOn_iff.mp hxminBound q hq, ha, hb]
  · intro p hp
    change p 0 ≤ xmax 0 + (a + b)
    rcases hp with (hp | hp) | hp
    · linarith only [isMaxOn_iff.mp hxmaxBound p hp, ha, hb]
    · rcases hp with ⟨q, hq, rfl⟩
      change q 0 + a ≤ xmax 0 + (a + b)
      linarith only [isMaxOn_iff.mp hxmaxBound q hq, hb]
    · rcases hp with ⟨q, hq, rfl⟩
      change q 0 + (a + b) ≤ xmax 0 + (a + b)
      linarith only [isMaxOn_iff.mp hxmaxBound q hq]
  · intro p hp
    change ymin 1 + 0 ≤ p 1
    rcases hp with (hp | hp) | hp
    · linarith only [isMinOn_iff.mp hyminBound p hp]
    · rcases hp with ⟨q, hq, rfl⟩
      change ymin 1 + 0 ≤ q 1 + 0
      linarith only [isMinOn_iff.mp hyminBound q hq]
    · rcases hp with ⟨q, hq, rfl⟩
      change ymin 1 + 0 ≤ q 1 + 0
      linarith only [isMinOn_iff.mp hyminBound q hq]
  · intro p hp
    change p 1 ≤ ymax 1 + 0
    rcases hp with (hp | hp) | hp
    · linarith only [isMaxOn_iff.mp hymaxBound p hp]
    · rcases hp with ⟨q, hq, rfl⟩
      change q 1 + 0 ≤ ymax 1 + 0
      linarith only [isMaxOn_iff.mp hymaxBound q hq]
    · rcases hp with ⟨q, hq, rfl⟩
      change q 1 + 0 ≤ ymax 1 + 0
      linarith only [isMaxOn_iff.mp hymaxBound q hq]

/-- Hopf's additive missing-length theorem on the original product plane. -/
theorem missingLength_add {S : Set Plane} (hSc : IsCompact S) (hS : IsConnected S)
    {v : Plane} {a b : ℝ} (ha : MissingLength S v a) (hb : MissingLength S v b) :
    MissingLength S v (a + b) := by
  have hv : v ≠ 0 := by
    rintro rfl
    exact not_disjoint_translate_zero hS.1 (by simpa using ha.2)
  let Φ : Plane → Schoenflies.Plane := fun p => toJordan (directionFrame v hv p)
  have hΦinj : Function.Injective Φ := toJordan.injective.comp (directionFrame v hv).injective
  have hΦcont : Continuous Φ := toJordan.continuous.comp (directionFrame v hv).continuous
  have hΦadd (p : Plane) (s : ℝ) :
      Φ (p + s • v) = Φ p + Schoenflies.Plane.mk s 0 := by
    calc
      Φ (p + s • v) = toJordan (directionFrame v hv p + (s, 0)) := by
        show toJordan (directionFrame v hv (p + s • v)) = _
        rw [directionFrame_add, directionFrame_smul, directionFrame_self]
        simp
      _ = toJordan (directionFrame v hv p) + toJordan (s, 0) :=
        toJordanLinear.map_add _ _
      _ = Φ p + Schoenflies.Plane.mk s 0 := by rw [toJordan_pair]; rfl
  let C := Φ '' S
  have hCc : IsCompact C := hSc.image hΦcont
  have hC : IsConnected C := hS.image Φ hΦcont.continuousOn
  have hdis (s : ℝ) (hd : Disjoint S (translate (s • v) S)) :
      Disjoint C ((fun p => p + Schoenflies.Plane.mk s 0) '' C) := by
    apply Set.disjoint_left.mpr
    rintro p ⟨q, hq, rfl⟩ ⟨w, ⟨u, hu, rfl⟩, heq⟩
    have hEq : u + s • v = q := hΦinj ((hΦadd u s).trans heq)
    exact Set.disjoint_left.mp hd hq ⟨u, hu, hEq⟩
  have hsum := disjoint_horizontal_add hCc hC ha.1 hb.1 (hdis a ha.2) (hdis b hb.2)
  refine ⟨add_pos ha.1 hb.1, Set.disjoint_left.mpr ?_⟩
  rintro p hp ⟨q, hq, heq⟩
  exact Set.disjoint_left.mp hsum ⟨p, hp, rfl⟩
    ⟨Φ q, ⟨q, hq, rfl⟩, (hΦadd q (a + b)).symm.trans (congrArg Φ heq)⟩

/-- A compact connected planar set missing its first translate misses every
nonzero integer translate in that direction. No path-connectedness is assumed. -/
theorem disjoint_int_translate {S : Set Plane} (hSc : IsCompact S) (hS : IsConnected S)
    {v : Plane} (h : Disjoint S (translate v S)) :
    ∀ c : ℤ, c ≠ 0 → Disjoint S (translate (c • v) S) := by
  have hone : MissingLength S v 1 := ⟨zero_lt_one, by simpa using h⟩
  exact disjoint_int_of_missingLength_nat
    (missingLength_nat (fun ha hb => missingLength_add hSc hS ha hb) hone)

end Tile.Geometry.RealPlane.Hopf
