/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Errata.Lemma55

/-!
MW17-E7, west mirror of the positional Lemma 5.5 counterexample.
The statement erases glue labels, exactly as Lemma55Printed does.
No tile-level maximal-assemblability assertion is made by this module.

Compiled 2026-11-10 (stage realplane, mw17-sync-check): 21 theorems, axioms propext,
Classical.choice, Quot.sound. repairs by the controller.
-/

namespace Tile
namespace MW17
namespace Errata

open Geometry Geometry.Planar

/-- West-pointing bond at index t. -/
def WestAt (q : ℕ → Position 2) (t : ℕ) : Prop :=
  (q (t + 1)) 0 = (q t) 0 - 1 ∧
    (q (t + 1)) 1 = (q t) 1

/-- The west-pointing south-visible bonds of q[0..K]. -/
def VMinus (q : ℕ → Position 2) (K : ℕ) : Set ℕ :=
  {t | t + 1 ≤ K ∧ WestAt q t ∧
    VisibleFrom (pumpObstacles q K) south (q t) (q (t + 1))}

/-- Printed Corollary 5.6, positional consequence of the proposed V-minus
containment. The equal output glue premise is erased, as in Lemma55Printed. -/
def Corollary56Printed : Prop :=
  ∀ (P : LatticePath 2) (i j : ℕ) (q : ℕ → Position 2) (K : ℕ),
    i < j →
    j + 1 < P.vertices.length →
    SignedAt P .negative i →
    SignedAt P .negative j →
    VisibleAt P i →
    VisibleAt P j →
    (∀ v ≤ j, q v = P.vertexAt v) →
    (∀ v, i ≤ v →
      q (v + (j - i)) =
        Position.translate (P.vertexAt j - P.vertexAt i) (q v)) →
    j + 1 ≤ K →
    (∀ u ≤ K, ∀ v ≤ K, q u = q v → u = v) →
    VMinus P.vertexAt j ⊆ VMinus q K

/-- Reflect the original ten-vertex counterexample in the y-axis. -/
def pathC : LatticePath 2 := LatticePath.reflect 0 pathB

/-- Reflect the original positional pump in the y-axis. -/
def pumpC (n : ℕ) : Position 2 := reflectPosition 0 (pumpB n)

private theorem mirror_coord0 (p : Position 2) :
    (reflectPosition 0 p) 0 = -(p 0) :=
  (reflectPosition_zero_apply p).1

private theorem mirror_coord1 (p : Position 2) :
    (reflectPosition 0 p) 1 = p 1 :=
  (reflectPosition_zero_apply p).2

private theorem mirror_invol (p : Position 2) :
    reflectPosition 0 (reflectPosition 0 p) = p := by
  apply position2_ext
  · simp [mirror_coord0]
  · simp [mirror_coord1]

private theorem mirror_translate (a b : Position 2) :
    reflectPosition 0 (Position.translate a b) =
      Position.translate (reflectPosition 0 a) (reflectPosition 0 b) := by
  apply position2_ext <;>
    simp only [Position.translate_apply, mirror_coord0, mirror_coord1,
      Pi.add_apply] <;> ring

private theorem mirror_sub (a b : Position 2) :
    reflectPosition 0 (a - b) =
      reflectPosition 0 a - reflectPosition 0 b := by
  apply position2_ext <;>
    simp only [mirror_coord0, mirror_coord1, Pi.sub_apply] <;> ring

theorem pathC_vertex (n : ℕ) :
    pathC.vertexAt n = reflectPosition 0 (pathB.vertexAt n) :=
  reflect_vertexAt 0 pathB n

theorem pathC_length : pathC.vertices.length = 10 := by
  simp [pathC, LatticePath.reflect, LatticePath.map_vertices]

private theorem mirror_signed (t : ℕ)
    (h : SignedAt pathB .positive t) :
    SignedAt pathC .negative t := by
  have he : EastAt pathB.vertexAt t := by
    simpa [EastAt, SignedAt, AxisSign.coefficient] using h
  rcases he with ⟨he0, he1⟩
  change (pathC.vertexAt (t + 1)) 0 =
      (pathC.vertexAt t) 0 - 1 ∧
      (pathC.vertexAt (t + 1)) 1 = (pathC.vertexAt t) 1
  rw [pathC_vertex, pathC_vertex]
  simp only [mirror_coord0, mirror_coord1]
  constructor <;> omega

theorem pathC_signed_seven : SignedAt pathC .negative 7 :=
  mirror_signed 7 pathB_signed_seven

theorem pathC_signed_eight : SignedAt pathC .negative 8 :=
  mirror_signed 8 pathB_signed_eight

theorem pathC_signed_zero : SignedAt pathC .negative 0 :=
  mirror_signed 0 pathB_signed_zero

private theorem mirror_visible (t : ℕ) (h : VisibleAt pathB t) :
    VisibleAt pathC t := by
  change VisibleFrom (pathObstacles pathC) south
    (pathC.vertexAt t) (pathC.vertexAt (t + 1))
  rw [pathC_vertex, pathC_vertex, pathC, obstacles_reflect]
  have hs : reflectDirection 0 south = south :=
    reflectDirection_zero_east.2.2.2
  rw [← hs]
  exact (visible_signTransport 0 _ _ _ _).mpr h

theorem pathC_visible_seven : VisibleAt pathC 7 :=
  mirror_visible 7 pathB_visible_seven

theorem pathC_visible_eight : VisibleAt pathC 8 :=
  mirror_visible 8 pathB_visible_eight

theorem pumpC_prefix : ∀ v ≤ 8, pumpC v = pathC.vertexAt v := by
  intro v hv
  rw [pumpC, pathC_vertex, pumpB_prefix v hv]

theorem pumpC_period :
    ∀ v, 7 ≤ v →
      pumpC (v + (8 - 7)) =
        Position.translate (pathC.vertexAt 8 - pathC.vertexAt 7) (pumpC v) := by
  intro v hv
  unfold pumpC
  rw [pumpB_period v hv, pathC_vertex, pathC_vertex,
    ← mirror_sub, ← mirror_translate]

theorem pumpC_simple_nine :
    ∀ u ≤ 9, ∀ v ≤ 9, pumpC u = pumpC v → u = v := by
  intro u hu v hv h
  apply pumpB_simple_nine u hu v hv
  have := congrArg (reflectPosition 0) h
  simpa only [pumpC, mirror_invol] using this

private theorem mirror_west (t : ℕ) (h : EastAt pathB.vertexAt t) :
    WestAt pathC.vertexAt t := by
  rcases h with ⟨he0, he1⟩
  change (pathC.vertexAt (t + 1)) 0 =
      (pathC.vertexAt t) 0 - 1 ∧
      (pathC.vertexAt (t + 1)) 1 = (pathC.vertexAt t) 1
  rw [pathC_vertex, pathC_vertex]
  simp only [mirror_coord0, mirror_coord1]
  constructor <;> omega

theorem pathC_prefix_visible_zero :
    VisibleFrom (pumpObstacles pathC.vertexAt 8) south
      (pathC.vertexAt 0) (pathC.vertexAt 1) := by
  rw [pathC_vertex, pathC_vertex]
  have hvertex :
      pathC.vertexAt =
        (fun v => reflectPosition 0 (pathB.vertexAt v)) := by
    funext v
    exact pathC_vertex v
  have hobs :
      pumpObstacles pathC.vertexAt 8 =
        reflectSegment 0 '' pumpObstacles pathB.vertexAt 8 := by
    rw [hvertex]
    exact pumpObstacles_reflect 0 pathB.vertexAt 8
  rw [hobs]
  have hs : reflectDirection 0 south = south :=
    reflectDirection_zero_east.2.2.2
  rw [← hs]
  exact (visible_signTransport 0 _ _ _ _).mpr pathB_prefix_visible_zero

theorem pathC_prefix_zero_mem :
    0 ∈ VMinus pathC.vertexAt 8 := by
  refine ⟨by norm_num, ?_, pathC_prefix_visible_zero⟩
  exact mirror_west 0
    (by
      change (pathB.vertexAt 1) 0 = (pathB.vertexAt 0) 0 + 1 ∧
        (pathB.vertexAt 1) 1 = (pathB.vertexAt 0) 1
      simpa only [SignedAt, AxisSign.coefficient] using pathB_signed_zero)

theorem pumpC_obstacles_nine :
    pumpObstacles pumpC 9 =
      reflectSegment 0 '' pathObstacles pathB := by
  rw [show pumpC = (fun v => reflectPosition 0 (pumpB v)) from rfl,
    pumpObstacles_reflect, pumpB_obstacles_nine]

theorem pumpC_hidden_zero :
    ¬VisibleFrom (pumpObstacles pumpC 9) south (pumpC 0) (pumpC 1) := by
  intro h
  have hobs :
      pumpObstacles pumpC 9 =
        reflectSegment 0 '' pumpObstacles pumpB 9 := by
    change pumpObstacles (fun v => reflectPosition 0 (pumpB v)) 9 =
      reflectSegment 0 '' pumpObstacles pumpB 9
    exact pumpObstacles_reflect 0 pumpB 9
  rw [hobs] at h
  change VisibleFrom (reflectSegment 0 '' pumpObstacles pumpB 9) south
    (reflectPosition 0 (pumpB 0)) (reflectPosition 0 (pumpB 1)) at h
  have hs : reflectDirection 0 south = south :=
    reflectDirection_zero_east.2.2.2
  rw [← hs] at h
  exact pumpB_hidden_zero
    ((visible_signTransport 0 (pumpObstacles pumpB 9) south
      (pumpB 0) (pumpB 1)).mp h)

theorem pumpC_zero_not_mem : 0 ∉ VMinus pumpC 9 := by
  intro h
  exact pumpC_hidden_zero h.2.2

/-- Refutation of Corollary 5.6 at the reflected instance. -/
theorem corollary56_printed_false : ¬Corollary56Printed := by
  intro h
  have hsub : VMinus pathC.vertexAt 8 ⊆ VMinus pumpC 9 :=
    h pathC 7 8 pumpC 9
      (by norm_num)
      (by rw [pathC_length]; omega)
      pathC_signed_seven
      pathC_signed_eight
      pathC_visible_seven
      pathC_visible_eight
      pumpC_prefix
      pumpC_period
      (by norm_num)
      pumpC_simple_nine
  exact pumpC_zero_not_mem (hsub pathC_prefix_zero_mem)

/-- The protected t=0 bond is not south-visible in the complete P,
so the VIS3' west theorem cannot be applied to it. -/
theorem pathC_not_visible_zero : ¬VisibleAt pathC 0 := by
  intro h
  unfold VisibleAt at h
  rw [pathC_vertex, pathC_vertex, pathC, obstacles_reflect,
    ← reflectDirection_zero_east.2.2.2] at h
  apply pathB_not_visible_zero
  unfold VisibleAt
  exact (visible_signTransport 0 (pathObstacles pathB) south
    (pathB.vertexAt 0) (pathB.vertexAt (0 + 1))).mp h

/-- Also the required west strict column order fails: both x-coordinates
are -1. -/
theorem pathC_protected_column_order_fails :
    ¬(pathC.vertexAt 8) 0 < (pathC.vertexAt 0) 0 := by
  rw [pathC_vertex, pathC_vertex]
  simp [pathB_vertex_eight, pathB_vertex_zero, pos2]

def VIS3PrimeWestProtectedHypotheses
    (P : LatticePath 2) (j t : ℕ) : Prop :=
  t < j ∧
    SignedAt P .negative t ∧
    VisibleAt P t ∧
    (P.vertexAt j) 0 < (P.vertexAt t) 0

theorem pathC_not_VIS3Prime_west :
    ¬VIS3PrimeWestProtectedHypotheses pathC 8 0 := by
  rintro ⟨-, -, hvis, -⟩
  exact pathC_not_visible_zero hvis

end Errata
end MW17
end Tile
