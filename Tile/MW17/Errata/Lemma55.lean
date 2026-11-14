/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Visibility

/-!
# MW17 Lemma 5.5: a kernel-checkable counterexample

Compiled by the controller (lean/mrw20-real, 35 theorems, standard axioms); draft Pro the source analysis. The kernel check is of the positional form below; the lift to the tile-level printed statement is the one-tile-system argument of this docstring (paper level, not kernel-checked).

MW17 Lemma 5.5 claims, in particular, that the east-pointing south-visible
bonds of `P[0..j]` remain east-pointing and south-visible in the maximal
assemblable prefix `Q` of the pump between `i` and `j`.

The current project has the exact positional pump interface used by VIS3′
(`pumpObstacles`, prefix/period equations, and finite-prefix simplicity), but no
standalone predicate saying that a positional pump prefix is the *maximal
assemblable typed prefix*.  Consequently `Lemma55Printed` below is the finite
positional consequence of the printed containment: `K` is an endpoint already
contained in that maximal prefix.  If the printed containment held in the
maximal `Q`, it would hold after deleting all obstacles after `K`; visibility is
antitone in the obstacle set.

The explicit example is MW17-E7(b), in its smallest 2026-11-09 form.  It is
realized tile-theoretically by one tile type with matching strength-one glues
on all four sides and a one-tile seed at `(1,0)`.  Thus equal glue type and
assemblability are automatic; the Lean statement erases those labels exactly
as `PumpVisibility.lean` does.
-/

namespace Tile
namespace MW17
namespace Errata

open Geometry Geometry.Planar

/-- An east-pointing bond in an arbitrary position sequence. -/
def EastAt (q : ℕ → Position 2) (t : ℕ) : Prop :=
  (q (t + 1)) 0 = (q t) 0 + 1 ∧
    (q (t + 1)) 1 = (q t) 1

/-- Positional `V⁺` of the finite position prefix `q[0..K]`.

The index bound says that the bond `q_t q_(t+1)` is present.  The visibility
obstacles are exactly the bonds exported by `PumpVisibility.pumpObstacles`. -/
def VPlus (q : ℕ → Position 2) (K : ℕ) : Set ℕ :=
  {t | t + 1 ≤ K ∧ EastAt q t ∧
    VisibleFrom (pumpObstacles q K) south (q t) (q (t + 1))}

/-- The positional form of the printed Lemma 5.5 containment.

`P.vertexAt` with endpoint `j` is the path prefix `P[0..j]`; `q[0..K]` is the
finite part of the maximal pump prefix needed by a putative counterexample.
The equal-glue-type premise is absent only because this layer contains no tile
labels.  The concrete one-tile realization described above satisfies it. -/
def Lemma55Printed : Prop :=
  ∀ (P : LatticePath 2) (i j : ℕ) (q : ℕ → Position 2) (K : ℕ),
    i < j →
    j + 1 < P.vertices.length →
    SignedAt P .positive i →
    SignedAt P .positive j →
    VisibleAt P i →
    VisibleAt P j →
    (∀ v ≤ j, q v = P.vertexAt v) →
    (∀ v, i ≤ v →
      q (v + (j - i)) =
        Position.translate (P.vertexAt j - P.vertexAt i) (q v)) →
    j + 1 ≤ K →
    (∀ u ≤ K, ∀ v ≤ K, q u = q v → u = v) →
    VPlus P.vertexAt j ⊆ VPlus q K

/-! ## The ten-vertex example -/

private theorem adjacentPos
    {a b c d : ℤ} (h : UnitStep (a, b) (c, d)) :
    Adjacent (pos2 a b) (pos2 c d) :=
  unitStep_ofPosition_iff.mp (by
    simpa [Point.ofPosition, pos2] using h)

/-- MW17-E7(b):

`(1,1),(2,1),(2,2),(1,2),(0,2),(0,1),(0,0),(0,-1),(1,-1),(2,-1)`.
-/
def pathB : LatticePath 2 where
  vertices :=
    [pos2 1 1, pos2 2 1, pos2 2 2, pos2 1 2, pos2 0 2,
      pos2 0 1, pos2 0 0, pos2 0 (-1), pos2 1 (-1), pos2 2 (-1)]
  ne_nil := by simp
  chain := by
    refine List.IsChain.cons_cons (adjacentPos (by decide)) ?_
    refine List.IsChain.cons_cons (adjacentPos (by decide)) ?_
    refine List.IsChain.cons_cons (adjacentPos (by decide)) ?_
    refine List.IsChain.cons_cons (adjacentPos (by decide)) ?_
    refine List.IsChain.cons_cons (adjacentPos (by decide)) ?_
    refine List.IsChain.cons_cons (adjacentPos (by decide)) ?_
    refine List.IsChain.cons_cons (adjacentPos (by decide)) ?_
    refine List.IsChain.cons_cons (adjacentPos (by decide)) ?_
    exact List.IsChain.cons_cons (adjacentPos (by decide))
      (List.isChain_singleton _)
  nodup := by decide

@[simp] theorem pathB_length : pathB.vertices.length = 10 := rfl

@[simp] theorem pathB_vertex_zero : pathB.vertexAt 0 = pos2 1 1 := rfl
@[simp] theorem pathB_vertex_one : pathB.vertexAt 1 = pos2 2 1 := rfl
@[simp] theorem pathB_vertex_two : pathB.vertexAt 2 = pos2 2 2 := rfl
@[simp] theorem pathB_vertex_three : pathB.vertexAt 3 = pos2 1 2 := rfl
@[simp] theorem pathB_vertex_four : pathB.vertexAt 4 = pos2 0 2 := rfl
@[simp] theorem pathB_vertex_five : pathB.vertexAt 5 = pos2 0 1 := rfl
@[simp] theorem pathB_vertex_six : pathB.vertexAt 6 = pos2 0 0 := rfl
@[simp] theorem pathB_vertex_seven : pathB.vertexAt 7 = pos2 0 (-1) := rfl
@[simp] theorem pathB_vertex_eight : pathB.vertexAt 8 = pos2 1 (-1) := rfl
@[simp] theorem pathB_vertex_nine : pathB.vertexAt 9 = pos2 2 (-1) := rfl

/-- Glue `0` points east. -/
theorem pathB_signed_zero : SignedAt pathB .positive 0 := by
  simp [SignedAt, pos2, AxisSign.coefficient]

/-- The first selected glue, `i = 7`, points east. -/
theorem pathB_signed_seven : SignedAt pathB .positive 7 := by
  simp [SignedAt, pos2, AxisSign.coefficient]

/-- The second selected glue, `j = 8`, points east. -/
theorem pathB_signed_eight : SignedAt pathB .positive 8 := by
  simp [SignedAt, pos2, AxisSign.coefficient]

/-- The selected glue at `i = 7` is south-visible relative to the whole path. -/
theorem pathB_visible_seven : VisibleAt pathB 7 := by
  have hh := pathB_signed_seven.horizontalAt
  unfold VisibleAt
  rw [visible_south_iff (pathObstacles pathB)
    (fun s hs => pathB.adjacent_of_mem_bonds hs) hh]
  rintro b hb ⟨r, hr, hbr⟩
  obtain ⟨k, hk, rfl⟩ := pathB.mem_bonds_iff.mp hb
  rw [← pathB.vertexAt_eq (by omega), ← pathB.vertexAt_eq hk] at hbr
  have hk' : k ≤ 8 := by
    rw [pathB_length] at hk
    omega
  interval_cases k <;>
    simp_all [HorizontalAt, bondColumn, pos2] <;> omega

/-- The selected glue at `j = 8` is south-visible relative to the whole path. -/
theorem pathB_visible_eight : VisibleAt pathB 8 := by
  have hh := pathB_signed_eight.horizontalAt
  unfold VisibleAt
  rw [visible_south_iff (pathObstacles pathB)
    (fun s hs => pathB.adjacent_of_mem_bonds hs) hh]
  rintro b hb ⟨r, hr, hbr⟩
  obtain ⟨k, hk, rfl⟩ := pathB.mem_bonds_iff.mp hb
  rw [← pathB.vertexAt_eq (by omega), ← pathB.vertexAt_eq hk] at hbr
  have hk' : k ≤ 8 := by
    rw [pathB_length] at hk
    omega
  interval_cases k <;>
    simp_all [HorizontalAt, bondColumn, pos2] <;> omega

/-- The selected pair satisfies the positional hypotheses of the repaired east theorem. -/
theorem pathB_selected_hypotheses :
    (7 : ℕ) < 8 ∧
      8 + 1 < pathB.vertices.length ∧
      SignedAt pathB .positive 7 ∧
      SignedAt pathB .positive 8 ∧
      VisibleAt pathB 7 ∧
      VisibleAt pathB 8 ∧
      (pathB.vertexAt 7) 0 < (pathB.vertexAt 8) 0 := by
  refine ⟨by norm_num, by simp, pathB_signed_seven, pathB_signed_eight,
    pathB_visible_seven, pathB_visible_eight, ?_⟩
  norm_num [pos2]

/-! ## Glue 0: visible in the printed prefix, invisible in the whole path -/

/-- Glue `0` is south-visible relative to the prefix `P[0..8]`.

`pumpObstacles pathB.vertexAt 8` contains precisely bonds `0,...,7`; in
particular it does not contain the final lower bond `P₈P₉`. -/
theorem pathB_prefix_visible_zero :
    VisibleFrom (pumpObstacles pathB.vertexAt 8) south
      (pathB.vertexAt 0) (pathB.vertexAt 1) := by
  have hO : ∀ s ∈ pumpObstacles pathB.vertexAt 8, Adjacent s.1 s.2 := by
    rintro s ⟨k, hk, rfl⟩
    exact pathB.adjacent_vertexAt (by
      rw [pathB_length]
      omega)
  rw [visible_south_iff (pumpObstacles pathB.vertexAt 8) hO
    pathB_signed_zero.horizontalAt]
  rintro b ⟨k, hk, rfl⟩ ⟨r, hr, hbr⟩
  have hk' : k ≤ 7 := by omega
  interval_cases k <;>
    simp_all [HorizontalAt, bondColumn, pos2] <;> omega

/-- Glue `0` is *not* visible relative to all of `P`: the final bond `P₈P₉`
is in the same column at row `-1`, below glue `0` at row `1`. -/
theorem pathB_not_visible_zero : ¬VisibleAt pathB 0 := by
  have hh := pathB_signed_zero.horizontalAt
  unfold VisibleAt
  rw [visible_south_iff (pathObstacles pathB)
    (fun s hs => pathB.adjacent_of_mem_bonds hs) hh]
  intro h
  have hb : (pathB.vertexAt 8, pathB.vertexAt 9) ∈ pathObstacles pathB :=
    pathB.bond_vertexAt (by simp)
  exact h _ hb ⟨-1, by norm_num [pos2], by
    simpa [bondColumn, pos2] using pathB_signed_eight.horizontalAt⟩

/-- The other protected-bond hypothesis of VIS3′ also fails:
`x(P₀) = x(P₈) = 1`, rather than `x(P₀) < x(P₈)`. -/
theorem pathB_protected_column_order_fails :
    ¬(pathB.vertexAt 0) 0 < (pathB.vertexAt 8) 0 := by
  norm_num [pos2]

/-- Exactly the four protected-bond hypotheses supplied to the east theorem
`pump_keeps_visible` after its selected pair and pump prefix have been fixed. -/
def VIS3PrimeProtectedHypotheses
    (P : LatticePath 2) (j t : ℕ) : Prop :=
  t < j ∧
    SignedAt P .positive t ∧
    VisibleAt P t ∧
    (P.vertexAt t) 0 < (P.vertexAt j) 0

/-- The counterexample is outside the repaired VIS3′ theorem's domain. -/
theorem pathB_not_VIS3Prime :
    ¬VIS3PrimeProtectedHypotheses pathB 8 0 := by
  rintro ⟨-, -, hvis, -⟩
  exact pathB_not_visible_zero hvis

/-- Glue `0` belongs to `V⁺_(P[0..8])`. -/
theorem pathB_prefix_zero_mem : 0 ∈ VPlus pathB.vertexAt 8 := by
  refine ⟨by norm_num, ?_, pathB_prefix_visible_zero⟩
  simpa [EastAt, SignedAt, AxisSign.coefficient] using pathB_signed_zero

/-! ## The actual positional pump between 7 and 8 -/

/-- The canonical positional pump between `i = 7` and `j = 8`. -/
def pumpB (n : ℕ) : Position 2 := pathB.pumpPos 7 8 n

/-- The pump agrees with `P` through index `8`. -/
theorem pumpB_prefix : ∀ v ≤ 8, pumpB v = pathB.vertexAt v := by
  intro v hv
  simpa [pumpB] using
    pathB.pumpPos_prefix (i := 7) (j := 8) (n := v) (by norm_num) hv

/-- The pump has period one with displacement `P₈-P₇ = (1,0)`. -/
theorem pumpB_period :
    ∀ v, 7 ≤ v →
      pumpB (v + (8 - 7)) =
        Position.translate (pathB.vertexAt 8 - pathB.vertexAt 7) (pumpB v) := by
  intro v hv
  simpa [pumpB] using
    pathB.pumpPos_period (i := 7) (j := 8) (by norm_num) v hv

/-- Equal orientation at `7` and `8` gives `q₉ = P₉ = (2,-1)`. -/
theorem pumpB_nine : pumpB 9 = pathB.vertexAt 9 := by
  exact pump_succ_j pathB (i := 7) (j := 8) (q := pumpB)
    (by norm_num) pumpB_prefix pumpB_period
    pathB_signed_seven pathB_signed_eight

/-- The pump and the original path agree at every index through `9`. -/
theorem pumpB_eq_path_through_nine (v : ℕ) (hv : v ≤ 9) :
    pumpB v = pathB.vertexAt v := by
  by_cases h8 : v ≤ 8
  · exact pumpB_prefix v h8
  · have hv9 : v = 9 := by omega
    subst v
    exact pumpB_nine

/-- The finite pump prefix `q[0..9]` is simple. -/
theorem pumpB_simple_nine :
    ∀ u ≤ 9, ∀ v ≤ 9, pumpB u = pumpB v → u = v := by
  intro u hu v hv huv
  rw [pumpB_eq_path_through_nine u hu,
    pumpB_eq_path_through_nine v hv] at huv
  exact pathB.vertexAt_inj (by simp; omega) (by simp; omega) huv

/-- Up to endpoint `9`, the pump obstacle set is exactly the obstacle set of
`pathB`. -/
theorem pumpB_obstacles_nine :
    pumpObstacles pumpB 9 = pathObstacles pathB := by
  ext s
  constructor
  · rintro ⟨v, hv, rfl⟩
    change (pumpB v, pumpB (v + 1)) ∈ pathB.bonds
    rw [pumpB_eq_path_through_nine v (by omega),
      pumpB_eq_path_through_nine (v + 1) hv]
    exact pathB.bond_vertexAt (by simp; omega)
  · intro hs
    change s ∈ pathB.bonds at hs
    obtain ⟨v, hv, rfl⟩ := pathB.mem_bonds_iff.mp hs
    have hv0 : v ≤ 9 := by
      rw [pathB_length] at hv
      omega
    have hv1 : v + 1 ≤ 9 := by
      rw [pathB_length] at hv
      omega
    refine ⟨v, hv1, ?_⟩
    rw [pumpB_eq_path_through_nine v hv0,
      pumpB_eq_path_through_nine (v + 1) hv1,
      pathB.vertexAt_eq (by omega), pathB.vertexAt_eq hv]

/-- The pump prefix hides its first bond. -/
theorem pumpB_hidden_zero :
    ¬VisibleFrom (pumpObstacles pumpB 9) south (pumpB 0) (pumpB 1) := by
  rw [pumpB_obstacles_nine, pumpB_prefix 0 (by norm_num),
    pumpB_prefix 1 (by norm_num)]
  simpa only [VisibleAt] using pathB_not_visible_zero

/-- Once the finite witness prefix hides glue `0`, every larger obstacle set —
in particular the maximal assemblable pump prefix — hides it as well. -/
theorem pumpB_hidden_zero_of_contains {O : Set Segment}
    (hO : pumpObstacles pumpB 9 ⊆ O) :
    ¬VisibleFrom O south (pumpB 0) (pumpB 1) := by
  intro hvis
  apply pumpB_hidden_zero
  intro s hs x hx
  exact hvis s (hO hs) x hx

/-- Therefore glue `0` does not belong to `V⁺_(q[0..9])`. -/
theorem pumpB_zero_not_mem : 0 ∉ VPlus pumpB 9 := by
  intro h
  exact pumpB_hidden_zero h.2.2

/-! ## Refutation -/

/-- Kernel-checked refutation of the positional printed containment. -/
theorem lemma55_printed_false : ¬Lemma55Printed := by
  intro h
  have hsub : VPlus pathB.vertexAt 8 ⊆ VPlus pumpB 9 :=
    h pathB 7 8 pumpB 9
      (by norm_num)
      (by simp)
      pathB_signed_seven
      pathB_signed_eight
      pathB_visible_seven
      pathB_visible_eight
      pumpB_prefix
      pumpB_period
      (by norm_num)
      pumpB_simple_nine
  exact pumpB_zero_not_mem (hsub pathB_prefix_zero_mem)

end Errata
end MW17
end Tile
