/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Workspace
import Tile.ATAM.Paths.PumpCertificate
import Mathlib.Tactic.Linarith

/-!
# MRW20 Claim 3.11: a shield with `j = k` pumps (row 30)

MRW20 PLAN v10 §2 row **30** (Claim 3.11, mrw. 1261–1280).  For a shield `(i, j, j)` the
translated ray `l^j + P_jP_i` starts at `l^i(0)`, so condition 3 of Definition 7 makes glue
`i` visible from the north against `E[P_{i..j}]`, while glue `j = k` is visible from both
sides against `O(P,σ)`.  Hence:

* `P_{i+1..j}` lies in the strip `x_i + 1 ≤ x ≤ x_j` (no bond of `P_{i+1..j}` crosses either
  glue column, `strip_lo`, `strip_hi`);
* every seed tile and every tile of `P_{0..j}` has `x ≤ x_j` (no segment of `O(P,σ)` other than
  glue `j` crosses the glue column of `j`, `seed_le`);
* so the copies `P_{i+1..j} + c·P_iP_j` occupy disjoint column ranges, the copies `c ≥ 1` avoid
  the seed and `P_{0..i}`, and `pumpCertificate_ray` (B3) gives the seed-anchored pump ray at the
  specified pair `(i, j)`; the seam `P_j`/`P_{i+1}` is the common east glue (`same_glue`).

Module map §5.2 (`MRW20/JK`).
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-- The `x`-coordinate of a point of the copy `B_c` of the pump word. -/
theorem pumpBlock_x {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law)
    {i j : ℕ} (hij : i < j) (hj : j < P.nodes.length) {c : ℕ} {x : Position 2}
    (hx : x ∈ P.pumpBlock i j hij hj c) :
    ∃ ρ < j - i, x 0 = pathPos P (i + 1 + ρ) 0 + c * (pathPos P j 0 - pathPos P i 0) := by
  obtain ⟨ρ, hρ, rfl⟩ := hx
  refine ⟨ρ, hρ, ?_⟩
  rw [P.pumpWord_eq i j hij hj c ρ hρ, pathPos_eq_getElem P (n := i + 1 + ρ) (by omega),
    pathPos_eq_getElem P hj, pathPos_eq_getElem P (n := i) (by omega)]
  simp only [Node.translate, Position.translate, TypedPath.pumpVector, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul]
  ring

section JK

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j : ℕ}

/-- No segment of `O(P,σ)` crosses the glue column of `j` except on the row of glue `j`
(for a shield `(i, j, j)`: glue `j` is visible from the south and from the north). -/
theorem IsShield.no_cross_j (h : IsShield S P i j j) {A B : Position 2}
    (hs : (A, B) ∈ obstacles S P)
    (hx : (A 0 = pathPos P j 0 ∧ B 0 = pathPos P j 0 + 1) ∨
      (A 0 = pathPos P j 0 + 1 ∧ B 0 = pathPos P j 0))
    (hAB : B 1 = A 1) : A 1 = pathPos P j 1 := by
  obtain ⟨-, hx1, hy1⟩ := (gluePoints_east_iff P j).mp h.east_j
  have hmid : SegmentHits (A, B) (scale4Midpoint A B) := hits_mid (obstacles_adjacent S P _ hs)
  rcases lt_trichotomy (A 1) (pathPos P j 1) with hlt | heq | hgt
  · exfalso
    exact h.vis_j.2 _ hs _ ((onOpenRay_south_iff _ _).mpr
      ⟨by simp only [scale4Midpoint]; omega, by simp only [scale4Midpoint]; omega⟩) hmid
  · exact heq
  · exfalso
    exact h.vis_k.2 _ hs _ ((onOpenRay_north_iff _ _).mpr
      ⟨by simp only [scale4Midpoint]; omega, by simp only [scale4Midpoint]; omega⟩) hmid

/-- No bond of `P_{i+1..j}` crosses the glue column of `i` (south: visibility of glue `i`;
north: condition 3 of Definition 7, the translated ray starting at `l^i(0)`; on the row:
simplicity). -/
theorem IsShield.no_cross_i (h : IsShield S P i j j) {n : ℕ} (hn1 : i + 1 ≤ n) (hn2 : n < j)
    (hx : (pathPos P n 0 = pathPos P i 0 ∧ pathPos P (n + 1) 0 = pathPos P i 0 + 1) ∨
      (pathPos P n 0 = pathPos P i 0 + 1 ∧ pathPos P (n + 1) 0 = pathPos P i 0)) : False := by
  have hk := h.lt_len
  obtain ⟨-, hxi, hyi⟩ := (gluePoints_east_iff P i).mp h.east_i
  obtain ⟨-, hxj, hyj⟩ := (gluePoints_east_iff P j).mp h.east_j
  have hadj := pathPos_adjacent P (a := n) (by omega)
  have hrow : pathPos P (n + 1) 1 = pathPos P n 1 := by
    rcases adjacent_coords hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
  have hmid := hits_mid hadj
  rcases lt_trichotomy (pathPos P n 1) (pathPos P i 1) with hlt | heq | hgt
  · exact h.vis_i.2 _ (pathObstacles_subset S P (bond_mem P (by omega))) _
      ((onOpenRay_south_iff _ _).mpr ⟨by simp only [scale4Midpoint]; omega,
        by simp only [scale4Midpoint]; omega⟩) hmid
  · rcases hx with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have := pathPos_inj P (a := n) (b := i) (by omega) (by omega) (position2_ext h0 heq)
      omega
    · have := pathPos_inj P (a := n + 1) (b := i) (by omega) (by omega)
        (position2_ext h1 (by omega))
      omega
  · refine h.clear n (by omega) hn2 _ ?_ hmid
    rw [onOpenRay_north_iff]
    simp only [shieldBase, glueMid, scale4Midpoint]
    constructor
    · show _ = _ + _
      omega
    · show _ + _ < _
      omega

/-- **Row 30, strip (west side).** `x_i + 1 ≤ x_n` for `i + 1 ≤ n ≤ j`. -/
theorem IsShield.strip_lo (h : IsShield S P i j j) :
    ∀ n, i + 1 ≤ n → n ≤ j → pathPos P i 0 + 1 ≤ pathPos P n 0 := by
  have hk := h.lt_len
  obtain ⟨-, hxi, -⟩ := (gluePoints_east_iff P i).mp h.east_i
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro _; omega
  | succ n hn ih =>
    intro hnj
    have ih' := ih (by omega)
    have hadj := pathPos_adjacent P (a := n) (by omega)
    by_contra hlt
    apply h.no_cross_i hn (by omega)
    rcases adjacent_coords hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega

/-- **Row 30, strip (east side).** `x_n ≤ x_j` for `n ≤ j`. -/
theorem IsShield.strip_hi (h : IsShield S P i j j) : ∀ n ≤ j, pathPos P n 0 ≤ pathPos P j 0 := by
  have hk := h.lt_len
  have hij := h.lt_ij
  obtain ⟨-, hxj, hyj⟩ := (gluePoints_east_iff P j).mp h.east_j
  have key : ∀ d, d ≤ j → pathPos P (j - d) 0 ≤ pathPos P j 0 := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have e : j - (d + 1) + 1 = j - d := by omega
      have hadj := pathPos_adjacent P (a := j - (d + 1)) (by omega)
      rw [e] at hadj
      by_contra hgt
      have hrow : pathPos P (j - d) 1 = pathPos P (j - (d + 1)) 1 := by
        rcases adjacent_coords hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
      have hmem : (pathPos P (j - (d + 1)), pathPos P (j - d)) ∈ obstacles S P := by
        have := pathObstacles_subset S P (bond_mem P (a := j - (d + 1)) (by omega))
        rw [e] at this; exact this
      have hy := h.no_cross_j hmem (by
        rcases adjacent_coords hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega)
        hrow
      have := pathPos_inj P (a := j - (d + 1)) (b := j + 1) (by omega) (by omega)
        (position2_ext (by
          rcases adjacent_coords hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega)
          (by omega))
      omega
  intro n hn
  have := key (j - n) (by omega)
  rwa [show j - (j - n) = n by omega] at this

/-- **Row 30, seed side.** Every seed tile has `x ≤ x_j`: the anchor segment and the seed–seed
segments do not cross the glue column of `j`. -/
theorem IsShield.seed_le (h : IsShield S P i j j) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) : ∀ x ∈ S.seed.support, x 0 ≤ pathPos P j 0 := by
  have hk := h.lt_len
  have hij := h.lt_ij
  obtain ⟨-, hxj, hyj⟩ := (gluePoints_east_iff P j).mp h.east_j
  have vac : ∀ n, n < P.nodes.length → pathPos P n ∉ S.seed.support := by
    intro n hn hs
    have hmem : pathNode P n ∈ P.nodes := by
      rw [pathNode_eq_getElem P hn]; exact List.getElem_mem hn
    exact hs (hP.vacant _ hmem)
  have hpar : parent.1 ∈ S.seed.support := by
    have h1 : S.seed parent.1 = some parent.2 := hP.parent_occupied
    show S.seed parent.1 ≠ none
    rw [h1]; exact Option.some_ne_none _
  have hadjPar : Adjacent (pathPos P 0) parent.1 := by
    obtain ⟨dir, hdir, -⟩ := hP.parent_step
    rw [pathPos_zero]; exact ⟨dir, hdir.symm⟩
  have hP0 := h.strip_hi 0 (Nat.zero_le _)
  have parLe : parent.1 0 ≤ pathPos P j 0 := by
    by_contra hgt
    have hrow : parent.1 1 = pathPos P 0 1 := by
      rcases adjacent_coords hadjPar with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
    have hy := h.no_cross_j (A := pathPos P 0) (B := parent.1)
      (Or.inr ⟨pathPos_zero P, hadjPar, hpar⟩)
      (by rcases adjacent_coords hadjPar with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega)
      hrow
    have := pathPos_inj P (a := 0) (b := j) (by omega) (by omega)
      (position2_ext (by
        rcases adjacent_coords hadjPar with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega) hy)
    omega
  have chain : ∀ x, Relation.ReflTransGen (RestrictedEdge Adjacent S.seed.support) parent.1 x →
      x 0 ≤ pathPos P j 0 := by
    intro x hr
    induction hr with
    | refl => exact parLe
    | @tail b c _ hbc ih =>
      obtain ⟨hb1, hc1, hadj⟩ := hbc
      by_contra hgt
      have hrow : (b 0 = pathPos P j 0 ∧ c 0 = pathPos P j 0 + 1) ∧ c 1 = b 1 := by
        rcases adjacent_coords hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
      have hy := h.no_cross_j (A := b) (B := c) (Or.inl (Or.inr ⟨hadj, hb1, hc1⟩))
        (Or.inl hrow.1) hrow.2
      have e : b = pathPos P j := position2_ext hrow.1.1 hy
      exact vac j (by omega) (by rw [← e]; exact hb1)
  exact fun x hx => chain x (S.seed_isAssembly.connected hpar hx)

/-- **Row 30 — Claim 3.11** (mrw. 1261–1280, repaired per S02/X12).  At temperature one, a
seed-anchored path with a shield `(i, j, k)` such that `j = k` pumps at the specified pair
`(i, j)` (pumping vector `P_iP_j`). -/
theorem IsShield.claim311 (htemperature : S.TemperatureOne) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) {k : ℕ} (h : IsShield S P i j k) (hjk : j = k) :
    ∃ hij : i < j, ∃ hj : j < P.nodes.length, PumpsAt S P i j hij hj := by
  subst hjk
  have hij := h.lt_ij
  have hk := h.lt_len
  have hj : j < P.nodes.length := by omega
  have hv := h.vector_east
  obtain ⟨-, hxi, hyi⟩ := (gluePoints_east_iff P i).mp h.east_i
  have hlo := h.strip_lo
  have hhi := h.strip_hi
  have hseed := h.seed_le hP
  refine ⟨hij, hj, ?_⟩
  have hei : Position.translate west.step (P.nodes[i + 1]'(by omega)).1 =
      (P.nodes[i]'(by omega)).1 := by
    rw [← pathPos_eq_getElem P (n := i + 1) (by omega), ← pathPos_eq_getElem P (n := i) (by omega)]
    apply position2_ext
    · simp [west, Direction.step, AxisSign.coefficient, Position.translate]; omega
    · simp [west, Direction.step, AxisSign.coefficient, Position.translate]; omega
  have hlab : (P.nodes[j]'hj).2 west.opposite = (P.nodes[i]'(by omega)).2 west.opposite := by
    have e := h.same_glue
    rw [pathNode_eq_getElem P (n := i) (by omega), pathNode_eq_getElem P hj] at e
    exact e.symm
  have blockLo : ∀ c x, x ∈ P.pumpBlock i j hij hj c →
      pathPos P i 0 + 1 + c * (pathPos P j 0 - pathPos P i 0) ≤ x 0 ∧
        x 0 ≤ pathPos P i 0 + (c + 1) * (pathPos P j 0 - pathPos P i 0) := by
    intro c x hx
    obtain ⟨ρ, hρ, e⟩ := pumpBlock_x P hij hj hx
    have l1 := hlo (i + 1 + ρ) (by omega) (by omega)
    have u1 := hhi (i + 1 + ρ) (by omega)
    constructor <;> nlinarith
  obtain ⟨R, hR, hanch, -⟩ := P.pumpCertificate_ray S htemperature hP i j hij hj west hei hlab
    (fun c c' hcc => by
      rw [Set.disjoint_left]
      intro x hx hx'
      have b1 := blockLo c x hx
      have b2 := blockLo c' x hx'
      have hc : (c : ℤ) + 1 ≤ c' := by exact_mod_cast hcc
      have := mul_le_mul_of_nonneg_right hc (show (0 : ℤ) ≤ pathPos P j 0 - pathPos P i 0 by omega)
      nlinarith)
    (fun c hc => by
      rw [Set.disjoint_left]
      intro x hx hxs
      have b1 := blockLo c x hx
      have hs := hseed x hxs
      have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
      have := mul_le_mul_of_nonneg_right hc' (show (0 : ℤ) ≤ pathPos P j 0 - pathPos P i 0 by omega)
      nlinarith)
    (fun c hc => by
      rw [Set.disjoint_left]
      intro x hx ⟨n, hn, hnx⟩
      have b1 := blockLo c x hx
      rw [P.pumpWord_of_le i j hij hj hn, ← pathPos_eq_getElem P (by omega)] at hnx
      have hs := hhi n (by omega)
      rw [hnx] at hs
      have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
      have := mul_le_mul_of_nonneg_right hc' (show (0 : ℤ) ≤ pathPos P j 0 - pathPos P i 0 by omega)
      nlinarith)
  exact ⟨parent, R, hR, hanch⟩

end JK

end MRW20
end Tile
