/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Planar.Polygon

/-!
# MW17: visibility survives pumping (VIS3′ core)

Plan §7.10 row `MW17/PumpVisibility` (contract: *position-only; no REP or simulation
hypothesis*), node VIS3′ (core form).  Paper proof: D r04 C.1 ("A geometric transfer
lemma"), checked by P r05 D1; formalization target D14 (D's finite-prefix global-minimum
polygon, `Geometry/Planar/Polygon`, GEO5); frozen one-line statement PLAN §7.8 row 37.

**Statement (east case, `pump_keeps_visible`).**  Let `P` be a finite simple lattice path,
`i < j`, `j + 1 < |P|`, with east bonds `g_i = P_i P_(i+1)` and `g_j = P_j P_(j+1)`, both
south-visible in the whole of `P`, and `Δ = P_j − P_i` with `Δ_x > 0`.  Let `q` satisfy the
positional pump equations (`q_v = P_v` for `v ≤ j`; `q_(v+d) = q_v + Δ` for `v ≥ i`,
`d = j − i`) and let `Q = q[0..K]`, `K ≥ j`, be simple.  Then every east bond `g_t`,
`t < j`, south-visible in the whole of `P` with `x(m_t) < x(m_j)`, is south-visible relative
to the bonds of `Q` (`pumpObstacles q K`).

**Proof (D r04 C.1).**  A bond `q_v q_(v+1)` with `v ≤ j` is a bond of `P` (`q_(j+1) = P_(j+1)`
because both selected bonds point east), so it does not hide `g_t`.  Suppose a suffix bond
`q_k q_(k+1)`, `k ≥ j + 1`, hides `g_t`.  Build the GEO5 polygon Γ for `Q` (wall at the
global minimum of `x` over `P[0..j]`, baseline below `Q`).  By GEO5 (vi) the suffix walk first
meets Γ at a horizontal suffix bond `q_b q_(b+1)`, `j + 1 ≤ b < k`, in the column of `g_j`,
strictly between the baseline and `g_j`, and every earlier suffix point is off Γ with parity
zero.  Rewind one period: `b' = b − d > i`, and `q_b = q_(b') + Δ`, `q_(b+1) = q_(b'+1) + Δ`, so
`q_(b') q_(b'+1)` is horizontal in the column of `g_i`, strictly below `g_i`.  If `b' ≤ j` it is
a bond of `P` hiding `g_i`, against the visibility of `g_i`.  If `b' ≥ j + 1`, its midpoint is an
earlier suffix point lying on the open downward ray of `g_i` above the baseline, which has
parity one by GEO5 (ii) (`t = i`, `x(m_i) < x(m_j)` from `Δ_x > 0`): contradiction with parity
zero.  No tile type, label, seed, maximality or later-high witness is used.

**West case (`pump_keeps_visible_west`).**  Mirror image: west bonds `g_i`, `g_j`, `Δ_x < 0`,
west `g_t` with `x(m_t) > x(m_j)`.  Obtained from the east case by the VIS4 reflection
`x ↦ −x` of the whole positional data (`LatticePath.reflect 0`, `visible_signTransport`); no
fixed-inventory reflection is involved.

## Exported declarations (plan §7.10 row `MW17/PumpVisibility`)

* `Tile.MW17.pumpObstacles`, `Tile.MW17.mem_pumpObstacles` — the bonds of `q[0..K]` as an
  obstacle set [VIS3′ interface].
* `Tile.MW17.pump_succ_j_east` — `q_(j+1) = P_(j+1)` for east selected bonds [VIS3′, VIS3e].
* `Tile.MW17.pump_keeps_visible` — **VIS3′ core** (east).
* `Tile.MW17.reflect_vertexAt`, `Tile.MW17.pumpObstacles_reflect` — reflection adapters.
* `Tile.MW17.pump_keeps_visible_west` — **VIS3′ core**, mirror for west bonds.
* Non-vacuity: `Tile.MW17.PumpVisibilityExample.example_keeps_visible` — the straight path
  `(0,0),(1,0),(2,0)` with `i = 0`, `j = 1`, pumped to `q_v = (v, 0)` and `K = 3`, protected
  `t = 0`.
-/

namespace Tile
namespace MW17

open Geometry Geometry.Planar

/-- The bonds of the pump prefix `q[0..K]`, as an obstacle set. -/
def pumpObstacles (q : ℕ → Position 2) (K : ℕ) : Set Segment :=
  {s | ∃ v, v + 1 ≤ K ∧ s = (q v, q (v + 1))}

theorem mem_pumpObstacles {q : ℕ → Position 2} {K : ℕ} {s : Segment} :
    s ∈ pumpObstacles q K ↔ ∃ v, v + 1 ≤ K ∧ s = (q v, q (v + 1)) := Iff.rfl

/-- For east bonds `g_i`, `g_j`, the first pumped position is `q_(j+1) = P_(j+1)`. -/
theorem pump_succ_j_east (P : LatticePath 2) {i j : ℕ} (hij : i < j)
    (east_i : (P.vertexAt (i + 1)) 0 = (P.vertexAt i) 0 + 1 ∧
      (P.vertexAt (i + 1)) 1 = (P.vertexAt i) 1)
    (east_j : (P.vertexAt (j + 1)) 0 = (P.vertexAt j) 0 + 1 ∧
      (P.vertexAt (j + 1)) 1 = (P.vertexAt j) 1)
    {q : ℕ → Position 2} (q_prefix : ∀ v ≤ j, q v = P.vertexAt v)
    (q_period : ∀ v, i ≤ v →
      q (v + (j - i)) = Position.translate (P.vertexAt j - P.vertexAt i) (q v)) :
    q (j + 1) = P.vertexAt (j + 1) := by
  have h := q_period (i + 1) (by omega)
  rw [show i + 1 + (j - i) = j + 1 by omega, q_prefix (i + 1) (by omega)] at h
  rw [h]
  apply position2_ext <;> simp only [Position.translate_apply, Pi.sub_apply] <;> omega

/-- **VIS3′ core (east; D r04 C.1).**  For a simple lattice path `P`, east bonds `g_i`, `g_j`
(`i < j`) south-visible in `P`, `Δ_x > 0`, a position sequence `q` with the positional pump
equations and a simple prefix `q[0..K]`, `K ≥ j`: every east bond `g_t`, `t < j`, south-visible
in `P` with `x(m_t) < x(m_j)`, is south-visible relative to the bonds of `q[0..K]`. -/
theorem pump_keeps_visible (P : LatticePath 2) {i j : ℕ} (hij : i < j)
    (hj : j + 1 < P.vertices.length)
    (east_i : (P.vertexAt (i + 1)) 0 = (P.vertexAt i) 0 + 1 ∧
      (P.vertexAt (i + 1)) 1 = (P.vertexAt i) 1)
    (east_j : (P.vertexAt (j + 1)) 0 = (P.vertexAt j) 0 + 1 ∧
      (P.vertexAt (j + 1)) 1 = (P.vertexAt j) 1)
    (vis_i : VisibleFrom (pathObstacles P) south (P.vertexAt i) (P.vertexAt (i + 1)))
    (vis_j : VisibleFrom (pathObstacles P) south (P.vertexAt j) (P.vertexAt (j + 1)))
    (dx_pos : (P.vertexAt i) 0 < (P.vertexAt j) 0)
    (q : ℕ → Position 2) (q_prefix : ∀ v ≤ j, q v = P.vertexAt v)
    (q_period : ∀ v, i ≤ v →
      q (v + (j - i)) = Position.translate (P.vertexAt j - P.vertexAt i) (q v))
    {K : ℕ} (hK : j ≤ K) (q_simple : ∀ u ≤ K, ∀ v ≤ K, q u = q v → u = v)
    {t : ℕ} (ht : t < j)
    (east_t : (P.vertexAt (t + 1)) 0 = (P.vertexAt t) 0 + 1 ∧
      (P.vertexAt (t + 1)) 1 = (P.vertexAt t) 1)
    (vis_t : VisibleFrom (pathObstacles P) south (P.vertexAt t) (P.vertexAt (t + 1)))
    (hxt : (P.vertexAt t) 0 < (P.vertexAt j) 0) :
    VisibleFrom (pumpObstacles q K) south (P.vertexAt t) (P.vertexAt (t + 1)) := by
  have hqj1 := pump_succ_j_east P hij east_i east_j q_prefix q_period
  -- bonds of `q` up to index `j` are bonds of `P`
  have hbondP : ∀ v ≤ j, (q v, q (v + 1)) ∈ pathObstacles P := by
    intro v hv
    have h2 : q (v + 1) = P.vertexAt (v + 1) := by
      rcases Nat.lt_or_ge v j with h | h
      · exact q_prefix (v + 1) h
      · rw [show v = j by omega]; exact hqj1
    rw [q_prefix v hv, h2]
    exact P.bond_vertexAt (by omega)
  intro s hs x hx hseg
  obtain ⟨v, hvK, rfl⟩ := hs
  rcases Nat.lt_or_ge j v with hv | hv
  swap
  · exact vis_t _ (hbondP v hv) x hx hseg
  -- a suffix bond hides `g_t`: build the GEO5 polygon
  obtain ⟨a, ha, hamin⟩ := exists_globalMin P j
  obtain ⟨Y, hY⟩ := exists_baseline q K
  let D : PumpPolygonData :=
    { P := P, i := i, j := j, hij := hij, hj := hj, east_i := east_i, east_j := east_j,
      vis_j := vis_j, dx_pos := dx_pos, q := q, q_prefix := q_prefix, q_period := q_period,
      K := K, hK := by omega, q_simple := q_simple, a := a, a_le := ha, a_min := hamin,
      Y := Y, Y_low := hY }
  have hht : HorizontalAt (P.vertexAt t, P.vertexAt (t + 1)) ((P.vertexAt t) 0)
      ((P.vertexAt t) 1) := ⟨rfl, east_t.2, Or.inl ⟨rfl, east_t.1⟩⟩
  obtain ⟨r, hr, hh⟩ := (southRay_hits_iff hht (D.q_adj v)).mp ⟨x, hx, hseg⟩
  obtain ⟨b, hb1, hbk, hbh, -, hbyj, -, hpre⟩ :=
    D.first_crossing ht east_t vis_t hxt (k := v) hv (by change v + 1 ≤ K; omega) hh hr
  change j + 1 ≤ b at hb1
  -- rewind one period
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + (j - i) := ⟨b - (j - i), by omega⟩
  have hb'i : i ≤ b' := by omega
  have hq0 := congrFun (q_period b' hb'i) 0
  have hq1 := congrFun (q_period b' hb'i) 1
  have hq0' := congrFun (q_period (b' + 1) (by omega)) 0
  have hq1' := congrFun (q_period (b' + 1) (by omega)) 1
  rw [show b' + 1 + (j - i) = b' + (j - i) + 1 by omega] at hq0' hq1'
  simp only [Position.translate_apply, Pi.sub_apply] at hq0 hq1 hq0' hq1'
  obtain ⟨-, hbh2, hbh3⟩ := hbh
  dsimp only at hbh2 hbh3
  change (q (b' + (j - i))) 1 < (P.vertexAt j) 1 at hbyj
  change (q (b' + (j - i) + 1)) 1 = (q (b' + (j - i))) 1 at hbh2
  change ((q (b' + (j - i))) 0 = (P.vertexAt j) 0 ∧
      (q (b' + (j - i) + 1)) 0 = (P.vertexAt j) 0 + 1) ∨
    ((q (b' + (j - i))) 0 = (P.vertexAt j) 0 + 1 ∧
      (q (b' + (j - i) + 1)) 0 = (P.vertexAt j) 0) at hbh3
  have hh' : HorizontalAt (q b', q (b' + 1)) ((P.vertexAt i) 0) ((q b') 1) := by
    refine ⟨rfl, ?_, ?_⟩
    · dsimp only; omega
    · dsimp only; omega
  have hr' : (q b') 1 < (P.vertexAt i) 1 := by omega
  have hhi : HorizontalAt (P.vertexAt i, P.vertexAt (i + 1)) ((P.vertexAt i) 0)
      ((P.vertexAt i) 1) := ⟨rfl, east_i.2, Or.inl ⟨rfl, east_i.1⟩⟩
  rcases Nat.lt_or_ge j b' with hb'j | hb'j
  · -- an earlier suffix point on the protected ray of `g_i`: parity one against parity zero
    have hmid := D.tailPt_mid (k := b') hb'j hh'
    have hzero := (hpre (4 * (b' - (j + 1)) + 2)
      (by change _ < 4 * (b' + (j - i) - (j + 1)) + 2; omega)).2
    rw [hmid] at hzero
    have hYb := D.Y_low b' (by change b' ≤ K; omega)
    change Y + 2 ≤ (q b') 1 at hYb
    have hone := D.ray_parity (t := i) hij east_i vis_i dx_pos (h := 4 * (q b') 1)
      (by change 4 * Y < 4 * (q b') 1; omega)
      (by change 4 * (q b') 1 < 4 * (P.vertexAt i) 1; omega)
    change D.polygon.vertexParity (4 * (P.vertexAt i) 0 + 2, 4 * (q b') 1) = 1 at hone
    rw [hone] at hzero
    exact absurd hzero (by decide)
  · -- a bond of `P` hiding `g_i`
    obtain ⟨x', hx', hseg'⟩ :=
      (southRay_hits_iff hhi (D.q_adj b')).mpr ⟨(q b') 1, hr', hh'⟩
    exact vis_i _ (hbondP b' hb'j) x' hx' hseg'

/-! ### West case by reflection -/

/-- Vertex access commutes with the reflection of a lattice path. -/
theorem reflect_vertexAt (k : Fin 2) (P : LatticePath 2) (s : ℕ) :
    (LatticePath.reflect k P).vertexAt s = reflectPosition k (P.vertexAt s) := by
  have h0 : reflectPosition k (0 : Position 2) = 0 := by
    funext a
    fin_cases k <;> fin_cases a <;> simp [reflectPosition]
  unfold LatticePath.vertexAt
  rw [LatticePath.reflect, LatticePath.map_vertices]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P.vertices[s]? <;> simp [h0]

/-- The reflected pump obstacles are the obstacles of the reflected sequence. -/
theorem pumpObstacles_reflect (k : Fin 2) (q : ℕ → Position 2) (K : ℕ) :
    pumpObstacles (fun v => reflectPosition k (q v)) K =
      reflectSegment k '' pumpObstacles q K := by
  ext s
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(q v, q (v + 1)), ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨s0, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, rfl⟩

/-- **VIS3′ core (west; mirror of `pump_keeps_visible`).**  West bonds `g_i`, `g_j`
south-visible in `P`, `Δ_x < 0`, the positional pump equations and a simple prefix
`q[0..K]`, `K ≥ j`: every west bond `g_t`, `t < j`, south-visible in `P` with
`x(m_t) > x(m_j)`, is south-visible relative to the bonds of `q[0..K]`. -/
theorem pump_keeps_visible_west (P : LatticePath 2) {i j : ℕ} (hij : i < j)
    (hj : j + 1 < P.vertices.length)
    (west_i : (P.vertexAt (i + 1)) 0 = (P.vertexAt i) 0 - 1 ∧
      (P.vertexAt (i + 1)) 1 = (P.vertexAt i) 1)
    (west_j : (P.vertexAt (j + 1)) 0 = (P.vertexAt j) 0 - 1 ∧
      (P.vertexAt (j + 1)) 1 = (P.vertexAt j) 1)
    (vis_i : VisibleFrom (pathObstacles P) south (P.vertexAt i) (P.vertexAt (i + 1)))
    (vis_j : VisibleFrom (pathObstacles P) south (P.vertexAt j) (P.vertexAt (j + 1)))
    (dx_neg : (P.vertexAt j) 0 < (P.vertexAt i) 0)
    (q : ℕ → Position 2) (q_prefix : ∀ v ≤ j, q v = P.vertexAt v)
    (q_period : ∀ v, i ≤ v →
      q (v + (j - i)) = Position.translate (P.vertexAt j - P.vertexAt i) (q v))
    {K : ℕ} (hK : j ≤ K) (q_simple : ∀ u ≤ K, ∀ v ≤ K, q u = q v → u = v)
    {t : ℕ} (ht : t < j)
    (west_t : (P.vertexAt (t + 1)) 0 = (P.vertexAt t) 0 - 1 ∧
      (P.vertexAt (t + 1)) 1 = (P.vertexAt t) 1)
    (vis_t : VisibleFrom (pathObstacles P) south (P.vertexAt t) (P.vertexAt (t + 1)))
    (hxt : (P.vertexAt j) 0 < (P.vertexAt t) 0) :
    VisibleFrom (pumpObstacles q K) south (P.vertexAt t) (P.vertexAt (t + 1)) := by
  set P' := LatticePath.reflect 0 P with hP'
  have hv : ∀ s, P'.vertexAt s = reflectPosition 0 (P.vertexAt s) := reflect_vertexAt 0 P
  have hc0 : ∀ p : Position 2, reflectPosition 0 p 0 = -p 0 :=
    fun p => (reflectPosition_zero_apply p).1
  have hc1 : ∀ p : Position 2, reflectPosition 0 p 1 = p 1 :=
    fun p => (reflectPosition_zero_apply p).2
  have hsouth : reflectDirection 0 south = south := reflectDirection_zero_east.2.2.2
  have hvis : ∀ s, VisibleFrom (pathObstacles P) south (P.vertexAt s) (P.vertexAt (s + 1)) →
      VisibleFrom (pathObstacles P') south (P'.vertexAt s) (P'.vertexAt (s + 1)) := by
    intro s h
    rw [hv, hv, hP', obstacles_reflect, ← hsouth]
    exact (visible_signTransport 0 _ _ _ _).mpr h
  have hlen : P'.vertices.length = P.vertices.length := by
    simp [hP', LatticePath.reflect, LatticePath.map_vertices]
  have heast : ∀ s, (P.vertexAt (s + 1)) 0 = (P.vertexAt s) 0 - 1 ∧
      (P.vertexAt (s + 1)) 1 = (P.vertexAt s) 1 →
      (P'.vertexAt (s + 1)) 0 = (P'.vertexAt s) 0 + 1 ∧
        (P'.vertexAt (s + 1)) 1 = (P'.vertexAt s) 1 := by
    intro s h
    rw [hv, hv, hc0, hc0, hc1, hc1]
    omega
  set q' : ℕ → Position 2 := fun v => reflectPosition 0 (q v) with hq'
  have hq'prefix : ∀ v ≤ j, q' v = P'.vertexAt v := by
    intro v hvj
    rw [hv]
    show reflectPosition 0 (q v) = _
    rw [q_prefix v hvj]
  have hq'period : ∀ v, i ≤ v →
      q' (v + (j - i)) = Position.translate (P'.vertexAt j - P'.vertexAt i) (q' v) := by
    intro v hvi
    show reflectPosition 0 (q (v + (j - i))) = Position.translate _ (reflectPosition 0 (q v))
    rw [q_period v hvi, hv, hv]
    apply position2_ext <;>
      simp only [Position.translate_apply, Pi.sub_apply, hc0, hc1] <;> ring
  have hq'simple : ∀ u ≤ K, ∀ v ≤ K, q' u = q' v → u = v := by
    intro u hu v hvK h
    exact q_simple u hu v hvK (reflectPosition_injective 0 h)
  have key := pump_keeps_visible P' hij (by rw [hlen]; exact hj) (heast i west_i)
    (heast j west_j) (hvis i vis_i) (hvis j vis_j)
    (by rw [hv, hv, hc0, hc0]; omega) q' hq'prefix hq'period hK hq'simple ht
    (heast t west_t) (hvis t vis_t) (by rw [hv, hv, hc0, hc0]; omega)
  rw [hv, hv, show q' = fun v => reflectPosition 0 (q v) from rfl, pumpObstacles_reflect,
    ← hsouth] at key
  exact (visible_signTransport 0 _ _ _ _).mp key

/-! ### Non-vacuity -/

namespace PumpVisibilityExample

/-- The straight path `(0,0) → (1,0) → (2,0)` (GEO5's example path). -/
abbrev P : LatticePath 2 := PolygonExample.exPath

/-- The pump sequence `q_v = (v, 0)` for `i = 0`, `j = 1`. -/
def q (v : ℕ) : Position 2 := pos2 v 0

theorem q_prefix : ∀ v ≤ 1, q v = P.vertexAt v := by
  intro v hv
  interval_cases v
  · rw [PolygonExample.exPath_v0]; rfl
  · rw [PolygonExample.exPath_v1]; rfl

/-- VIS3′ core applies: the bond `g_0` stays south-visible in the pump prefix `q[0..3]`. -/
theorem example_keeps_visible :
    VisibleFrom (pumpObstacles q 3) south (P.vertexAt 0) (P.vertexAt (0 + 1)) := by
  have hv0 := PolygonExample.exPath_v0
  have hv1 := PolygonExample.exPath_v1
  have hv2 := PolygonExample.exPath_v2
  have hvis : ∀ s, s ≤ 1 →
      VisibleFrom (pathObstacles P) south (P.vertexAt s) (P.vertexAt (s + 1)) := by
    intro s hs
    have hh : HorizontalAt (P.vertexAt s, P.vertexAt (s + 1)) (P.vertexAt s 0)
        (P.vertexAt s 1) := by
      interval_cases s <;> simp [HorizontalAt, hv0, hv1, hv2, pos2]
    rw [visible_south_iff (pathObstacles P) (fun s hs => P.adjacent_of_mem_bonds hs) hh]
    intro b hb ⟨r, hr, hbr⟩
    obtain ⟨k, hk, rfl⟩ := P.mem_bonds_iff.mp hb
    have hlen : P.vertices.length = 3 := rfl
    rw [← P.vertexAt_eq (by omega), ← P.vertexAt_eq hk] at hbr
    obtain ⟨h1, -, -⟩ := hbr
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl <;> interval_cases s <;>
      simp [hv0, hv1, hv2, pos2] at h1 hr <;> omega
  refine pump_keeps_visible P (i := 0) (j := 1) (by norm_num) (by decide)
    ?_ ?_ (hvis 0 (by norm_num)) (hvis 1 le_rfl) ?_ q q_prefix ?_ (K := 3) (by norm_num) ?_
    (t := 0) (by norm_num) ?_ (hvis 0 (by norm_num)) ?_
  · simp [hv0, hv1, pos2]
  · simp [hv1, hv2, pos2]
  · simp [hv0, hv1, pos2]
  · intro v _
    apply position2_ext <;> simp [q, pos2, hv0, hv1, Position.translate_apply] <;> ring
  · intro u _ v _ h
    have := congrFun h 0
    simp [q, pos2] at this
    exact this
  · simp [hv0, hv1, pos2]
  · simp [hv0, hv1, pos2]

end PumpVisibilityExample

end MW17
end Tile
