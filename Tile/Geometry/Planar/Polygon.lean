/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Planar.Visibility

/-!
# The canonical pump polygon (GEO5)

Plan §7.2 row `Geometry/Planar/Polygon` (global-prefix-minimum polygon; VIS3′ polygon, wall
at min x of `P[0..j]`; D14 closed 3–0) and §7.10 row `Geometry/Planar/Polygon`
(declaration `canonicalPump_polygon` [GEO5]; contract: *positional pump equations as data;
global prefix minimum, low baseline; typed adapter downstream*).  Paper proof: D r04 C.1
(lines 240–276: the geometric transfer lemma and its finite polygon), checked by P r05 D1 and
F r05 D1; frozen binders and conclusions D r08 C4 `canonicalPump_polygon`; round-9/10
qualifications (positional input, no Geometry → ATAM → Geometry cycle; minimum over all of
`P[0..j]`; explicit low baseline).

Data (`PumpPolygonData`): a finite simple position path `P`; `i < j < |P| − 1` with east
bonds `g_i`, `g_j`, `g_j` south-visible in the whole of `P`; `Δ = P_j − P_i`, `Δ_x > 0`; a
sequence `q` with the positional pump equations (`q_v = P_v`, `v ≤ j`;
`q_(v+d) = q_v + Δ`, `v ≥ i`) and `q[0..K]` simple, `K ≥ j + 1`; an index `a ≤ j` attaining
`x_min = min x(P[0..j])`; a baseline `Y` at least two below every vertex of `q[0..K]`.
`LatticePath.pumpPos` produces the pump equations for any `P` (`pumpPos_prefix`,
`pumpPos_period`); `exists_globalMin`, `exists_baseline` produce `a` and `Y`.

The polygon Γ (`PumpPolygonData.polygon`) on the common 4× microgrid
(`Geometry/Planar/Lattice`), with `A = (x_min − 2, y(P_a))`, `B = (x(m_j), Y)`:
`A → P_a`; the original arc `P[a..j]`; the half-edge `P_j → m_j`; the right wall `m_j → B`
(the downward `g_j`-ray); the bottom `B → (x_min − 2, Y)`; the left wall back to `A`.
"Inside" is the GEO1 dual-cell parity (`Geometry/Planar/CycleParity`); no Jordan or
two-component theorem is used or asserted.  The west case (`canonicalPump_polygon_west`) is
the VIS4 reflection `x ↦ -x` of the whole data (`LatticePath.reflect`, `visible_signTransport`)
followed by the east theorem; parity is transported off Γ (`ClosedWalk.vertexParity_reflectX`).

## Exported declarations (plan §7.10 row `Geometry/Planar/Polygon`, node GEO5)

* `Tile.Geometry.Planar.canonicalPump_polygon` — **GEO5**, bundled conclusions (i)–(vi).
* `Tile.Geometry.Planar.PumpPolygonData` — the GEO5 binders (positional pump data).
* `Tile.Geometry.Planar.PumpPolygonData.polygon`, `.vertex`, `.f1`–`.f6`, `.L4`, `.L5`,
  `.L6`, `.S1`–`.S6`, `.xm`, `.ya`, `.xj`, `.yj` — the six-piece cycle (GEO5 construction).
* `.polygon_isSimple` — GEO5 (i), with `.vertex_f1`–`.vertex_f6`, `.f1_step`–`.f6_step`,
  `.step`, `.closed`, `.vertex_cases`, `.visits_cases`, `.f2_eq`, `.f2_zero`, `.f2_end`,
  `.f3_eq`, `.f2_bounds`, `.f2_ne_f3`, `.f2_ne_f4`, `.f2_inj`, `.bond_eq_of_visible`,
  `.facts`, `.xm_le`, `.a_lt`, `.ylow_P`, `.adjP`, `.injP`.
* `.ray_not_visits`, `.ray_parity`, `.onOpenRay_south` — GEO5 (ii), protected rays parity one,
  with `.visits_y`, `.exists_lowBox`, `.parity_below`.
* `.q_succ_j`, `.qj1_not_visits`, `.qj1_parity`, `.col3_not_visits` — GEO5 (iii), the first
  pumped tile `q_(j+1) = P_(j+1)` has parity zero (3/4-offset escape column).
* `.tail_form`, `.tail_x`, `.q_adj`, `.tail_ne` — GEO5 (iv), suffix vertices `P_s + rΔ`.
* `.tailPt`, `.tail_unitStep`, `.tailPt_zero`, `.tailPt_mid`, `.tail_meets` — GEO5 (v), the
  suffix walk meets Γ only on the open right wall.
* `.tail_parity_zero`, `.first_entry`, `.first_crossing` — GEO5 (vi), the first entry is
  through the downward `g_j`-ray (consumer form for a hiding suffix bond).
* `Tile.Geometry.Planar.exists_globalMin`, `Tile.Geometry.Planar.exists_baseline` — the
  canonical choices of `a` and `Y`.
* `Tile.Geometry.LatticePath.vertexAt` (`vertexAt_eq`, `adjacent_vertexAt`, `vertexAt_inj`,
  `bond_vertexAt`), `Tile.Geometry.LatticePath.pumpPos`, `pumpPos_prefix`, `pumpPos_period` —
  vertex access and the positional pump (PUMP1/PUMP2 positions, input producer).
* `Tile.Geometry.Planar.segPt`, `adjacent_coords`, `segPt_cases`, `segPt_zero`, `segPt_four`,
  `segPt_unitStep`, `segPt_offcol`, `segPt_tile`, `segPt_meet`, `segPt_index_inj`,
  `Tile.Geometry.Planar.walkPt`, `walkPt_unitStep`, `walkPt_of_mod` — microgrid points of
  tile bonds and walks (incidence adapters).
* `Tile.Geometry.Planar.canonicalPump_polygon_west` — **GEO5, west case** (mirrored
  conclusions), with `Tile.Geometry.Planar.PumpPolygonDataWest` (west binders: `g_i`, `g_j`
  west, `Δ_x < 0`, global prefix maximum), `.toEast` (VIS4 reflection `x ↦ -x` of the whole
  data, via `visible_south_reflect` = `visible_signTransport` + `obstacles_reflect`),
  `.polygon` (reflection of the east polygon), `.tailPt`, `.toEast_tailPt`, `.visits_iff`,
  `.vertexParity_eq`; the walk reflection `Tile.Geometry.Planar.ClosedWalk.reflectX`
  (`visits_reflectX`, `isSimple_reflectX`, `crossingCount_reflectX`, `vertexParity_reflectX`)
  and the adapters `reflectPoint_zero`, `reflectPosition_zero_fst`, `reflectPosition_zero_snd`,
  `reflectPosition_sub`, `reflectPosition_nsmul`,
  `vertexAt_reflect`, `length_reflect`, `segPt_reflect`, `unitStep_reflect`.  No turn datum
  enters GEO5, so `signTransport_turn` is not needed here.
* Non-vacuity (`Tile.Geometry.Planar.PolygonExample`): `exPath`, `exPath_v0`–`exPath_v2`,
  `exPump_eq`, `exData` (pump sequence produced by `pumpPos`), `example_polygon`; west:
  `exPathW`, `exPumpW_eq`, `exDataW`, `example_polygon_west`.
-/

namespace Tile
namespace Geometry

/-! ### Vertex access and the positional pump -/

namespace LatticePath

variable {d : ℕ} (P : LatticePath d)

/-- The `s`-th vertex (total; `0` past the end). -/
def vertexAt (s : ℕ) : Position d := P.vertices.getD s 0

theorem vertexAt_eq {s : ℕ} (hs : s < P.vertices.length) : P.vertexAt s = P.vertices[s] := by
  unfold vertexAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]

theorem adjacent_vertexAt {s : ℕ} (hs : s + 1 < P.vertices.length) :
    Adjacent (P.vertexAt s) (P.vertexAt (s + 1)) := by
  rw [P.vertexAt_eq (by omega), P.vertexAt_eq hs]
  exact P.chain.getElem s hs

theorem vertexAt_inj {s t : ℕ} (hs : s < P.vertices.length) (ht : t < P.vertices.length)
    (h : P.vertexAt s = P.vertexAt t) : s = t := by
  rw [P.vertexAt_eq hs, P.vertexAt_eq ht] at h
  exact (P.nodup.getElem_inj_iff).mp h

theorem bond_vertexAt {s : ℕ} (hs : s + 1 < P.vertices.length) :
    (P.vertexAt s, P.vertexAt (s + 1)) ∈ P.bonds :=
  P.mem_bonds_iff.mpr ⟨s, hs, by rw [P.vertexAt_eq (by omega), P.vertexAt_eq hs]⟩

/-- **The positional pump** of `P` between `i < j` (MW17 Def. 2.4, positions only):
`q_n = P_n` for `n ≤ i`, and `q_n = P_(i+1+((n−i−1) mod d)) + ⌊(n−i−1)/d⌋ Δ` after `i`,
with `d = j − i` and `Δ = P_j − P_i`. -/
def pumpPos (i j n : ℕ) : Position d :=
  if n ≤ i then P.vertexAt n
  else Position.translate (((n - i - 1) / (j - i)) • (P.vertexAt j - P.vertexAt i))
    (P.vertexAt (i + 1 + (n - i - 1) % (j - i)))

theorem pumpPos_prefix {i j n : ℕ} (hij : i < j) (hn : n ≤ j) : P.pumpPos i j n = P.vertexAt n := by
  unfold pumpPos
  split_ifs with h
  · rfl
  · rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), zero_nsmul,
      show i + 1 + (n - i - 1) = n by omega]
    simp [Position.translate]

/-- **PUMP2, positional form**: `q_(n+d) = q_n + Δ` for every `n ≥ i`. -/
theorem pumpPos_period {i j : ℕ} (hij : i < j) (n : ℕ) (hn : i ≤ n) :
    P.pumpPos i j (n + (j - i)) =
      Position.translate (P.vertexAt j - P.vertexAt i) (P.pumpPos i j n) := by
  obtain h | hn := Nat.eq_or_lt_of_le hn
  · rw [← h, show i + (j - i) = j by omega, P.pumpPos_prefix hij le_rfl,
      P.pumpPos_prefix hij hij.le]
    simp [Position.translate]
  · unfold pumpPos
    rw [if_neg (by omega), if_neg (by omega),
      show n + (j - i) - i - 1 = (n - i - 1) + (j - i) by omega,
      Nat.add_div_right _ (by omega : 0 < j - i), Nat.add_mod_right, succ_nsmul]
    simp only [Position.translate]
    ac_rfl

end LatticePath

namespace Planar

/-! ### Microgrid points of a tile bond -/

/-- The `k`-th microgrid point of the bond `A → B` (`k = 0`: `4A`, `k = 4`: `4B`). -/
def segPt (A B : Position 2) (k : ℕ) : Point :=
  (4 * A 0 + (k : ℤ) * (B 0 - A 0), 4 * A 1 + (k : ℤ) * (B 1 - A 1))

theorem adjacent_coords {A B : Position 2} (h : Adjacent A B) :
    (B 0 = A 0 + 1 ∧ B 1 = A 1) ∨ (B 0 = A 0 - 1 ∧ B 1 = A 1) ∨
      (B 0 = A 0 ∧ B 1 = A 1 + 1) ∨ (B 0 = A 0 ∧ B 1 = A 1 - 1) := by
  have := unitStep_ofPosition_iff.mpr h
  simpa [UnitStep] using this

theorem segPt_cases {A B : Position 2} (h : Adjacent A B) :
    (B 0 = A 0 + 1 ∧ B 1 = A 1 ∧ ∀ k : ℕ, segPt A B k = (4 * A 0 + k, 4 * A 1)) ∨
      (B 0 = A 0 - 1 ∧ B 1 = A 1 ∧ ∀ k : ℕ, segPt A B k = (4 * A 0 - k, 4 * A 1)) ∨
      (B 0 = A 0 ∧ B 1 = A 1 + 1 ∧ ∀ k : ℕ, segPt A B k = (4 * A 0, 4 * A 1 + k)) ∨
      (B 0 = A 0 ∧ B 1 = A 1 - 1 ∧ ∀ k : ℕ, segPt A B k = (4 * A 0, 4 * A 1 - k)) := by
  rcases adjacent_coords h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl ⟨h0, h1, fun k => by simp [segPt, h0, h1]⟩
  · exact Or.inr (Or.inl ⟨h0, h1, fun k => by simp [segPt, h0, h1]; ring⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h0, h1, fun k => by simp [segPt, h0, h1]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h0, h1, fun k => by simp [segPt, h0, h1]; ring⟩))

theorem segPt_zero (A B : Position 2) : segPt A B 0 = scale4Position A := by
  simp [segPt, scale4Position]

theorem segPt_four (A B : Position 2) : segPt A B 4 = scale4Position B := by
  simp only [segPt, scale4Position, Nat.cast_ofNat, Prod.mk.injEq]
  constructor <;> ring

theorem segPt_unitStep {A B : Position 2} (h : Adjacent A B) (k : ℕ) :
    UnitStep (segPt A B k) (segPt A B (k + 1)) := by
  rcases segPt_cases h with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;>
    rw [e, e] <;> dsimp only [UnitStep] <;> push_cast <;> omega

/-- A microgrid point of a bond in a non-tile column `4c + m` (`0 < m < 4`): the bond is
horizontal in tile column `c`, and the point is on its row. -/
theorem segPt_offcol {A B : Position 2} (h : Adjacent A B) {k : ℕ} (hk : k < 4) {c m y : ℤ}
    (hm0 : 0 < m) (hm4 : m < 4) (e : segPt A B k = (4 * c + m, y)) :
    HorizontalAt (A, B) c (A 1) ∧ y = 4 * A 1 := by
  rcases segPt_cases h with ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ <;>
    rw [e'] at e <;> simp only [Prod.mk.injEq] at e <;> refine ⟨?_, by omega⟩ <;>
    dsimp only [HorizontalAt] <;> omega

/-- A microgrid tile point `(4c, 4r)` on a bond `A → B` at an index `k < 4` is `4A`. -/
theorem segPt_tile {A B : Position 2} (h : Adjacent A B) {k : ℕ} (hk : k < 4) {c r : ℤ}
    (e : segPt A B k = (4 * c, 4 * r)) : k = 0 ∧ A 0 = c ∧ A 1 = r := by
  rcases segPt_cases h with ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ <;>
    rw [e'] at e <;> simp only [Prod.mk.injEq] at e <;> omega

/-- **Two bonds meet only at a shared endpoint or along the same bond**: a common microgrid
point at indices `k, l < 4` forces the start `A` of the first bond to be an endpoint of the
second. -/
theorem segPt_meet {A B C D : Position 2} (hAB : Adjacent A B) (hCD : Adjacent C D)
    {k l : ℕ} (hk : k < 4) (hl : l < 4) (e : segPt A B k = segPt C D l) : A = C ∨ A = D := by
  have key : (A 0 = C 0 ∧ A 1 = C 1) ∨ (A 0 = D 0 ∧ A 1 = D 1) := by
    rcases segPt_cases hAB with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;>
      rcases segPt_cases hCD with ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ <;>
      rw [ea, ec] at e <;> simp only [Prod.mk.injEq] at e <;> omega
  rcases key with ⟨x0, x1⟩ | ⟨x0, x1⟩
  · exact Or.inl (position2_ext x0 x1)
  · exact Or.inr (position2_ext x0 x1)

/-- Points of one bond are distinct. -/
theorem segPt_index_inj {A B : Position 2} (h : Adjacent A B) {k l : ℕ}
    (e : segPt A B k = segPt A B l) : k = l := by
  rcases segPt_cases h with ⟨-, -, ea⟩ | ⟨-, -, ea⟩ | ⟨-, -, ea⟩ | ⟨-, -, ea⟩ <;>
    rw [ea, ea] at e <;> simp only [Prod.mk.injEq] at e <;> omega

/-! ### Microgrid walks along a position sequence -/

/-- The `n`-th microgrid point along the sequence `p`, started at index `b`: point
`n mod 4` of the bond `p (b + n/4) → p (b + n/4 + 1)`. -/
def walkPt (p : ℕ → Position 2) (b n : ℕ) : Point :=
  segPt (p (b + n / 4)) (p (b + n / 4 + 1)) (n % 4)

theorem walkPt_unitStep {p : ℕ → Position 2} {b n : ℕ}
    (h : Adjacent (p (b + n / 4)) (p (b + n / 4 + 1))) :
    UnitStep (walkPt p b n) (walkPt p b (n + 1)) := by
  unfold walkPt
  by_cases hn : n % 4 < 3
  · rw [show (n + 1) / 4 = n / 4 by omega, show (n + 1) % 4 = n % 4 + 1 by omega]
    exact segPt_unitStep h _
  · rw [show (n + 1) / 4 = n / 4 + 1 by omega, show (n + 1) % 4 = 0 by omega,
      show n % 4 = 3 by omega, segPt_zero, show b + (n / 4 + 1) = b + n / 4 + 1 by omega,
      ← segPt_four (p (b + n / 4)) (p (b + n / 4 + 1))]
    exact segPt_unitStep h 3

theorem walkPt_of_mod {p : ℕ → Position 2} {b n : ℕ} (hn : n % 4 = 0) :
    walkPt p b n = scale4Position (p (b + n / 4)) := by
  rw [walkPt, hn, segPt_zero]


/-! ### The canonical pump data (positional pump equations as data) -/

/-- **GEO5 data** (D r08 C4 binders, positional form).  A finite simple position path `P`,
indices `i < j < |P| − 1` whose bonds `g_i = P_i P_(i+1)` and `g_j` point east, `g_j`
south-visible in the whole of `P`, `Δ = P_j − P_i` with `Δ_x > 0`; a position sequence `q`
satisfying the positional pump equations (`q_v = P_v` for `v ≤ j`, `q_(v+d) = q_v + Δ` for
`v ≥ i`, `d = j − i`), simple on `q[0..K]` with `K ≥ j + 1`; an index `a ≤ j` attaining the
global prefix minimum `x_min = min {x(P_s) | s ≤ j}`; and a baseline `Y` at least two below
every vertex of `q[0..K]` (which contains `P[0..j]`).  No tile type, seed or production
enters; the typed adapter (`TypedPath.pumpWord` positions) is downstream. -/
structure PumpPolygonData where
  /-- The original path. -/
  P : LatticePath 2
  /-- First pump index. -/
  i : ℕ
  /-- Second pump index. -/
  j : ℕ
  hij : i < j
  hj : j + 1 < P.vertices.length
  east_i : (P.vertexAt (i + 1)) 0 = (P.vertexAt i) 0 + 1 ∧
    (P.vertexAt (i + 1)) 1 = (P.vertexAt i) 1
  east_j : (P.vertexAt (j + 1)) 0 = (P.vertexAt j) 0 + 1 ∧
    (P.vertexAt (j + 1)) 1 = (P.vertexAt j) 1
  vis_j : VisibleFrom (pathObstacles P) south (P.vertexAt j) (P.vertexAt (j + 1))
  dx_pos : (P.vertexAt i) 0 < (P.vertexAt j) 0
  /-- The positional pump sequence. -/
  q : ℕ → Position 2
  q_prefix : ∀ v ≤ j, q v = P.vertexAt v
  q_period : ∀ v, i ≤ v → q (v + (j - i)) = Position.translate (P.vertexAt j - P.vertexAt i) (q v)
  /-- Last index of the simple pump prefix. -/
  K : ℕ
  hK : j + 1 ≤ K
  q_simple : ∀ u ≤ K, ∀ v ≤ K, q u = q v → u = v
  /-- An index attaining the global prefix minimum of `x` over `P[0..j]`. -/
  a : ℕ
  a_le : a ≤ j
  a_min : ∀ s ≤ j, (P.vertexAt a) 0 ≤ (P.vertexAt s) 0
  /-- The low baseline. -/
  Y : ℤ
  Y_low : ∀ v ≤ K, Y + 2 ≤ (q v) 1

namespace PumpPolygonData

variable (D : PumpPolygonData)

/-- `x_min = x(P_a)`. -/
def xm : ℤ := (D.P.vertexAt D.a) 0
/-- `y(P_a)`. -/
def ya : ℤ := (D.P.vertexAt D.a) 1
/-- `x(P_j)`. -/
def xj : ℤ := (D.P.vertexAt D.j) 0
/-- `y(P_j)`. -/
def yj : ℤ := (D.P.vertexAt D.j) 1

theorem xm_le {s : ℕ} (hs : s ≤ D.j) : D.xm ≤ (D.P.vertexAt s) 0 := D.a_min s hs

theorem a_lt : D.a < D.j := by
  rcases Nat.lt_or_ge D.a D.j with h | h
  · exact h
  · have h1 := D.a_min D.i D.hij.le
    have h2 : D.a = D.j := le_antisymm D.a_le h
    have := D.dx_pos
    rw [h2] at h1
    omega

theorem ylow_P {s : ℕ} (hs : s ≤ D.j) : D.Y + 2 ≤ (D.P.vertexAt s) 1 := by
  have h := D.Y_low s (by have := D.hK; omega)
  rwa [D.q_prefix s hs] at h

theorem adjP {s : ℕ} (hs : s ≤ D.j) : Adjacent (D.P.vertexAt s) (D.P.vertexAt (s + 1)) :=
  D.P.adjacent_vertexAt (by have := D.hj; omega)

theorem injP {s t : ℕ} (hs : s ≤ D.j + 1) (ht : t ≤ D.j + 1)
    (h : D.P.vertexAt s = D.P.vertexAt t) : s = t :=
  D.P.vertexAt_inj (by have := D.hj; omega) (by have := D.hj; omega) h

/-- Length of the right wall `m_j → B`. -/
def L4 : ℕ := (4 * (D.yj - D.Y)).toNat
/-- Length of the bottom `B → (x_min − 2, Y)`. -/
def L5 : ℕ := (4 * (D.xj - D.xm) + 10).toNat
/-- Length of the left wall `(x_min − 2, Y) → A`. -/
def L6 : ℕ := (4 * (D.ya - D.Y)).toNat

/-- Start of the original arc `P[a..j]` in the cycle. -/
def S1 (_D : PumpPolygonData) : ℕ := 8
/-- Start of the half-edge `P_j → m_j`. -/
def S2 : ℕ := 8 + 4 * (D.j - D.a)
/-- Start of the right wall. -/
def S3 : ℕ := D.S2 + 2
/-- Start of the bottom. -/
def S4 : ℕ := D.S3 + D.L4
/-- Start of the left wall. -/
def S5 : ℕ := D.S4 + D.L5
/-- Length of the cycle. -/
def S6 : ℕ := D.S5 + D.L6

theorem facts :
    (D.L4 : ℤ) = 4 * (D.yj - D.Y) ∧ (D.L5 : ℤ) = 4 * (D.xj - D.xm) + 10 ∧
      (D.L6 : ℤ) = 4 * (D.ya - D.Y) ∧ D.S1 = 8 ∧ D.S2 = 8 + 4 * (D.j - D.a) ∧
      D.S3 = D.S2 + 2 ∧ D.S4 = D.S3 + D.L4 ∧ D.S5 = D.S4 + D.L5 ∧ D.S6 = D.S5 + D.L6 ∧
      D.a < D.j ∧ D.xm ≤ D.xj ∧ D.Y + 2 ≤ D.ya ∧ D.Y + 2 ≤ D.yj := by
  have hyj := D.ylow_P le_rfl
  have hya := D.ylow_P D.a_le
  have hx := D.xm_le (le_refl D.j)
  refine ⟨Int.toNat_of_nonneg (by unfold yj at *; omega),
    Int.toNat_of_nonneg (by unfold xj at *; omega),
    Int.toNat_of_nonneg (by unfold ya at *; omega), rfl, rfl, rfl, rfl, rfl, rfl, D.a_lt, hx,
    hya, hyj⟩

/-! The six pieces (D r04 C.1; D r08 C4), each listed from its first point, on the 4×
microgrid: `A → P_a`, the original arc `P[a..j]`, the half-edge `P_j → m_j`, the right wall
`m_j → B` down the downward `g_j`-ray, the bottom `B → (x_min − 2, Y)`, the left wall
`(x_min − 2, Y) → A`, with `A = (x_min − 2, y(P_a))`, `B = (x(m_j), Y)`. -/

/-- Piece 1: `A → P_a`. -/
def f1 (n : ℕ) : Point := (4 * D.xm - 8 + n, 4 * D.ya)
/-- Piece 2: the original arc `P[a..j]`. -/
def f2 (n : ℕ) : Point := walkPt D.P.vertexAt D.a n
/-- Piece 3: the half-edge `P_j → m_j`. -/
def f3 (n : ℕ) : Point := (4 * D.xj + n, 4 * D.yj)
/-- Piece 4: the right wall `m_j → B`. -/
def f4 (n : ℕ) : Point := (4 * D.xj + 2, 4 * D.yj - n)
/-- Piece 5: the bottom `B → (x_min − 2, Y)`. -/
def f5 (n : ℕ) : Point := (4 * D.xj + 2 - n, 4 * D.Y)
/-- Piece 6: the left wall `(x_min − 2, Y) → A`. -/
def f6 (n : ℕ) : Point := (4 * D.xm - 8, 4 * D.Y + n)

/-- The cycle's vertex sequence. -/
def vertex (N : ℕ) : Point :=
  if N < D.S1 then D.f1 N
  else if N < D.S2 then D.f2 (N - D.S1)
  else if N < D.S3 then D.f3 (N - D.S2)
  else if N < D.S4 then D.f4 (N - D.S3)
  else if N < D.S5 then D.f5 (N - D.S4)
  else D.f6 (N - D.S5)

theorem f2_eq (n : ℕ) :
    D.f2 n = segPt (D.P.vertexAt (D.a + n / 4)) (D.P.vertexAt (D.a + n / 4 + 1)) (n % 4) := rfl

theorem f2_zero : D.f2 0 = (4 * D.xm, 4 * D.ya) := by
  rw [f2, walkPt_of_mod (by norm_num)]; rfl

theorem f2_end : D.f2 (4 * (D.j - D.a)) = (4 * D.xj, 4 * D.yj) := by
  rw [f2, walkPt_of_mod (by omega), show D.a + 4 * (D.j - D.a) / 4 = D.j by
    have := D.a_lt; omega]
  rfl

theorem f3_eq (n : ℕ) : D.f3 n = segPt (D.P.vertexAt D.j) (D.P.vertexAt (D.j + 1)) n := by
  simp [f3, segPt, D.east_j.1, D.east_j.2, xj, yj]

theorem vertex_f1 {N : ℕ} (hN : N ≤ D.S1) : D.vertex N = D.f1 N := by
  obtain ⟨-, -, -, h1, h2, -⟩ := D.facts
  have := D.a_lt
  rcases Nat.lt_or_ge N D.S1 with hlt | hge
  · rw [vertex, if_pos hlt]
  · obtain rfl : N = D.S1 := by omega
    rw [vertex, if_neg (lt_irrefl _), if_pos (show D.S1 < D.S2 by omega), Nat.sub_self, f2_zero]
    simp [f1, h1]

theorem vertex_f2 {N : ℕ} (h0 : D.S1 ≤ N) (hN : N ≤ D.S2) : D.vertex N = D.f2 (N - D.S1) := by
  obtain ⟨-, -, -, h1, h2, h3, -⟩ := D.facts
  rcases Nat.lt_or_ge N D.S2 with hlt | hge
  · rw [vertex, if_neg (show ¬N < D.S1 by omega), if_pos hlt]
  · obtain rfl : N = D.S2 := by omega
    rw [vertex, if_neg (show ¬D.S2 < D.S1 by omega), if_neg (lt_irrefl _),
      if_pos (show D.S2 < D.S3 by omega), Nat.sub_self,
      show D.S2 - D.S1 = 4 * (D.j - D.a) by omega, f2_end]
    simp [f3]

theorem vertex_f3 {N : ℕ} (h0 : D.S2 ≤ N) (hN : N ≤ D.S3) : D.vertex N = D.f3 (N - D.S2) := by
  obtain ⟨hL4, -, -, h1, h2, h3, h4, -⟩ := D.facts
  have hy := D.facts.2.2.2.2.2.2.2.2.2.2.2.2
  rcases Nat.lt_or_ge N D.S3 with hlt | hge
  · rw [vertex, if_neg (show ¬N < D.S1 by omega), if_neg (show ¬N < D.S2 by omega), if_pos hlt]
  · obtain rfl : N = D.S3 := by omega
    rw [vertex, if_neg (show ¬D.S3 < D.S1 by omega), if_neg (show ¬D.S3 < D.S2 by omega),
      if_neg (lt_irrefl _), if_pos (show D.S3 < D.S4 by omega), Nat.sub_self,
      show D.S3 - D.S2 = 2 by omega]
    simp [f3, f4]

theorem vertex_f4 {N : ℕ} (h0 : D.S3 ≤ N) (hN : N ≤ D.S4) : D.vertex N = D.f4 (N - D.S3) := by
  obtain ⟨hL4, hL5, -, h1, h2, h3, h4, h5, -⟩ := D.facts
  have hx := D.facts.2.2.2.2.2.2.2.2.2.2.1
  rcases Nat.lt_or_ge N D.S4 with hlt | hge
  · rw [vertex, if_neg (show ¬N < D.S1 by omega), if_neg (show ¬N < D.S2 by omega),
      if_neg (show ¬N < D.S3 by omega), if_pos hlt]
  · obtain rfl : N = D.S4 := by omega
    rw [vertex, if_neg (show ¬D.S4 < D.S1 by omega), if_neg (show ¬D.S4 < D.S2 by omega),
      if_neg (show ¬D.S4 < D.S3 by omega), if_neg (lt_irrefl _),
      if_pos (show D.S4 < D.S5 by omega), Nat.sub_self, show D.S4 - D.S3 = D.L4 by omega]
    simp only [f4, f5, Prod.mk.injEq, Nat.cast_zero]
    omega

theorem vertex_f5 {N : ℕ} (h0 : D.S4 ≤ N) (hN : N ≤ D.S5) : D.vertex N = D.f5 (N - D.S4) := by
  obtain ⟨hL4, hL5, hL6, h1, h2, h3, h4, h5, -⟩ := D.facts
  rcases Nat.lt_or_ge N D.S5 with hlt | hge
  · rw [vertex, if_neg (show ¬N < D.S1 by omega), if_neg (show ¬N < D.S2 by omega),
      if_neg (show ¬N < D.S3 by omega), if_neg (show ¬N < D.S4 by omega), if_pos hlt]
  · obtain rfl : N = D.S5 := by omega
    rw [vertex, if_neg (show ¬D.S5 < D.S1 by omega), if_neg (show ¬D.S5 < D.S2 by omega),
      if_neg (show ¬D.S5 < D.S3 by omega), if_neg (show ¬D.S5 < D.S4 by omega),
      if_neg (lt_irrefl _), Nat.sub_self, show D.S5 - D.S4 = D.L5 by omega]
    simp only [f5, f6, Prod.mk.injEq, Nat.cast_zero]
    omega

theorem vertex_f6 {N : ℕ} (h0 : D.S5 ≤ N) : D.vertex N = D.f6 (N - D.S5) := by
  obtain ⟨-, -, -, h1, h2, h3, h4, h5, -⟩ := D.facts
  rw [vertex, if_neg (show ¬N < D.S1 by omega), if_neg (show ¬N < D.S2 by omega),
    if_neg (show ¬N < D.S3 by omega), if_neg (show ¬N < D.S4 by omega),
    if_neg (show ¬N < D.S5 by omega)]

theorem f1_step {n : ℕ} : UnitStep (D.f1 n) (D.f1 (n + 1)) := by
  dsimp only [f1, UnitStep]; push_cast; omega
theorem f3_step {n : ℕ} : UnitStep (D.f3 n) (D.f3 (n + 1)) := by
  dsimp only [f3, UnitStep]; push_cast; omega
theorem f4_step {n : ℕ} : UnitStep (D.f4 n) (D.f4 (n + 1)) := by
  dsimp only [f4, UnitStep]; push_cast; omega
theorem f5_step {n : ℕ} : UnitStep (D.f5 n) (D.f5 (n + 1)) := by
  dsimp only [f5, UnitStep]; push_cast; omega
theorem f6_step {n : ℕ} : UnitStep (D.f6 n) (D.f6 (n + 1)) := by
  dsimp only [f6, UnitStep]; push_cast; omega
theorem f2_step {n : ℕ} (hn : n < 4 * (D.j - D.a)) : UnitStep (D.f2 n) (D.f2 (n + 1)) :=
  walkPt_unitStep (D.adjP (by omega))

theorem step {N : ℕ} (hN : N < D.S6) : UnitStep (D.vertex N) (D.vertex (N + 1)) := by
  obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6, -⟩ := D.facts
  by_cases c1 : N < D.S1
  · rw [D.vertex_f1 (by omega), D.vertex_f1 (by omega)]; exact D.f1_step
  by_cases c2 : N < D.S2
  · rw [D.vertex_f2 (by omega) (by omega), D.vertex_f2 (by omega) (by omega),
      show N + 1 - D.S1 = N - D.S1 + 1 by omega]
    exact D.f2_step (by omega)
  by_cases c3 : N < D.S3
  · rw [D.vertex_f3 (by omega) (by omega), D.vertex_f3 (by omega) (by omega),
      show N + 1 - D.S2 = N - D.S2 + 1 by omega]
    exact D.f3_step
  by_cases c4 : N < D.S4
  · rw [D.vertex_f4 (by omega) (by omega), D.vertex_f4 (by omega) (by omega),
      show N + 1 - D.S3 = N - D.S3 + 1 by omega]
    exact D.f4_step
  by_cases c5 : N < D.S5
  · rw [D.vertex_f5 (by omega) (by omega), D.vertex_f5 (by omega) (by omega),
      show N + 1 - D.S4 = N - D.S4 + 1 by omega]
    exact D.f5_step
  · rw [D.vertex_f6 (by omega), D.vertex_f6 (by omega), show N + 1 - D.S5 = N - D.S5 + 1 by omega]
    exact D.f6_step

theorem closed : D.vertex D.S6 = D.vertex 0 := by
  obtain ⟨-, -, hL6, h1, -, -, -, -, h6, -⟩ := D.facts
  rw [D.vertex_f6 (by omega), D.vertex_f1 (by omega), h6, show D.S5 + D.L6 - D.S5 = D.L6 by omega]
  simp only [f6, f1, Prod.mk.injEq, Nat.cast_zero]
  omega

/-- **The canonical pump polygon** Γ (GEO5): the six-piece closed microgrid walk. -/
def polygon : ClosedWalk where
  length := D.S6
  vertex := D.vertex
  step _ h := D.step h
  closed := D.closed

/-- Every cycle vertex before the end lies on one piece, at a known index. -/
theorem vertex_cases {N : ℕ} (hN : N < D.S6) :
    (N < D.S1 ∧ D.vertex N = D.f1 N) ∨
      (D.S1 ≤ N ∧ N < D.S2 ∧ D.vertex N = D.f2 (N - D.S1)) ∨
      (D.S2 ≤ N ∧ N < D.S3 ∧ D.vertex N = D.f3 (N - D.S2)) ∨
      (D.S3 ≤ N ∧ N < D.S4 ∧ D.vertex N = D.f4 (N - D.S3)) ∨
      (D.S4 ≤ N ∧ N < D.S5 ∧ D.vertex N = D.f5 (N - D.S4)) ∨
      (D.S5 ≤ N ∧ N < D.S6 ∧ D.vertex N = D.f6 (N - D.S5)) := by
  by_cases c1 : N < D.S1
  · exact Or.inl ⟨c1, D.vertex_f1 (by omega)⟩
  by_cases c2 : N < D.S2
  · exact Or.inr (Or.inl ⟨by omega, c2, D.vertex_f2 (by omega) (by omega)⟩)
  by_cases c3 : N < D.S3
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, c3, D.vertex_f3 (by omega) (by omega)⟩))
  by_cases c4 : N < D.S4
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, c4, D.vertex_f4 (by omega) (by omega)⟩)))
  by_cases c5 : N < D.S5
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, c5,
      D.vertex_f5 (by omega) (by omega)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hN, D.vertex_f6 (by omega)⟩))))

/-- The points of Γ, piece by piece. -/
theorem visits_cases {p : Point} (hp : D.polygon.Visits p) :
    (∃ n < 8, p = D.f1 n) ∨ (∃ n < 4 * (D.j - D.a), p = D.f2 n) ∨ (∃ n < 2, p = D.f3 n) ∨
      (∃ n < D.L4, p = D.f4 n) ∨ (∃ n < D.L5, p = D.f5 n) ∨ (∃ n ≤ D.L6, p = D.f6 n) := by
  obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6, -⟩ := D.facts
  obtain ⟨N, hN, rfl⟩ := hp
  change N ≤ D.S6 at hN
  rw [show D.polygon.vertex N = D.vertex N from rfl]
  rcases Nat.lt_or_ge N D.S6 with hlt | hge
  · rcases D.vertex_cases hlt with ⟨c, e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ |
        ⟨c, c', e⟩ <;> rw [e]
    · exact Or.inl ⟨N, by omega, rfl⟩
    · exact Or.inr (Or.inl ⟨_, by omega, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, by omega, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by omega, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by omega, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, by omega, rfl⟩))))
  · rw [D.vertex_f6 (by omega)]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, by omega, rfl⟩))))

/-! #### Piece 2 against the others -/

theorem f2_bounds {n : ℕ} (hn : n < 4 * (D.j - D.a)) :
    4 * D.xm ≤ (D.f2 n).1 ∧ 4 * D.Y + 8 ≤ (D.f2 n).2 := by
  have hs : D.a + n / 4 < D.j := by omega
  have b1 := D.xm_le hs.le
  have b2 := D.xm_le (show D.a + n / 4 + 1 ≤ D.j by omega)
  have b3 := D.ylow_P hs.le
  have b4 := D.ylow_P (show D.a + n / 4 + 1 ≤ D.j by omega)
  have hk : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [f2_eq]
  rcases segPt_cases (D.adjP hs.le) with ⟨h0, h1, e⟩ | ⟨h0, h1, e⟩ | ⟨h0, h1, e⟩ | ⟨h0, h1, e⟩ <;>
    rw [e] <;> dsimp only <;> omega

theorem f2_ne_f3 {n m : ℕ} (hn : n < 4 * (D.j - D.a)) (hm : m < 2) : D.f2 n ≠ D.f3 m := by
  intro h
  have hs : D.a + n / 4 < D.j := by omega
  rw [f2_eq, f3_eq] at h
  rcases segPt_meet (D.adjP hs.le) (D.adjP le_rfl) (Nat.mod_lt _ (by norm_num)) (by omega) h
    with h' | h'
  · have := D.injP (by omega) (by omega) h'; omega
  · have := D.injP (by omega) (by omega) h'; omega

/-- A bond of `P` horizontal in the column of the visible bond `g_t`, at a row not above
`g_t`, is `g_t` itself. -/
theorem bond_eq_of_visible {t s : ℕ} (ht : t + 1 < D.P.vertices.length)
    (hs : s + 1 < D.P.vertices.length)
    (heast : (D.P.vertexAt (t + 1)) 0 = (D.P.vertexAt t) 0 + 1 ∧
      (D.P.vertexAt (t + 1)) 1 = (D.P.vertexAt t) 1)
    (hvis : VisibleFrom (pathObstacles D.P) south (D.P.vertexAt t) (D.P.vertexAt (t + 1)))
    {r : ℤ} (hh : HorizontalAt (D.P.vertexAt s, D.P.vertexAt (s + 1)) ((D.P.vertexAt t) 0) r)
    (hr : r ≤ (D.P.vertexAt t) 1) : s = t := by
  have hht : HorizontalAt (D.P.vertexAt t, D.P.vertexAt (t + 1)) ((D.P.vertexAt t) 0)
      ((D.P.vertexAt t) 1) := ⟨rfl, heast.2, Or.inl ⟨rfl, heast.1⟩⟩
  have hv := (visible_openRay D.P (D.P.bond_vertexAt ht) hht).mp hvis _
    (D.P.bond_vertexAt hs) r hh
  by_cases he : (D.P.vertexAt s, D.P.vertexAt (s + 1)) = (D.P.vertexAt t, D.P.vertexAt (t + 1))
  · exact D.P.vertexAt_inj (by omega) (by omega) (Prod.mk.inj he).1
  · have := hv he; omega

theorem f2_ne_f4 {n m : ℕ} (hn : n < 4 * (D.j - D.a)) (hm : m < D.L4) : D.f2 n ≠ D.f4 m := by
  intro h
  have hs : D.a + n / 4 < D.j := by omega
  rw [f2_eq, f4] at h
  obtain ⟨hh, hy⟩ := segPt_offcol (D.adjP hs.le) (Nat.mod_lt _ (by norm_num)) (c := D.xj)
    (m := 2) (by norm_num) (by norm_num) h
  have := D.bond_eq_of_visible D.hj (by have := D.hj; omega) D.east_j D.vis_j hh
    (by unfold yj at hy; omega)
  omega

theorem f2_inj {n n' : ℕ} (hn : n < 4 * (D.j - D.a)) (hn' : n' < 4 * (D.j - D.a))
    (h : D.f2 n = D.f2 n') : n = n' := by
  have hs : D.a + n / 4 < D.j := by omega
  have hs' : D.a + n' / 4 < D.j := by omega
  rw [f2_eq, f2_eq] at h
  have m1 := segPt_meet (D.adjP hs.le) (D.adjP hs'.le) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)) h
  have m2 := segPt_meet (D.adjP hs'.le) (D.adjP hs.le) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)) h.symm
  rcases m1 with e | e
  · have he := D.injP (by omega) (by omega) e
    rw [show D.a + n / 4 = D.a + n' / 4 by omega] at h
    have := segPt_index_inj (D.adjP hs'.le) h
    omega
  · have he := D.injP (by omega) (by omega) e
    rcases m2 with e' | e'
    · have := D.injP (by omega) (by omega) e'; omega
    · have := D.injP (by omega) (by omega) e'; omega

/-- **GEO5 (i): Γ is a nondegenerate simple cycle.** -/
theorem polygon_isSimple : D.polygon.IsSimple := by
  obtain ⟨hL4, hL5, hL6, h1, h2, h3, h4, h5, h6, ha, hx, hya, hyj⟩ := D.facts
  refine ⟨by change 3 ≤ D.S6; omega, ?_⟩
  intro N hN N' hN' h
  change N < D.S6 at hN
  change N' < D.S6 at hN'
  change D.vertex N = D.vertex N' at h
  have b2 : ∀ n, n < 4 * (D.j - D.a) → 4 * D.xm ≤ (D.f2 n).1 ∧ 4 * D.Y + 8 ≤ (D.f2 n).2 :=
    fun n hn => D.f2_bounds hn
  rcases D.vertex_cases hN with ⟨c, e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ |
      ⟨c, c', e⟩ <;>
    rcases D.vertex_cases hN' with ⟨d, e'⟩ | ⟨d, d', e'⟩ | ⟨d, d', e'⟩ | ⟨d, d', e'⟩ |
      ⟨d, d', e'⟩ | ⟨d, d', e'⟩ <;>
    rw [e, e'] at h
  all_goals first
    | (simp only [f1, f3, f4, f5, f6, Prod.mk.injEq] at h; omega)
    | (have := D.f2_inj (by omega) (by omega) h; omega)
    | exact absurd h (D.f2_ne_f3 (by omega) (by omega))
    | exact absurd h.symm (D.f2_ne_f3 (by omega) (by omega))
    | exact absurd h (D.f2_ne_f4 (by omega) (by omega))
    | exact absurd h.symm (D.f2_ne_f4 (by omega) (by omega))
    | (have hb := b2 _ (show N - D.S1 < 4 * (D.j - D.a) by omega)
       rw [h] at hb; simp only [f1, f5, f6] at hb; omega)
    | (have hb := b2 _ (show N' - D.S1 < 4 * (D.j - D.a) by omega)
       rw [← h] at hb; simp only [f1, f5, f6] at hb; omega)


/-! #### A low box and exterior parity -/

theorem visits_y {p : Point} (hp : D.polygon.Visits p) : 4 * D.Y ≤ p.2 := by
  obtain ⟨hL4, hL5, hL6, -, -, -, -, -, -, ha, hx, hya, hyj⟩ := D.facts
  rcases D.visits_cases hp with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ |
      ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
  · simp only [f1]; omega
  · have := D.f2_bounds hn; omega
  · simp only [f3]; omega
  · simp only [f4]; omega
  · simp only [f5]; omega
  · simp only [f6]; omega

/-- Γ lies in a box whose bottom is the baseline `4Y`. -/
theorem exists_lowBox : ∃ b : Box, D.polygon.InBox b ∧ b.ymin = 4 * D.Y := by
  obtain ⟨b, hb⟩ := D.polygon.exists_box
  refine ⟨⟨b.xmin, b.xmax, 4 * D.Y, b.ymax⟩, fun i hi => ?_, rfl⟩
  have h1 := hb i hi
  have h2 := D.visits_y ⟨i, hi, rfl⟩
  unfold Box.Contains at *
  exact ⟨h1.1, h1.2.1, h2, h1.2.2.2⟩

theorem parity_below {c : Cell} (hc : c.2 < 4 * D.Y) : D.polygon.parity c = 0 := by
  obtain ⟨b, hb, hy⟩ := D.exists_lowBox
  exact D.polygon.parity_eq_zero_of_cellOutside hb (Or.inr (Or.inr (Or.inl (by rw [hy]; exact hc))))

/-! #### Protected rays have parity one -/

/-- A point of the open downward ray of a protected `g_t`, above the baseline, is off Γ. -/
theorem ray_not_visits {t : ℕ} (ht : t < D.j)
    (heast : (D.P.vertexAt (t + 1)) 0 = (D.P.vertexAt t) 0 + 1 ∧
      (D.P.vertexAt (t + 1)) 1 = (D.P.vertexAt t) 1)
    (hvis : VisibleFrom (pathObstacles D.P) south (D.P.vertexAt t) (D.P.vertexAt (t + 1)))
    (hxt : (D.P.vertexAt t) 0 < D.xj) {h : ℤ} (h1 : 4 * D.Y < h)
    (h2 : h < 4 * (D.P.vertexAt t) 1) :
    ¬D.polygon.Visits (4 * (D.P.vertexAt t) 0 + 2, h) := by
  obtain ⟨hL4, hL5, hL6, -, -, -, -, -, -, ha, hx, hya, hyj⟩ := D.facts
  have hxt' := D.xm_le ht.le
  intro hv
  rcases D.visits_cases hv with ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ |
      ⟨n, hn, e⟩ | ⟨n, hn, e⟩
  · simp only [f1, Prod.mk.injEq] at e; omega
  · have hs : D.a + n / 4 < D.j := by omega
    rw [f2_eq] at e
    obtain ⟨hh, hy⟩ := segPt_offcol (D.adjP hs.le) (Nat.mod_lt _ (by norm_num))
      (c := (D.P.vertexAt t) 0) (m := 2) (by norm_num) (by norm_num) e.symm
    have := D.bond_eq_of_visible (by have := D.hj; omega) (by have := D.hj; omega) heast hvis hh
      (by omega)
    subst this
    omega
  · simp only [f3, Prod.mk.injEq] at e; omega
  · simp only [f4, Prod.mk.injEq] at e; omega
  · simp only [f5, Prod.mk.injEq] at e; omega
  · simp only [f6, Prod.mk.injEq] at e; omega

/-- **GEO5 (ii): protected rays have parity one.** -/
theorem ray_parity {t : ℕ} (ht : t < D.j)
    (heast : (D.P.vertexAt (t + 1)) 0 = (D.P.vertexAt t) 0 + 1 ∧
      (D.P.vertexAt (t + 1)) 1 = (D.P.vertexAt t) 1)
    (hvis : VisibleFrom (pathObstacles D.P) south (D.P.vertexAt t) (D.P.vertexAt (t + 1)))
    (hxt : (D.P.vertexAt t) 0 < D.xj) {h : ℤ} (h1 : 4 * D.Y < h)
    (h2 : h < 4 * (D.P.vertexAt t) 1) :
    D.polygon.vertexParity (4 * (D.P.vertexAt t) 0 + 2, h) = 1 := by
  obtain ⟨hL4, hL5, hL6, -, -, -, h4, h5, -, ha, hx, hya, hyj⟩ := D.facts
  have hxt' := D.xm_le ht.le
  set xt := (D.P.vertexAt t) 0 with hxtdef
  -- the bottom edge in column `4xt + 2` is on Γ (piece 5)
  have hbot : D.polygon.parity (4 * xt + 2, 4 * D.Y) = 1 := by
    have hn := D.polygon.parity_north (4 * xt + 2, 4 * D.Y - 1)
    simp only [Cell.north, Cell.northEdge, sub_add_cancel] at hn
    rw [hn, D.parity_below (by simp), zero_add,
      D.polygon.cast_multiplicity_eq_one_iff D.polygon_isSimple]
    set n : ℕ := (4 * (D.xj - xt) - 1).toNat with hn'
    have hncast : (n : ℤ) = 4 * (D.xj - xt) - 1 := Int.toNat_of_nonneg (by omega)
    refine ⟨D.S4 + n, by change D.S4 + n < D.S6; have := D.facts.2.2.2.2.2.2.2.2.1; omega, ?_⟩
    change UnitEdge.Traverses _ (D.vertex (D.S4 + n)) (D.vertex (D.S4 + n + 1))
    rw [D.vertex_f5 (by omega) (by omega), D.vertex_f5 (by omega) (by omega),
      show D.S4 + n - D.S4 = n by omega, show D.S4 + n + 1 - D.S4 = n + 1 by omega]
    right
    simp only [UnitEdge.tip, UnitEdge.base, f5, Prod.mk.injEq, and_true]
    omega
  have key : ∀ k : ℕ, 4 * D.Y + k < 4 * (D.P.vertexAt t) 1 →
      D.polygon.parity (4 * xt + 2, 4 * D.Y + k) = 1 := by
    intro k
    induction k with
    | zero => intro _; simpa using hbot
    | succ k ih =>
      intro hk
      have hnv := D.ray_not_visits ht heast hvis hxt (h := 4 * D.Y + k + 1) (by omega) (by omega)
      have := D.polygon.parity_north_of_not_visits (4 * xt + 2) (4 * D.Y + k) (Or.inl hnv)
      rw [show 4 * D.Y + ((k + 1 : ℕ) : ℤ) = 4 * D.Y + k + 1 by push_cast; ring, this]
      exact ih (by omega)
  have := key (h - 4 * D.Y).toNat (by rw [Int.toNat_of_nonneg (by omega)]; omega)
  rwa [Int.toNat_of_nonneg (by omega), show 4 * D.Y + (h - 4 * D.Y) = h by ring] at this

/-! #### The first pumped tile has parity zero -/

theorem q_succ_j : D.q (D.j + 1) = D.P.vertexAt (D.j + 1) := by
  have h := D.q_period (D.i + 1) (by omega)
  rw [show D.i + 1 + (D.j - D.i) = D.j + 1 by have := D.hij; omega,
    D.q_prefix (D.i + 1) (by have := D.hij; omega)] at h
  rw [h]
  have e1 := D.east_i
  have e2 := D.east_j
  apply position2_ext
  · simp [Position.translate]; omega
  · simp [Position.translate]; omega

theorem col3_not_visits {h : ℤ} (h2 : h ≤ 4 * D.yj) :
    ¬D.polygon.Visits (4 * D.xj + 3, h) := by
  obtain ⟨hL4, hL5, hL6, -, -, -, -, -, -, ha, hx, hya, hyj⟩ := D.facts
  intro hv
  rcases D.visits_cases hv with ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ |
      ⟨n, hn, e⟩ | ⟨n, hn, e⟩
  · simp only [f1, Prod.mk.injEq] at e; omega
  · have hs : D.a + n / 4 < D.j := by omega
    rw [f2_eq] at e
    obtain ⟨hh, hy⟩ := segPt_offcol (D.adjP hs.le) (Nat.mod_lt _ (by norm_num))
      (c := D.xj) (m := 3) (by norm_num) (by norm_num) e.symm
    have := D.bond_eq_of_visible D.hj (by have := D.hj; omega) D.east_j D.vis_j hh
      (by unfold yj at h2; omega)
    omega
  · simp only [f3, Prod.mk.injEq] at e; omega
  · simp only [f4, Prod.mk.injEq] at e; omega
  · simp only [f5, Prod.mk.injEq] at e; omega
  · simp only [f6, Prod.mk.injEq] at e; omega

theorem qj1_not_visits : ¬D.polygon.Visits (scale4Position (D.q (D.j + 1))) := by
  obtain ⟨hL4, hL5, hL6, -, -, -, -, -, -, ha, hx, hya, hyj⟩ := D.facts
  have e2 := D.east_j
  rw [D.q_succ_j]
  intro hv
  rcases D.visits_cases hv with ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ |
      ⟨n, hn, e⟩ | ⟨n, hn, e⟩
  · simp only [f1, scale4Position, Prod.mk.injEq] at e; unfold xj at *; omega
  · have hs : D.a + n / 4 < D.j := by omega
    rw [f2_eq] at e
    obtain ⟨-, h0, h1⟩ := segPt_tile (D.adjP hs.le) (Nat.mod_lt _ (by norm_num)) e.symm
    have := D.injP (by omega) le_rfl (position2_ext h0 h1)
    omega
  · simp only [f3, scale4Position, Prod.mk.injEq] at e; unfold xj at *; omega
  · simp only [f4, scale4Position, Prod.mk.injEq] at e; unfold xj at *; omega
  · simp only [f5, scale4Position, Prod.mk.injEq] at e; unfold xj at *; omega
  · simp only [f6, scale4Position, Prod.mk.injEq] at e; unfold xj at *; omega

/-- **GEO5 (iii): the first pumped tile `q_(j+1) = P_j + (1, 0) = P_(j+1)` is off Γ and has
parity zero**, by the explicit escape route down the column `x = 4 x(P_j) + 3`. -/
theorem qj1_parity : D.polygon.vertexParity (scale4Position (D.q (D.j + 1))) = 0 := by
  have hyj := D.facts.2.2.2.2.2.2.2.2.2.2.2.2
  have hcol : ∀ k : ℕ, 4 * D.Y - 1 + k ≤ 4 * D.yj →
      D.polygon.vertexParity (4 * D.xj + 3, 4 * D.Y - 1 + k) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa [ClosedWalk.vertexParity] using D.parity_below (c := (4 * D.xj + 3, 4 * D.Y - 1))
        (by simp)
    | succ k ih =>
      intro hk
      rw [← ih (by omega)]
      symm
      apply D.polygon.vertexParity_eq_of_unitStep
      · dsimp only [UnitStep]; omega
      · exact D.col3_not_visits (by omega)
      · exact D.col3_not_visits (by push_cast; omega)
  have htop := hcol (4 * D.yj - (4 * D.Y - 1)).toNat (by rw [Int.toNat_of_nonneg (by omega)]; omega)
  rw [Int.toNat_of_nonneg (by omega), show 4 * D.Y - 1 + (4 * D.yj - (4 * D.Y - 1)) = 4 * D.yj by
    ring] at htop
  rw [← htop]
  symm
  apply D.polygon.vertexParity_eq_of_unitStep
  · rw [D.q_succ_j]
    have e1 := D.east_j
    dsimp only [UnitStep, scale4Position]
    unfold xj yj
    omega
  · exact D.col3_not_visits le_rfl
  · exact D.qj1_not_visits

/-! #### The canonical suffix -/

/-- `q` is a lattice walk: consecutive positions are grid-adjacent. -/
theorem q_adj (v : ℕ) : Adjacent (D.q v) (D.q (v + 1)) := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    by_cases hv : v < D.j
    · rw [D.q_prefix v hv.le, D.q_prefix (v + 1) hv]
      exact D.adjP hv.le
    · have hw : D.i ≤ v - (D.j - D.i) := by have := D.hij; omega
      rw [show v = v - (D.j - D.i) + (D.j - D.i) by have := D.hij; omega,
        show v - (D.j - D.i) + (D.j - D.i) + 1 = v - (D.j - D.i) + 1 + (D.j - D.i) by omega,
        D.q_period _ hw, D.q_period _ (by omega)]
      exact (ih _ (by have := D.hij; omega)).translate _

/-- **GEO5 (iv): tail form.**  Every suffix vertex `q_v`, `v ≥ j + 1`, is `P_s + rΔ` with
`i + 1 ≤ s ≤ j` and `r ≥ 1`. -/
theorem tail_form (v : ℕ) (hv : D.j + 1 ≤ v) :
    ∃ s r : ℕ, D.i + 1 ≤ s ∧ s ≤ D.j ∧ 1 ≤ r ∧
      D.q v = Position.translate (r • (D.P.vertexAt D.j - D.P.vertexAt D.i)) (D.P.vertexAt s) := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    have hd := D.hij
    have hw : D.i ≤ v - (D.j - D.i) := by omega
    have hqv : D.q v = Position.translate (D.P.vertexAt D.j - D.P.vertexAt D.i)
        (D.q (v - (D.j - D.i))) := by
      rw [← D.q_period _ hw, show v - (D.j - D.i) + (D.j - D.i) = v by omega]
    by_cases hsmall : v - (D.j - D.i) ≤ D.j
    · refine ⟨v - (D.j - D.i), 1, by omega, hsmall, le_rfl, ?_⟩
      rw [hqv, D.q_prefix _ hsmall, one_nsmul]
    · obtain ⟨s, r, h1, h2, h3, h4⟩ := ih (v - (D.j - D.i)) (by omega) (by omega)
      refine ⟨s, r + 1, h1, h2, by omega, ?_⟩
      rw [hqv, h4, succ_nsmul]
      simp only [Position.translate]
      ac_rfl

theorem tail_x {v : ℕ} (hv : D.j + 1 ≤ v) : D.xm + 1 ≤ (D.q v) 0 := by
  obtain ⟨s, r, h1, h2, h3, h4⟩ := D.tail_form v hv
  have hs := D.xm_le h2
  have hd := D.dx_pos
  have hr : (1 : ℤ) ≤ (r : ℤ) * ((D.P.vertexAt D.j) 0 - (D.P.vertexAt D.i) 0) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast h3) (by omega)
  rw [h4]
  simp only [Position.translate, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul]
  omega

theorem tail_ne {u w : ℕ} (hu : u ≤ D.j) (hw1 : D.j + 1 ≤ w) (hw2 : w ≤ D.K) :
    D.q w ≠ D.P.vertexAt u := fun h => by
  have := D.q_simple w hw2 u (by have := D.hK; omega) (h.trans (D.q_prefix u hu).symm)
  omega

/-- The microgrid walk of the canonical suffix `q[j+1..]`. -/
def tailPt (N : ℕ) : Point := walkPt D.q (D.j + 1) N

theorem tail_unitStep (N : ℕ) : UnitStep (D.tailPt N) (D.tailPt (N + 1)) :=
  walkPt_unitStep (D.q_adj _)

/-- **GEO5 (v): the canonical suffix meets Γ only on the open right wall**, strictly below
`m_j` and above the baseline: the retained arc, the half-edge, the left connector and wall
and the bottom are all avoided. -/
theorem tail_meets {N : ℕ} (hN : N ≤ 4 * (D.K - (D.j + 1)))
    (hv : D.polygon.Visits (D.tailPt N)) :
    (D.tailPt N).1 = 4 * D.xj + 2 ∧ 4 * D.Y < (D.tailPt N).2 ∧ (D.tailPt N).2 < 4 * D.yj := by
  obtain ⟨hL4, hL5, hL6, -, -, -, -, -, -, ha, hx, hya, hyj⟩ := D.facts
  have hK := D.hK
  obtain ⟨v, hvdef⟩ : ∃ v, v = D.j + 1 + N / 4 := ⟨_, rfl⟩
  have hvK : v ≤ D.K := by omega
  have hxA := D.tail_x (v := v) (by omega)
  have hxB := D.tail_x (v := v + 1) (by omega)
  have hyA := D.Y_low v hvK
  have hT : D.tailPt N = segPt (D.q v) (D.q (v + 1)) (N % 4) := by rw [hvdef]; rfl
  have hk4 : N % 4 < 4 := Nat.mod_lt _ (by norm_num)
  by_cases hk : N % 4 = 0
  · -- a tile point `4 q_v`
    rw [hT, hk, segPt_zero] at hv ⊢
    exfalso
    rcases D.visits_cases hv with ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ |
        ⟨n, hn, e⟩ | ⟨n, hn, e⟩
    · simp only [f1, scale4Position, Prod.mk.injEq] at e; omega
    · have hs : D.a + n / 4 < D.j := by omega
      rw [f2_eq] at e
      obtain ⟨-, h0, h1⟩ := segPt_tile (D.adjP hs.le) (Nat.mod_lt _ (by norm_num)) e.symm
      exact D.tail_ne (u := D.a + n / 4) hs.le (by omega) hvK (position2_ext h0 h1).symm
    · simp only [f3, scale4Position, Prod.mk.injEq] at e
      have hm : n = 0 := by omega
      subst hm
      exact D.tail_ne le_rfl (by omega) hvK (position2_ext (by unfold xj at e; omega)
        (by unfold yj at e; omega))
    · simp only [f4, scale4Position, Prod.mk.injEq] at e; omega
    · simp only [f5, scale4Position, Prod.mk.injEq] at e; omega
    · simp only [f6, scale4Position, Prod.mk.injEq] at e; omega
  · have hvK1 : v + 1 ≤ D.K := by omega
    have hyB := D.Y_low (v + 1) hvK1
    rw [hT] at hv ⊢
    rcases D.visits_cases hv with ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ |
        ⟨n, hn, e⟩ | ⟨n, hn, e⟩
    · exfalso
      rcases segPt_cases (D.q_adj v) with ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ |
          ⟨h0, h1, e'⟩ <;> rw [e'] at e <;> (simp only [f1, Prod.mk.injEq] at e; try omega)
    · exfalso
      have hs : D.a + n / 4 < D.j := by omega
      rw [f2_eq] at e
      rcases segPt_meet (D.adjP hs.le) (D.q_adj v) (Nat.mod_lt _ (by norm_num)) hk4 e.symm
        with h' | h'
      · exact D.tail_ne hs.le (by omega) hvK h'.symm
      · exact D.tail_ne hs.le (by omega) hvK1 h'.symm
    · exfalso
      rw [f3_eq] at e
      rcases segPt_meet (D.adjP le_rfl) (D.q_adj v) (by omega) hk4 e.symm with h' | h'
      · exact D.tail_ne le_rfl (by omega) hvK h'.symm
      · exact D.tail_ne le_rfl (by omega) hvK1 h'.symm
    · by_cases hn0 : n = 0
      · exfalso
        subst hn0
        have em : D.f4 0 = segPt (D.P.vertexAt D.j) (D.P.vertexAt (D.j + 1)) 2 := by
          simp [f4, segPt, D.east_j.1, D.east_j.2, xj, yj]
        rw [em] at e
        rcases segPt_meet (D.adjP le_rfl) (D.q_adj v) (by norm_num) hk4 e.symm with h' | h'
        · exact D.tail_ne le_rfl (by omega) hvK h'.symm
        · exact D.tail_ne le_rfl (by omega) hvK1 h'.symm
      · rw [e]; simp only [f4, true_and]; omega
    · exfalso
      rcases segPt_cases (D.q_adj v) with ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ |
          ⟨h0, h1, e'⟩ <;> rw [e'] at e <;> (simp only [f5, Prod.mk.injEq] at e; try omega)
    · exfalso
      rcases segPt_cases (D.q_adj v) with ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ |
          ⟨h0, h1, e'⟩ <;> rw [e'] at e <;> (simp only [f6, Prod.mk.injEq] at e; try omega)

theorem tailPt_zero : D.tailPt 0 = scale4Position (D.q (D.j + 1)) := by
  rw [tailPt, walkPt_of_mod (by norm_num)]

/-- Off Γ, the parity is constant along the suffix walk. -/
theorem tail_parity_zero {M : ℕ} (hM : ∀ m ≤ M, ¬D.polygon.Visits (D.tailPt m)) :
    D.polygon.vertexParity (D.tailPt M) = 0 := by
  induction M with
  | zero => rw [D.tailPt_zero]; exact D.qj1_parity
  | succ M ih =>
    rw [← ih (fun m hm => hM m (by omega))]
    symm
    exact D.polygon.vertexParity_eq_of_unitStep (D.tail_unitStep M) (hM M (by omega))
      (hM (M + 1) le_rfl)

/-- **GEO5 (vi), general form: the first entry is through the downward `g_j`-ray.**  If the
suffix walk reaches an off-Γ point of parity one, then its first Γ-point is the midpoint of
a horizontal suffix bond in the column of `g_j`, strictly between the baseline and `g_j`,
and every earlier suffix point is off Γ with parity zero. -/
theorem first_entry {N : ℕ} (hN : N ≤ 4 * (D.K - (D.j + 1)))
    (hnv : ¬D.polygon.Visits (D.tailPt N)) (hpar : D.polygon.vertexParity (D.tailPt N) = 1) :
    ∃ b, D.j + 1 ≤ b ∧ b + 1 ≤ D.K ∧ 4 * (b - (D.j + 1)) + 2 < N ∧
      HorizontalAt (D.q b, D.q (b + 1)) D.xj ((D.q b) 1) ∧ D.Y < (D.q b) 1 ∧
      (D.q b) 1 < D.yj ∧ D.polygon.Visits (D.tailPt (4 * (b - (D.j + 1)) + 2)) ∧
      ∀ M < 4 * (b - (D.j + 1)) + 2,
        ¬D.polygon.Visits (D.tailPt M) ∧ D.polygon.vertexParity (D.tailPt M) = 0 := by
  classical
  have hex : ∃ M, M ≤ N ∧ D.polygon.Visits (D.tailPt M) := by
    by_contra hno
    push Not at hno
    have := D.tail_parity_zero (M := N) hno
    rw [hpar] at this
    exact absurd this (by decide)
  obtain ⟨M0, ⟨hM0N, hM0v⟩, hmin'⟩ : ∃ M0, (M0 ≤ N ∧ D.polygon.Visits (D.tailPt M0)) ∧
      ∀ m < M0, ¬(m ≤ N ∧ D.polygon.Visits (D.tailPt m)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hmin : ∀ m < M0, ¬D.polygon.Visits (D.tailPt m) := fun m hm hv =>
    hmin' m hm ⟨by omega, hv⟩
  have hM0lt : M0 < N := by
    rcases Nat.lt_or_ge M0 N with h | h
    · exact h
    · have hMN : M0 = N := by omega
      rw [hMN] at hM0v
      exact absurd hM0v hnv
  obtain ⟨hx, hy1, hy2⟩ := D.tail_meets (N := M0) (by omega) hM0v
  obtain ⟨b, hb⟩ : ∃ b, b = D.j + 1 + M0 / 4 := ⟨_, rfl⟩
  have hk4 : M0 % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hT : D.tailPt M0 = segPt (D.q b) (D.q (b + 1)) (M0 % 4) := by rw [hb]; rfl
  obtain ⟨hh, hyq⟩ := segPt_offcol (D.q_adj b) hk4 (c := D.xj) (m := 2)
    (y := (D.tailPt M0).2) (by norm_num) (by norm_num) (by rw [← hT]; exact Prod.ext hx rfl)
  have hk2 : M0 % 4 = 2 := by
    obtain ⟨-, -, hcol⟩ := hh
    dsimp only at hcol
    rcases segPt_cases (D.q_adj b) with ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ |
        ⟨h0, h1, e'⟩ <;> rw [e'] at hT <;> rw [hT] at hx <;> dsimp only at hx <;> omega
  have hM0 : M0 = 4 * (b - (D.j + 1)) + 2 := by omega
  refine ⟨b, by omega, by omega, by omega, hh, by omega, by omega, hM0 ▸ hM0v, ?_⟩
  intro M hM
  have hMv : ∀ m ≤ M, ¬D.polygon.Visits (D.tailPt m) := fun m hm => hmin m (by omega)
  exact ⟨hMv M le_rfl, D.tail_parity_zero hMv⟩

/-- The midpoint of a horizontal suffix bond is its suffix-walk point `4(k − j − 1) + 2`. -/
theorem tailPt_mid {k : ℕ} (hk : D.j + 1 ≤ k) {c r : ℤ}
    (hh : HorizontalAt (D.q k, D.q (k + 1)) c r) :
    D.tailPt (4 * (k - (D.j + 1)) + 2) = (4 * c + 2, 4 * r) := by
  have e1 : (4 * (k - (D.j + 1)) + 2) / 4 = k - (D.j + 1) := by omega
  have e2 : (4 * (k - (D.j + 1)) + 2) % 4 = 2 := by omega
  rw [tailPt, walkPt, e1, e2, show D.j + 1 + (k - (D.j + 1)) = k by omega]
  obtain ⟨h1, h2, h3⟩ := hh
  dsimp only at h1 h2 h3
  simp only [segPt, Prod.mk.injEq, Nat.cast_ofNat]
  omega

/-- **GEO5 (vi), consumer form: any suffix passage to a protected ray first crosses the
downward `g_j`-ray.**  If a suffix bond `q_k q_(k+1)` (`j + 1 ≤ k`, `k + 1 ≤ K`) hides a
protected `g_t` (horizontal in the column of `g_t`, below it), then an earlier suffix bond
`q_b q_(b+1)`, `j + 1 ≤ b < k`, is horizontal in the column of `g_j`, strictly between the
baseline and `g_j`; it is the first Γ-contact of the suffix walk, and every earlier suffix
point is off Γ with parity zero. -/
theorem first_crossing {t : ℕ} (ht : t < D.j)
    (heast : (D.P.vertexAt (t + 1)) 0 = (D.P.vertexAt t) 0 + 1 ∧
      (D.P.vertexAt (t + 1)) 1 = (D.P.vertexAt t) 1)
    (hvis : VisibleFrom (pathObstacles D.P) south (D.P.vertexAt t) (D.P.vertexAt (t + 1)))
    (hxt : (D.P.vertexAt t) 0 < D.xj) {k : ℕ} (hk : D.j + 1 ≤ k) (hkK : k + 1 ≤ D.K) {r : ℤ}
    (hhide : HorizontalAt (D.q k, D.q (k + 1)) ((D.P.vertexAt t) 0) r)
    (hr : r < (D.P.vertexAt t) 1) :
    ∃ b, D.j + 1 ≤ b ∧ b < k ∧ HorizontalAt (D.q b, D.q (b + 1)) D.xj ((D.q b) 1) ∧
      D.Y < (D.q b) 1 ∧ (D.q b) 1 < D.yj ∧
      D.polygon.Visits (D.tailPt (4 * (b - (D.j + 1)) + 2)) ∧
      ∀ M < 4 * (b - (D.j + 1)) + 2,
        ¬D.polygon.Visits (D.tailPt M) ∧ D.polygon.vertexParity (D.tailPt M) = 0 := by
  have hrY : D.Y + 2 ≤ r := by
    have := D.Y_low k (by omega)
    rw [← hhide.1]; exact this
  have hmid := D.tailPt_mid hk hhide
  obtain ⟨b, hb1, hb2, hb3, hh, hy1, hy2, hbv, hpre⟩ := D.first_entry
    (N := 4 * (k - (D.j + 1)) + 2) (by omega)
    (by rw [hmid]; exact D.ray_not_visits ht heast hvis hxt (by omega) (by omega))
    (by rw [hmid]; exact D.ray_parity ht heast hvis hxt (by omega) (by omega))
  exact ⟨b, hb1, by omega, hh, hy1, hy2, hbv, hpre⟩


/-- A point of the open downward ray of an east bond `g_t` is `(4 x_t + 2, h)`, `h < 4 y_t`. -/
theorem onOpenRay_south {t : ℕ}
    (heast : (D.P.vertexAt (t + 1)) 0 = (D.P.vertexAt t) 0 + 1 ∧
      (D.P.vertexAt (t + 1)) 1 = (D.P.vertexAt t) 1) {z : Point}
    (hz : OnOpenRay (scale4Midpoint (D.P.vertexAt t) (D.P.vertexAt (t + 1))) south z) :
    z = (4 * (D.P.vertexAt t) 0 + 2, z.2) ∧ z.2 < 4 * (D.P.vertexAt t) 1 := by
  obtain ⟨k, hk, hz1, hz2⟩ := hz
  rw [stepVector_south] at hz1 hz2
  simp only [scale4Midpoint, heast.1, heast.2, mul_zero, add_zero, mul_neg, mul_one] at hz1 hz2
  exact ⟨Prod.ext (by simp only; omega) rfl, by omega⟩

end PumpPolygonData

/-- **GEO5** (plan §7.10 `canonicalPump_polygon`; D r04 C.1 / D r08 C4, checked P r05 D1,
F r05 D1; formalization target D14).  For the canonical positional pump data `D`, the
six-piece polygon Γ (`D.polygon`) on the 4× microgrid satisfies:

1. Γ is a nondegenerate simple cycle;
2. for every protected `t < j` (east `g_t`, whole-`P` south-visible, `x(m_t) < x(m_j)`),
   every point of the open downward ray of `g_t` above the baseline is off Γ with GEO1
   parity one;
3. the first suffix vertex is `q_(j+1) = P_(j+1)`; it is off Γ with parity zero;
4. every suffix vertex `q_v`, `v ≥ j + 1`, is `P_s + rΔ` with `i + 1 ≤ s ≤ j`, `r ≥ 1`;
5. the suffix walk `q[j+1..K]` meets Γ only on the open right wall (column of `m_j`,
   strictly between the baseline and `m_j`);
6. any suffix bond `q_k q_(k+1)` hiding a protected `g_t` is preceded by a first Γ-contact
   at a horizontal suffix bond `q_b q_(b+1)`, `j + 1 ≤ b < k`, in the column of `g_j`,
   strictly between the baseline and `g_j`, with every earlier suffix point off Γ and of
   parity zero.

No Jordan or two-component theorem is used or asserted: "inside" is GEO1 parity. -/
theorem canonicalPump_polygon (D : PumpPolygonData) :
    D.polygon.IsSimple ∧
      (∀ t < D.j, ((D.P.vertexAt (t + 1)) 0 = (D.P.vertexAt t) 0 + 1 ∧
          (D.P.vertexAt (t + 1)) 1 = (D.P.vertexAt t) 1) →
        VisibleFrom (pathObstacles D.P) south (D.P.vertexAt t) (D.P.vertexAt (t + 1)) →
        (D.P.vertexAt t) 0 < (D.P.vertexAt D.j) 0 →
        ∀ z, OnOpenRay (scale4Midpoint (D.P.vertexAt t) (D.P.vertexAt (t + 1))) south z →
          4 * D.Y < z.2 → ¬D.polygon.Visits z ∧ D.polygon.vertexParity z = 1) ∧
      (D.q (D.j + 1) = D.P.vertexAt (D.j + 1) ∧
        ¬D.polygon.Visits (scale4Position (D.q (D.j + 1))) ∧
        D.polygon.vertexParity (scale4Position (D.q (D.j + 1))) = 0) ∧
      (∀ v, D.j + 1 ≤ v → ∃ s r : ℕ, D.i + 1 ≤ s ∧ s ≤ D.j ∧ 1 ≤ r ∧
        D.q v = Position.translate (r • (D.P.vertexAt D.j - D.P.vertexAt D.i))
          (D.P.vertexAt s)) ∧
      (∀ N ≤ 4 * (D.K - (D.j + 1)), D.polygon.Visits (D.tailPt N) →
        (D.tailPt N).1 = 4 * (D.P.vertexAt D.j) 0 + 2 ∧ 4 * D.Y < (D.tailPt N).2 ∧
          (D.tailPt N).2 < 4 * (D.P.vertexAt D.j) 1) ∧
      (∀ t < D.j, ((D.P.vertexAt (t + 1)) 0 = (D.P.vertexAt t) 0 + 1 ∧
          (D.P.vertexAt (t + 1)) 1 = (D.P.vertexAt t) 1) →
        VisibleFrom (pathObstacles D.P) south (D.P.vertexAt t) (D.P.vertexAt (t + 1)) →
        (D.P.vertexAt t) 0 < (D.P.vertexAt D.j) 0 →
        ∀ k, D.j + 1 ≤ k → k + 1 ≤ D.K → ∀ r : ℤ,
          HorizontalAt (D.q k, D.q (k + 1)) ((D.P.vertexAt t) 0) r →
          r < (D.P.vertexAt t) 1 →
          ∃ b, D.j + 1 ≤ b ∧ b < k ∧
            HorizontalAt (D.q b, D.q (b + 1)) ((D.P.vertexAt D.j) 0) ((D.q b) 1) ∧
            D.Y < (D.q b) 1 ∧ (D.q b) 1 < (D.P.vertexAt D.j) 1 ∧
            D.polygon.Visits (D.tailPt (4 * (b - (D.j + 1)) + 2)) ∧
            ∀ M < 4 * (b - (D.j + 1)) + 2,
              ¬D.polygon.Visits (D.tailPt M) ∧ D.polygon.vertexParity (D.tailPt M) = 0) := by
  refine ⟨D.polygon_isSimple, ?_, ⟨D.q_succ_j, D.qj1_not_visits, D.qj1_parity⟩, D.tail_form,
    fun N hN hv => D.tail_meets hN hv, ?_⟩
  · intro t ht heast hvis hxt z hz hzY
    obtain ⟨hz1, hz2⟩ := D.onOpenRay_south heast hz
    rw [hz1]
    exact ⟨D.ray_not_visits ht heast hvis hxt hzY hz2, D.ray_parity ht heast hvis hxt hzY hz2⟩
  · intro t ht heast hvis hxt k hk hkK r hh hr
    exact D.first_crossing ht heast hvis hxt hk hkK hh hr

/-- The global prefix minimum is attained (the canonical index `a`). -/
theorem exists_globalMin (P : LatticePath 2) (j : ℕ) :
    ∃ a ≤ j, ∀ s ≤ j, (P.vertexAt a) 0 ≤ (P.vertexAt s) 0 := by
  obtain ⟨a, ha, hmin⟩ := (Finset.range (j + 1)).exists_min_image (fun s => (P.vertexAt s) 0)
    ⟨0, by simp⟩
  exact ⟨a, by simpa [Nat.lt_succ_iff] using ha,
    fun s hs => hmin s (by simpa [Nat.lt_succ_iff] using hs)⟩

/-- A low baseline exists (at least two below every vertex of `q[0..K]`). -/
theorem exists_baseline (q : ℕ → Position 2) (K : ℕ) : ∃ Y : ℤ, ∀ v ≤ K, Y + 2 ≤ (q v) 1 := by
  obtain ⟨m, -, hmin⟩ := (Finset.range (K + 1)).exists_min_image (fun v => (q v) 1) ⟨0, by simp⟩
  exact ⟨(q m) 1 - 2, fun v hv => by
    have := hmin v (by simpa [Nat.lt_succ_iff] using hv); omega⟩

/-! ### The west case: VIS4 reflection of the whole data -/

theorem reflectPoint_zero (x : Point) : reflectPoint 0 x = (-x.1, x.2) := by
  simp [reflectPoint]

theorem reflectPosition_sub (i : Fin 2) (a b : Position 2) :
    reflectPosition i (a - b) = reflectPosition i a - reflectPosition i b := by
  funext k; simp only [reflectPosition, Pi.sub_apply]; split_ifs <;> ring

theorem reflectPosition_nsmul (i : Fin 2) (r : ℕ) (a : Position 2) :
    reflectPosition i (r • a) = r • reflectPosition i a := by
  funext k; simp only [Pi.smul_apply, reflectPosition]; split_ifs <;> simp [smul_neg]

/-- Vertex access commutes with the VIS4 reflection of a lattice path. -/
theorem vertexAt_reflect (i : Fin 2) (P : LatticePath 2) (s : ℕ) :
    (LatticePath.reflect i P).vertexAt s = reflectPosition i (P.vertexAt s) := by
  have h0 : reflectPosition i (0 : Position 2) = 0 := by
    funext k; simp [reflectPosition]
  simp only [LatticePath.vertexAt, LatticePath.reflect, LatticePath.map]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P.vertices[s]? <;> simp [h0]

theorem length_reflect (i : Fin 2) (P : LatticePath 2) :
    (LatticePath.reflect i P).vertices.length = P.vertices.length := by
  simp [LatticePath.reflect, LatticePath.map]

@[simp] theorem reflectPosition_zero_fst (p : Position 2) : reflectPosition 0 p 0 = -p 0 :=
  (reflectPosition_zero_apply p).1

@[simp] theorem reflectPosition_zero_snd (p : Position 2) : reflectPosition 0 p 1 = p 1 :=
  (reflectPosition_zero_apply p).2

/-- Microgrid points of a bond commute with `x ↦ -x`. -/
theorem segPt_reflect (A B : Position 2) (k : ℕ) :
    segPt (reflectPosition 0 A) (reflectPosition 0 B) k = reflectPoint 0 (segPt A B k) := by
  rw [reflectPoint_zero]
  ext <;> simp only [segPt, reflectPosition_zero_fst, reflectPosition_zero_snd] <;> ring

theorem unitStep_reflect {p q : Point} (h : UnitStep p q) :
    UnitStep (reflectPoint 0 p) (reflectPoint 0 q) := by
  rw [reflectPoint_zero, reflectPoint_zero]
  unfold UnitStep at h ⊢
  dsimp only
  omega

/-- South visibility of a bond of a path is transported by `x ↦ -x` (VIS4,
`visible_signTransport` with `obstacles_reflect`). -/
theorem visible_south_reflect (P : LatticePath 2) (s : ℕ) :
    VisibleFrom (pathObstacles (LatticePath.reflect 0 P)) south
        ((LatticePath.reflect 0 P).vertexAt s) ((LatticePath.reflect 0 P).vertexAt (s + 1)) ↔
      VisibleFrom (pathObstacles P) south (P.vertexAt s) (P.vertexAt (s + 1)) := by
  have h := visible_signTransport 0 (pathObstacles P) south (P.vertexAt s) (P.vertexAt (s + 1))
  rw [reflectDirection_zero_east.2.2.2] at h
  rw [vertexAt_reflect, vertexAt_reflect, obstacles_reflect]
  exact h

namespace ClosedWalk

/-- The reflection `x ↦ -x` of a closed microgrid walk. -/
def reflectX (w : ClosedWalk) : ClosedWalk where
  length := w.length
  vertex n := reflectPoint 0 (w.vertex n)
  step i hi := unitStep_reflect (w.step i hi)
  closed := by rw [w.closed]

@[simp] theorem reflectX_length (w : ClosedWalk) : w.reflectX.length = w.length := rfl

@[simp] theorem reflectX_vertex (w : ClosedWalk) (n : ℕ) :
    w.reflectX.vertex n = reflectPoint 0 (w.vertex n) := rfl

theorem visits_reflectX (w : ClosedWalk) (p : Point) :
    w.reflectX.Visits p ↔ w.Visits (reflectPoint 0 p) := by
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    rw [← h, reflectX_vertex, reflectPoint_reflectPoint]
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    rw [reflectX_vertex, h, reflectPoint_reflectPoint]

theorem isSimple_reflectX {w : ClosedWalk} (hs : w.IsSimple) : w.reflectX.IsSimple := by
  refine ⟨hs.1, fun i hi j hj h => hs.2 i hi j hj ?_⟩
  have := congrArg (reflectPoint 0) h
  simpa only [reflectX_vertex, reflectPoint_reflectPoint] using this

/-- Ray crossings are transported: cell `(a, b)` goes to cell `(-a - 1, b)`. -/
theorem crossingCount_reflectX (w : ClosedWalk) (c : Cell) :
    w.reflectX.crossingCount (-c.1 - 1, c.2) = w.crossingCount c := by
  unfold crossingCount
  congr 1
  refine Finset.filter_congr (fun i _ => ?_)
  rw [reflectX_vertex, reflectX_vertex, reflectPoint_zero, reflectPoint_zero]
  simp only [RayCross]
  constructor <;> intro h <;> omega

/-- **Parity transport off the walk.**  At a point whose reflection is off `w`, the GEO1
vertex parity of the reflected walk equals that of `w` at the reflected point (the four
cells at an unvisited point have one parity, `parity_east_of_not_visits`). -/
theorem vertexParity_reflectX (w : ClosedWalk) {p : Point} (hp : ¬w.Visits (reflectPoint 0 p)) :
    w.reflectX.vertexParity p = w.vertexParity (reflectPoint 0 p) := by
  rw [reflectPoint_zero] at hp ⊢
  have e : w.reflectX.crossingCount p = w.crossingCount (-p.1 - 1, p.2) := by
    rw [← w.crossingCount_reflectX]
    congr 1
    exact Prod.ext (by dsimp only; ring) rfl
  have h2 := w.parity_east_of_not_visits (-p.1 - 1) p.2 (Or.inl (by simpa using hp))
  rw [show (-p.1 - 1 + 1, p.2) = ((-p.1, p.2) : Point) by simp] at h2
  unfold vertexParity parity at *
  rw [e]
  exact h2.symm

end ClosedWalk

/-- **GEO5 data, west case** (the VIS4 mirror of `PumpPolygonData`).  As
`PumpPolygonData`, with `g_i`, `g_j` pointing **west**, `g_j` south-visible in the whole of
`P`, `Δ_x < 0`, and `a` attaining the global prefix **maximum** `x_max = max x(P[0..j])`. -/
structure PumpPolygonDataWest where
  /-- The original path. -/
  P : LatticePath 2
  /-- First pump index. -/
  i : ℕ
  /-- Second pump index. -/
  j : ℕ
  hij : i < j
  hj : j + 1 < P.vertices.length
  west_i : (P.vertexAt (i + 1)) 0 = (P.vertexAt i) 0 - 1 ∧
    (P.vertexAt (i + 1)) 1 = (P.vertexAt i) 1
  west_j : (P.vertexAt (j + 1)) 0 = (P.vertexAt j) 0 - 1 ∧
    (P.vertexAt (j + 1)) 1 = (P.vertexAt j) 1
  vis_j : VisibleFrom (pathObstacles P) south (P.vertexAt j) (P.vertexAt (j + 1))
  dx_neg : (P.vertexAt j) 0 < (P.vertexAt i) 0
  /-- The positional pump sequence. -/
  q : ℕ → Position 2
  q_prefix : ∀ v ≤ j, q v = P.vertexAt v
  q_period : ∀ v, i ≤ v → q (v + (j - i)) = Position.translate (P.vertexAt j - P.vertexAt i) (q v)
  /-- Last index of the simple pump prefix. -/
  K : ℕ
  hK : j + 1 ≤ K
  q_simple : ∀ u ≤ K, ∀ v ≤ K, q u = q v → u = v
  /-- An index attaining the global prefix maximum of `x` over `P[0..j]`. -/
  a : ℕ
  a_le : a ≤ j
  a_max : ∀ s ≤ j, (P.vertexAt s) 0 ≤ (P.vertexAt a) 0
  /-- The low baseline. -/
  Y : ℤ
  Y_low : ∀ v ≤ K, Y + 2 ≤ (q v) 1

namespace PumpPolygonDataWest

variable (D : PumpPolygonDataWest)

private theorem rp0 (p : Position 2) : reflectPosition 0 p 0 = -p 0 :=
  (reflectPosition_zero_apply p).1
private theorem rp1 (p : Position 2) : reflectPosition 0 p 1 = p 1 :=
  (reflectPosition_zero_apply p).2

/-- **The VIS4 reflection of the whole west data** (`x ↦ -x` on `P` and `q`): east data. -/
def toEast : PumpPolygonData where
  P := LatticePath.reflect 0 D.P
  i := D.i
  j := D.j
  hij := D.hij
  hj := by rw [length_reflect]; exact D.hj
  east_i := by
    rw [vertexAt_reflect, vertexAt_reflect, rp0, rp0, rp1, rp1]
    exact ⟨by rw [D.west_i.1]; ring, D.west_i.2⟩
  east_j := by
    rw [vertexAt_reflect, vertexAt_reflect, rp0, rp0, rp1, rp1]
    exact ⟨by rw [D.west_j.1]; ring, D.west_j.2⟩
  vis_j := (visible_south_reflect D.P D.j).mpr D.vis_j
  dx_pos := by rw [vertexAt_reflect, vertexAt_reflect, rp0, rp0]; have := D.dx_neg; omega
  q v := reflectPosition 0 (D.q v)
  q_prefix v hv := by rw [D.q_prefix v hv, vertexAt_reflect]
  q_period v hv := by
    rw [D.q_period v hv, reflectPosition_translate, vertexAt_reflect, vertexAt_reflect,
      reflectPosition_sub]
  K := D.K
  hK := D.hK
  q_simple u hu v hv h := D.q_simple u hu v hv (reflectPosition_injective 0 h)
  a := D.a
  a_le := D.a_le
  a_min s hs := by
    rw [vertexAt_reflect, vertexAt_reflect, rp0, rp0]; have := D.a_max s hs; omega
  Y := D.Y
  Y_low v hv := by rw [rp1]; exact D.Y_low v hv

@[simp] theorem toEast_i : D.toEast.i = D.i := rfl
@[simp] theorem toEast_j : D.toEast.j = D.j := rfl
@[simp] theorem toEast_K : D.toEast.K = D.K := rfl
@[simp] theorem toEast_Y : D.toEast.Y = D.Y := rfl
@[simp] theorem toEast_q (v : ℕ) : D.toEast.q v = reflectPosition 0 (D.q v) := rfl
@[simp] theorem toEast_P_vertexAt (s : ℕ) :
    D.toEast.P.vertexAt s = reflectPosition 0 (D.P.vertexAt s) := vertexAt_reflect 0 D.P s

/-- **The west canonical pump polygon**: the reflection of the east polygon of `toEast`. -/
def polygon : ClosedWalk := D.toEast.polygon.reflectX

/-- The microgrid walk of the west canonical suffix `q[j+1..]`. -/
def tailPt (N : ℕ) : Point := walkPt D.q (D.j + 1) N

theorem toEast_tailPt (N : ℕ) : D.toEast.tailPt N = reflectPoint 0 (D.tailPt N) := by
  show segPt (reflectPosition 0 (D.q _)) (reflectPosition 0 (D.q _)) _ = _
  exact segPt_reflect _ _ _

theorem visits_iff (p : Point) :
    D.polygon.Visits p ↔ D.toEast.polygon.Visits (reflectPoint 0 p) :=
  ClosedWalk.visits_reflectX _ p

theorem vertexParity_eq {p : Point} (hp : ¬D.toEast.polygon.Visits (reflectPoint 0 p)) :
    D.polygon.vertexParity p = D.toEast.polygon.vertexParity (reflectPoint 0 p) :=
  ClosedWalk.vertexParity_reflectX _ hp

end PumpPolygonDataWest

/-- **GEO5, west case** (plan §7.10 `canonicalPump_polygon`; the VIS4 mirror, obtained by
reflecting the whole data, `Tile.Geometry.Planar.PumpPolygonDataWest.toEast`, and applying
`Tile.Geometry.Planar.canonicalPump_polygon`).  For west data `D` (`g_i`, `g_j` west,
`Δ_x < 0`, `a` a global prefix maximum), the polygon `D.polygon` satisfies the mirrored
conclusions:

1. it is a nondegenerate simple cycle;
2. for every protected `t < j` (west `g_t`, whole-`P` south-visible, `x(m_j) < x(m_t)`), every
   point of the open downward ray of `g_t` above the baseline is off Γ with parity one;
3. `q_(j+1) = P_(j+1)`, off Γ with parity zero;
4. every suffix vertex `q_v`, `v ≥ j + 1`, is `P_s + rΔ` with `i + 1 ≤ s ≤ j`, `r ≥ 1`;
5. the suffix walk meets Γ only on the open wall in the column of `m_j` (`x = 4x(P_j) − 2`),
   strictly between the baseline and `m_j`;
6. any suffix bond hiding a protected `g_t` (horizontal in the column of `g_t`, below it) is
   preceded by a first Γ-contact at a horizontal suffix bond in the column of `g_j`,
   strictly between the baseline and `g_j`, every earlier suffix point off Γ with parity zero.

Columns of west bonds are `x(P_(t+1)) = x(P_t) − 1`, as in `HorizontalAt`. -/
theorem canonicalPump_polygon_west (D : PumpPolygonDataWest) :
    D.polygon.IsSimple ∧
      (∀ t < D.j, ((D.P.vertexAt (t + 1)) 0 = (D.P.vertexAt t) 0 - 1 ∧
          (D.P.vertexAt (t + 1)) 1 = (D.P.vertexAt t) 1) →
        VisibleFrom (pathObstacles D.P) south (D.P.vertexAt t) (D.P.vertexAt (t + 1)) →
        (D.P.vertexAt D.j) 0 < (D.P.vertexAt t) 0 →
        ∀ z, OnOpenRay (scale4Midpoint (D.P.vertexAt t) (D.P.vertexAt (t + 1))) south z →
          4 * D.Y < z.2 → ¬D.polygon.Visits z ∧ D.polygon.vertexParity z = 1) ∧
      (D.q (D.j + 1) = D.P.vertexAt (D.j + 1) ∧
        ¬D.polygon.Visits (scale4Position (D.q (D.j + 1))) ∧
        D.polygon.vertexParity (scale4Position (D.q (D.j + 1))) = 0) ∧
      (∀ v, D.j + 1 ≤ v → ∃ s r : ℕ, D.i + 1 ≤ s ∧ s ≤ D.j ∧ 1 ≤ r ∧
        D.q v = Position.translate (r • (D.P.vertexAt D.j - D.P.vertexAt D.i))
          (D.P.vertexAt s)) ∧
      (∀ N ≤ 4 * (D.K - (D.j + 1)), D.polygon.Visits (D.tailPt N) →
        (D.tailPt N).1 = 4 * (D.P.vertexAt D.j) 0 - 2 ∧ 4 * D.Y < (D.tailPt N).2 ∧
          (D.tailPt N).2 < 4 * (D.P.vertexAt D.j) 1) ∧
      (∀ t < D.j, ((D.P.vertexAt (t + 1)) 0 = (D.P.vertexAt t) 0 - 1 ∧
          (D.P.vertexAt (t + 1)) 1 = (D.P.vertexAt t) 1) →
        VisibleFrom (pathObstacles D.P) south (D.P.vertexAt t) (D.P.vertexAt (t + 1)) →
        (D.P.vertexAt D.j) 0 < (D.P.vertexAt t) 0 →
        ∀ k, D.j + 1 ≤ k → k + 1 ≤ D.K → ∀ r : ℤ,
          HorizontalAt (D.q k, D.q (k + 1)) ((D.P.vertexAt (t + 1)) 0) r →
          r < (D.P.vertexAt t) 1 →
          ∃ b, D.j + 1 ≤ b ∧ b < k ∧
            HorizontalAt (D.q b, D.q (b + 1)) ((D.P.vertexAt (D.j + 1)) 0) ((D.q b) 1) ∧
            D.Y < (D.q b) 1 ∧ (D.q b) 1 < (D.P.vertexAt D.j) 1 ∧
            D.polygon.Visits (D.tailPt (4 * (b - (D.j + 1)) + 2)) ∧
            ∀ M < 4 * (b - (D.j + 1)) + 2,
              ¬D.polygon.Visits (D.tailPt M) ∧ D.polygon.vertexParity (D.tailPt M) = 0) := by
  have rp0 : ∀ p : Position 2, reflectPosition 0 p 0 = -p 0 :=
    fun p => (reflectPosition_zero_apply p).1
  have rp1 : ∀ p : Position 2, reflectPosition 0 p 1 = p 1 :=
    fun p => (reflectPosition_zero_apply p).2
  obtain ⟨E1, E2, ⟨E3a, E3b, E3c⟩, E4, E5, E6⟩ := canonicalPump_polygon D.toEast
  -- transport of the east hypotheses on a protected west bond
  have heast : ∀ t, ((D.P.vertexAt (t + 1)) 0 = (D.P.vertexAt t) 0 - 1 ∧
      (D.P.vertexAt (t + 1)) 1 = (D.P.vertexAt t) 1) →
      (D.toEast.P.vertexAt (t + 1)) 0 = (D.toEast.P.vertexAt t) 0 + 1 ∧
        (D.toEast.P.vertexAt (t + 1)) 1 = (D.toEast.P.vertexAt t) 1 := by
    intro t ht
    rw [D.toEast_P_vertexAt, D.toEast_P_vertexAt, rp0, rp0, rp1, rp1]
    exact ⟨by rw [ht.1]; ring, ht.2⟩
  have hxt : ∀ t, (D.P.vertexAt D.j) 0 < (D.P.vertexAt t) 0 →
      (D.toEast.P.vertexAt t) 0 < (D.toEast.P.vertexAt D.toEast.j) 0 := by
    intro t h
    rw [D.toEast_j, D.toEast_P_vertexAt, D.toEast_P_vertexAt, rp0, rp0]; omega
  have hvis : ∀ t, VisibleFrom (pathObstacles D.P) south (D.P.vertexAt t) (D.P.vertexAt (t + 1)) →
      VisibleFrom (pathObstacles D.toEast.P) south (D.toEast.P.vertexAt t)
        (D.toEast.P.vertexAt (t + 1)) := fun t h => (visible_south_reflect D.P t).mpr h
  refine ⟨ClosedWalk.isSimple_reflectX E1, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- (ii)
    intro t ht hw hv hx z hz hzY
    have hz' : OnOpenRay (scale4Midpoint (D.toEast.P.vertexAt t) (D.toEast.P.vertexAt (t + 1)))
        south (reflectPoint 0 z) := by
      rw [D.toEast_P_vertexAt, D.toEast_P_vertexAt, scale4Midpoint_reflect,
        ← reflectDirection_zero_east.2.2.2, onOpenRay_reflect]
      exact hz
    obtain ⟨n1, n2⟩ := E2 t ht (heast t hw) (hvis t hv) (hxt t hx) (reflectPoint 0 z) hz'
      (by rw [reflectPoint_zero]; exact hzY)
    exact ⟨fun h => n1 ((D.visits_iff z).mp h), by rw [D.vertexParity_eq n1]; exact n2⟩
  · -- (iii) first pumped tile
    rw [D.toEast_q, D.toEast_j, D.toEast_P_vertexAt] at E3a
    exact reflectPosition_injective 0 E3a
  · rw [D.visits_iff, ← scale4Position_reflect]
    exact E3b
  · have hnv : ¬D.toEast.polygon.Visits (reflectPoint 0 (scale4Position (D.q (D.j + 1)))) := by
      rw [← scale4Position_reflect]; exact E3b
    rw [D.vertexParity_eq hnv, ← scale4Position_reflect]
    exact E3c
  · -- (iv) tail form
    intro v hv
    obtain ⟨s, r, h1, h2, h3, h4⟩ := E4 v hv
    refine ⟨s, r, h1, h2, h3, reflectPosition_injective 0 ?_⟩
    simp only [D.toEast_q, D.toEast_i, D.toEast_j, D.toEast_P_vertexAt] at h4
    rw [h4, reflectPosition_translate, reflectPosition_nsmul, reflectPosition_sub]
  · -- (v) suffix meets Γ only on the open wall
    intro N hN hv
    have hv' : D.toEast.polygon.Visits (D.toEast.tailPt N) := by
      rw [D.toEast_tailPt]; exact (D.visits_iff _).mp hv
    obtain ⟨h1, h2, h3⟩ := E5 N hN hv'
    simp only [D.toEast_tailPt, reflectPoint_zero, D.toEast_j, D.toEast_Y, D.toEast_P_vertexAt,
      rp0, rp1] at h1 h2 h3
    exact ⟨by omega, h2, h3⟩
  · -- (vi) first crossing
    intro t ht hw hv hx k hk hkK r hh hr
    have hh' : HorizontalAt (D.toEast.q k, D.toEast.q (k + 1)) ((D.toEast.P.vertexAt t) 0) r := by
      have := (horizontalAt_reflect_zero (D.q k, D.q (k + 1)) _ r).mpr hh
      rw [D.toEast_P_vertexAt, rp0, show -(D.P.vertexAt t) 0 = -((D.P.vertexAt (t + 1)) 0) - 1 by
        rw [hw.1]; ring]
      exact this
    have hr' : r < (D.toEast.P.vertexAt t) 1 := by rw [D.toEast_P_vertexAt, rp1]; exact hr
    obtain ⟨b, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ :=
      E6 t ht (heast t hw) (hvis t hv) (hxt t hx) k hk hkK r hh' hr'
    simp only [D.toEast_q, D.toEast_j, D.toEast_Y, D.toEast_P_vertexAt, rp0, rp1] at hb3 hb4 hb5
    refine ⟨b, hb1, hb2, ?_, hb4, hb5, ?_, fun M hM => ?_⟩
    · rw [show -((D.P.vertexAt D.j) 0) = -((D.P.vertexAt (D.j + 1)) 0) - 1 by
        rw [D.west_j.1]; ring] at hb3
      exact (horizontalAt_reflect_zero (D.q b, D.q (b + 1)) _ _).mp hb3
    · rw [D.visits_iff, ← D.toEast_tailPt]; exact hb6
    · obtain ⟨n1, n2⟩ := hb7 M hM
      rw [D.toEast_tailPt] at n1 n2
      exact ⟨fun h => n1 ((D.visits_iff _).mp h), by rw [D.vertexParity_eq n1]; exact n2⟩

/-! ### Non-vacuity -/

namespace PolygonExample

/-- The straight path `(0,0) → (1,0) → (2,0)`. -/
def exPath : LatticePath 2 where
  vertices := [pos2 0 0, pos2 1 0, pos2 2 0]
  ne_nil := by simp
  chain := by
    refine List.IsChain.cons_cons (unitStep_ofPosition_iff.mp ?_)
      (List.IsChain.cons_cons (unitStep_ofPosition_iff.mp ?_) (List.isChain_singleton _)) <;>
      simp [UnitStep, Point.ofPosition, pos2]
  nodup := by
    have h01 : pos2 0 0 ≠ pos2 1 0 := fun h => by simpa [pos2] using congrFun h 0
    have h02 : pos2 0 0 ≠ pos2 2 0 := fun h => by simpa [pos2] using congrFun h 0
    have h12 : pos2 1 0 ≠ pos2 2 0 := fun h => by simpa [pos2] using congrFun h 0
    simp [h01, h02, h12]

theorem exPath_v0 : exPath.vertexAt 0 = pos2 0 0 := rfl
theorem exPath_v1 : exPath.vertexAt 1 = pos2 1 0 := rfl
theorem exPath_v2 : exPath.vertexAt 2 = pos2 2 0 := rfl

/-- The pump sequence `q = exPath.pumpPos 0 1` is `n ↦ (n, 0)`. -/
theorem exPump_eq (n : ℕ) : exPath.pumpPos 0 1 n = pos2 n 0 := by
  induction n with
  | zero => rw [exPath.pumpPos_prefix (by norm_num) (by norm_num), exPath_v0]; simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [exPath.pumpPos_prefix (by norm_num) le_rfl, exPath_v1]; simp
    · have := exPath.pumpPos_period (i := 0) (j := 1) (by norm_num) n (Nat.zero_le _)
      rw [show n + (1 - 0) = n + 1 by omega] at this
      rw [this, ih, exPath_v1, exPath_v0]
      apply position2_ext <;> simp [Position.translate, pos2] <;> omega

/-- The canonical data for `exPath`, `i = 0`, `j = 1`, `q = pumpPos`, `K = 3`, `a = 0`,
`Y = −2`. -/
def exData : PumpPolygonData where
  P := exPath
  i := 0
  j := 1
  hij := by norm_num
  hj := by simp [exPath]
  east_i := by simp [exPath_v0, exPath_v1, pos2]
  east_j := by simp [exPath_v1, exPath_v2, pos2]
  vis_j := by
    have hb : (exPath.vertexAt 1, exPath.vertexAt 2) ∈ exPath.bonds :=
      exPath.bond_vertexAt (by simp [exPath])
    have hh : HorizontalAt (exPath.vertexAt 1, exPath.vertexAt 2) ((exPath.vertexAt 1) 0)
        ((exPath.vertexAt 1) 1) := by
      simp [HorizontalAt, exPath_v1, exPath_v2, pos2]
    rw [visible_openRay exPath hb hh]
    intro s hs r hr hne
    simp only [LatticePath.bonds, exPath, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · simp [HorizontalAt, exPath_v1, pos2] at hr
    · exact absurd rfl hne
  dx_pos := by simp [exPath_v0, exPath_v1, pos2]
  q := exPath.pumpPos 0 1
  q_prefix := fun v hv => exPath.pumpPos_prefix (by norm_num) hv
  q_period := fun v hv => exPath.pumpPos_period (by norm_num) v hv
  K := 3
  hK := by norm_num
  q_simple := by
    intro u _ v _ h
    rw [exPump_eq, exPump_eq] at h
    have := congrFun h 0
    simp [pos2] at this
    exact this
  a := 0
  a_le := by norm_num
  a_min := by
    intro s hs
    interval_cases s <;> simp [exPath_v0, exPath_v1, pos2]
  Y := -2
  Y_low := by
    intro v _
    rw [exPump_eq]
    simp [pos2]

/-- **Non-vacuity of GEO5.**  On the explicit data `exData` (whose pump sequence is the
positional pump `pumpPos`, i.e. actually produced), all GEO5 conclusions hold; in particular
the polygon is simple, the ray of the protected bond `g_0` has parity one at `(2, −1)`, and
the first pumped tile `(2, 0)` has parity zero. -/
theorem example_polygon :
    exData.polygon.IsSimple ∧ exData.polygon.vertexParity (2, -1) = 1 ∧
      exData.polygon.vertexParity (scale4Position (exData.q 2)) = 0 := by
  obtain ⟨h1, h2, ⟨-, -, h3⟩, -⟩ := canonicalPump_polygon exData
  refine ⟨h1, ?_, h3⟩
  have hray := (h2 0 (by decide) (by simp [exData, exPath_v0, exPath_v1, pos2])
    (by
      have hb : (exPath.vertexAt 0, exPath.vertexAt 1) ∈ exPath.bonds :=
        exPath.bond_vertexAt (by simp [exPath])
      have hh : HorizontalAt (exPath.vertexAt 0, exPath.vertexAt 1) ((exPath.vertexAt 0) 0)
          ((exPath.vertexAt 0) 1) := by
        simp [HorizontalAt, exPath_v0, exPath_v1, pos2]
      change VisibleFrom (pathObstacles exPath) south (exPath.vertexAt 0) (exPath.vertexAt 1)
      rw [visible_openRay exPath hb hh]
      intro s hs r hr hne
      simp only [LatticePath.bonds, exPath, List.tail_cons, List.zip_cons_cons,
        List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact absurd rfl hne
      · simp [HorizontalAt, exPath_v0, pos2] at hr)
    (by simp [exData, exPath_v0, exPath_v1, pos2]) (2, -1) ?_ ?_).2
  · exact hray
  · refine ⟨1, by norm_num, ?_, ?_⟩ <;>
      simp [exData, exPath_v0, exPath_v1, scale4Midpoint, stepVector_south, pos2]
  · simp [exData]


/-- The straight west path `(0,0) → (-1,0) → (-2,0)`. -/
def exPathW : LatticePath 2 where
  vertices := [pos2 0 0, pos2 (-1) 0, pos2 (-2) 0]
  ne_nil := by simp
  chain := by
    refine List.IsChain.cons_cons (unitStep_ofPosition_iff.mp ?_)
      (List.IsChain.cons_cons (unitStep_ofPosition_iff.mp ?_) (List.isChain_singleton _)) <;>
      simp [UnitStep, Point.ofPosition, pos2]
  nodup := by
    have h01 : pos2 0 0 ≠ pos2 (-1) 0 := fun h => by simpa [pos2] using congrFun h 0
    have h02 : pos2 0 0 ≠ pos2 (-2) 0 := fun h => by simpa [pos2] using congrFun h 0
    have h12 : pos2 (-1) 0 ≠ pos2 (-2) 0 := fun h => by simpa [pos2] using congrFun h 0
    simp [h01, h02, h12]

theorem exPathW_v0 : exPathW.vertexAt 0 = pos2 0 0 := rfl
theorem exPathW_v1 : exPathW.vertexAt 1 = pos2 (-1) 0 := rfl
theorem exPathW_v2 : exPathW.vertexAt 2 = pos2 (-2) 0 := rfl

/-- The pump sequence `exPathW.pumpPos 0 1` is `n ↦ (-n, 0)`. -/
theorem exPumpW_eq (n : ℕ) : exPathW.pumpPos 0 1 n = pos2 (-(n : ℤ)) 0 := by
  induction n with
  | zero => rw [exPathW.pumpPos_prefix (by norm_num) (by norm_num), exPathW_v0]; simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [exPathW.pumpPos_prefix (by norm_num) le_rfl, exPathW_v1]; simp
    · have := exPathW.pumpPos_period (i := 0) (j := 1) (by norm_num) n (Nat.zero_le _)
      rw [show n + (1 - 0) = n + 1 by omega] at this
      rw [this, ih, exPathW_v1, exPathW_v0]
      apply position2_ext <;> simp [Position.translate, pos2] <;> omega

/-- The west data for `exPathW`, `i = 0`, `j = 1`, `q = pumpPos`, `K = 3`, `a = 0`, `Y = −2`. -/
def exDataW : PumpPolygonDataWest where
  P := exPathW
  i := 0
  j := 1
  hij := by norm_num
  hj := by simp [exPathW]
  west_i := by simp [exPathW_v0, exPathW_v1, pos2]
  west_j := by simp [exPathW_v1, exPathW_v2, pos2]
  vis_j := by
    have hb : (exPathW.vertexAt 1, exPathW.vertexAt 2) ∈ exPathW.bonds :=
      exPathW.bond_vertexAt (by simp [exPathW])
    have hh : HorizontalAt (exPathW.vertexAt 1, exPathW.vertexAt 2) ((exPathW.vertexAt 2) 0)
        ((exPathW.vertexAt 1) 1) := by
      simp [HorizontalAt, exPathW_v1, exPathW_v2, pos2]
    rw [visible_openRay exPathW hb hh]
    intro s hs r hr hne
    simp only [LatticePath.bonds, exPathW, List.tail_cons, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · simp [HorizontalAt, exPathW_v2, pos2] at hr
    · exact absurd rfl hne
  dx_neg := by simp [exPathW_v0, exPathW_v1, pos2]
  q := exPathW.pumpPos 0 1
  q_prefix := fun v hv => exPathW.pumpPos_prefix (by norm_num) hv
  q_period := fun v hv => exPathW.pumpPos_period (by norm_num) v hv
  K := 3
  hK := by norm_num
  q_simple := by
    intro u _ v _ h
    rw [exPumpW_eq, exPumpW_eq] at h
    have := congrFun h 0
    simp [pos2] at this
    exact this
  a := 0
  a_le := by norm_num
  a_max := by
    intro s hs
    interval_cases s <;> simp [exPathW_v0, exPathW_v1, pos2]
  Y := -2
  Y_low := by
    intro v _
    rw [exPumpW_eq]
    simp [pos2]

/-- **Non-vacuity of GEO5, west case.**  On the explicit west data `exDataW` (pump sequence
produced by `pumpPos`), the west polygon is simple, the downward ray of the protected west
bond `g_0` has parity one at `(-2, -1)`, and the first pumped tile `(-2, 0)` has parity zero. -/
theorem example_polygon_west :
    exDataW.polygon.IsSimple ∧ exDataW.polygon.vertexParity (-2, -1) = 1 ∧
      exDataW.polygon.vertexParity (scale4Position (exDataW.q 2)) = 0 := by
  obtain ⟨h1, h2, ⟨-, -, h3⟩, -⟩ := canonicalPump_polygon_west exDataW
  refine ⟨h1, ?_, h3⟩
  have hray := (h2 0 (by decide) (by simp [exDataW, exPathW_v0, exPathW_v1, pos2])
    (by
      have hb : (exPathW.vertexAt 0, exPathW.vertexAt 1) ∈ exPathW.bonds :=
        exPathW.bond_vertexAt (by simp [exPathW])
      have hh : HorizontalAt (exPathW.vertexAt 0, exPathW.vertexAt 1) ((exPathW.vertexAt 1) 0)
          ((exPathW.vertexAt 0) 1) := by
        simp [HorizontalAt, exPathW_v0, exPathW_v1, pos2]
      change VisibleFrom (pathObstacles exPathW) south (exPathW.vertexAt 0) (exPathW.vertexAt 1)
      rw [visible_openRay exPathW hb hh]
      intro s hs r hr hne
      simp only [LatticePath.bonds, exPathW, List.tail_cons, List.zip_cons_cons,
        List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact absurd rfl hne
      · simp [HorizontalAt, exPathW_v1, pos2] at hr)
    (by simp [exDataW, exPathW_v0, exPathW_v1, pos2]) (-2, -1) ?_ ?_).2
  · exact hray
  · refine ⟨1, by norm_num, ?_, ?_⟩ <;>
      simp [exDataW, exPathW_v0, exPathW_v1, scale4Midpoint, stepVector_south, pos2]
  · simp [exDataW]

end PolygonExample

end Planar
end Geometry
end Tile
