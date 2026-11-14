/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Successful
import Tile.MW17.PumpVisibility
import Tile.ATAM.Paths.Pump

/-!
# MW17: column order of visible bonds and pump-visibility consumers

Plan §7.10 row `MW17/Visibility` (contract: *supplied REP data; no Repeat import*), nodes
VIS2, VIS3′ (consumer form), VIS3e, P4L.  Paper proofs: D r04 C.2 (consumer form, endpoint `g_j`),
P r02 E2 and F r03 §C.2 (VIS3e, P4L), D r04 C.3 (consumer table), P r07 / D r08
"Supplied REP data" convention (PLAN §7.1 item 5: a data-only record, no `Repeat` import).

**Supplied REP data** (`RepData`).  For a planar typed path `P`, a sign `ε` (east for
`positive`), the integer column `c` of the line `ℓ` (`ℓ_x = c + 1/2`) and the scale `m`: indices
`p < i < j`, `j + 1 < |P|`; the bonds `g_p`, `g_i`, `g_j` horizontal with orientation `ε` and
south-visible in the whole of `P`; `g_p` in column `c`; equal output glue of `P_i` and `P_j` on
the face `ε`; `ε(x(P_i) − ℓ_x) > 0`; `εΔ_x ≥ 3m`; `|Δ_y| ≤ 3m`, `Δ = P_j − P_i`.  Its existence
(the REP producer) is not claimed here.

* **VIS2** (`visible_columnOrder`; MW17 Lemma 5.3 / Corollary 5.4 with the printed weak
  premise, P r02 E1, F r03 §C.1).  If `g_i`, `g_j` are bonds of orientation `ε`, both
  south-visible in the whole simple path, `ε x(m_i) < ε x(m_j)`, and a later vertex `P_k`,
  `k > max(i, j)`, is weakly right of, weakly left of, or weakly above every vertex of
  `P[min..max]`, then `i < j`.  Proof (east): otherwise `j + 2 ≤ i` and the six-piece polygon
  (arc `P[j+1..i]`, half-edge to `m_i`, downward `g_i`-ray, baseline below `P`, upward `g_j`-ray,
  half-edge `m_j → P_(j+1)`; `OrderPolygonData`) is a simple cycle; `4P_(i+1)` has GEO1 parity
  one (test column `x = 4x_i + 3`), `4P_k` has parity zero (outside a box bounded by the
  witness coordinate), and the microgrid walk along `P[i+1..k]` meets no polygon point
  (simplicity of `P`, whole-`P` visibility of `g_i` and `g_j`, the baseline).  West: VIS4
  reflection.  The left clause is an addition; the printed right-or-above clause is covered.
* **VIS3′, consumer form** (`pump_keeps_visible_of_rep`).  For any simple prefix
  `Q = q[0..r)`, `r > j`, of the pump word, `g_p` and `g_i` stay south-visible in `Q`.  The
  column order needed by the core is read off the supplied data:
  `ε x(m_p) < ε x(m_i) < ε x(m_j)` (from `ε(x(P_i) − ℓ_x) > 0` and `εΔ_x > 0`); the original
  h-tile is not needed for it.
* **VIS3e** (`pump_join_visible`).  If `Q = q[0..r)` stops at `r` because `q_r` lies on a
  configuration `σ` avoided by `P` (the seed) or repeats an earlier position, then `r > j + 1`:
  the joining node `q_(j+1)` is at the original position `P_(j+1)`, `q_j = P_j` (same tile, same
  output glue), the step `q_j → q_(j+1)` is positive, the bond `g_j` is a bond of `Q`, and if
  `g_i` is visible in `Q` then so is `g_j` (an obscuring bond after `j` rewinds by one period to
  an obscurer of `g_i`; both endpoint indices exceed `i`).
* **P4L** (`pump_lowestCrossing_preserved`).  For every simple prefix `Q = q[0..r)`, `r > j`,
  the original `g_p` (typed endpoints unchanged) is a bond of `Q` and is the unique
  south-visible horizontal bond of `Q` in column `c`, i.e. the unique lowest crossing of `ℓ`.

## Exported declarations (plan §7.10 row `MW17/Visibility`)

* `Tile.MW17.SignedAt`, `Tile.MW17.VisibleAt`, `Tile.MW17.bondColumn`,
  `Tile.MW17.SignedAt.horizontalAt` — signed horizontal bonds and their columns.
* `Tile.MW17.horizontalAt_translate` — translation of horizontal bonds.
* `Tile.MW17.pump_succ_j`, `Tile.MW17.pump_adj` — positional pump: `q_(j+1) = P_(j+1)` for
  equally oriented selected bonds, and consecutive pump positions are adjacent.
* `Tile.MW17.pump_keeps_visible_signed` — VIS3′ core for either sign (from
  `MW17/PumpVisibility`).
* `Tile.MW17.pump_join_visible_pos` — VIS3e, positional core.
* `Tile.ATAM.Paths.TypedPath.toLatticePath_vertexAt`,
  `Tile.MW17.pumpPrefix_obstacles`, `Tile.MW17.pumpPrefix_simple`,
  `Tile.MW17.pumpPos_prefix`, `Tile.MW17.pumpPos_period` — typed pump-prefix adapters.
* `Tile.MW17.bondIndex_eq_of_visible` — a bond in the column of a visible east bond, not
  above it, is that bond [VIS2 support].
* `Tile.MW17.OrderPolygonData` (+ `.polygon`, `.polygon_isSimple`, `.g1`–`.g6`, `.vertex`,
  `.visits_cases`, `.col3_not_visits`, `.walk_not_visits`, `.walk_parity`, `.succ_i_parity`,
  `.witness_parity`, `.false_of_witness` and the piece lemmas) — the checked six-piece polygon
  of P r02 E1 (VIS2 construction).
* `Tile.MW17.exists_pathBaseline` — a baseline below a finite path.
* `Tile.MW17.visible_columnOrder_east` — **VIS2**, Lemma 5.3 (east).
* `Tile.MW17.visible_columnOrder` — **VIS2**, Lemma 5.3 and Corollary 5.4 (either sign).
* `Tile.MW17.visibleAt_reflect`, `Tile.MW17.signedAt_reflect` — VIS4 transport adapters.
* `Tile.MW17.RepData` (+ `.hj`, `.q`, `.col_order`) — supplied REP data.
* `Tile.MW17.pump_keeps_visible_of_rep` — **VIS3′ consumer**.
* `Tile.MW17.pump_join_visible` — **VIS3e**.
* `Tile.MW17.pump_lowestCrossing_preserved` — **P4L**.
* Non-vacuity (`Tile.MW17.VisibilityExample`): the row path `(0,0),…,(5,0)` over the one-port
  unit law with `p = 0`, `i = 1`, `j = 4`, `ε = east`, `c = 0`, `m = 1`; its pump word is the
  row `(v, 0)`; the prefix `q[0..8)` stops at a blocking cell `(8, 0)`; all three consumers
  apply (`example_keeps_visible`, `example_join_visible`, `example_lowestCrossing`); VIS2 applies
  to the row path (`example_columnOrder_east`) and to its reflection
  (`example_columnOrder_west`).
-/

namespace Tile

open Geometry Geometry.Planar

namespace ATAM
namespace Paths
namespace TypedPath

variable {PortState : Type*} {law : Model.InteractionLaw PortState}

/-- Vertex access of the position path of a typed path. -/
theorem toLatticePath_vertexAt (P : TypedPath 2 law) {s : ℕ} (hs : s < P.nodes.length) :
    P.toLatticePath.vertexAt s = (P.nodes[s]).1 := by
  rw [LatticePath.vertexAt_eq _ (by simpa using hs)]
  simp

end TypedPath
end Paths
end ATAM

namespace MW17

open ATAM ATAM.Paths

/-! ### Signed horizontal bonds -/

/-- The bond `P_s P_(s+1)` is horizontal with orientation `ε` (east for `positive`). -/
def SignedAt (P : LatticePath 2) (ε : AxisSign) (s : ℕ) : Prop :=
  (P.vertexAt (s + 1)) 0 = (P.vertexAt s) 0 + ε.coefficient ∧
    (P.vertexAt (s + 1)) 1 = (P.vertexAt s) 1

/-- The bond `P_s P_(s+1)` is south-visible in the whole of `P`. -/
def VisibleAt (P : LatticePath 2) (s : ℕ) : Prop :=
  VisibleFrom (pathObstacles P) south (P.vertexAt s) (P.vertexAt (s + 1))

/-- The tile column of a horizontal bond of orientation `ε` starting at `P_s`. -/
def bondColumn (P : LatticePath 2) (ε : AxisSign) (s : ℕ) : ℤ :=
  match ε with
  | .positive => (P.vertexAt s) 0
  | .negative => (P.vertexAt s) 0 - 1

theorem SignedAt.horizontalAt {P : LatticePath 2} {ε : AxisSign} {s : ℕ}
    (h : SignedAt P ε s) :
    HorizontalAt (P.vertexAt s, P.vertexAt (s + 1)) (bondColumn P ε s) ((P.vertexAt s) 1) := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨rfl, h1, ?_⟩
  cases ε
  · right
    show (P.vertexAt s) 0 = (P.vertexAt s) 0 - 1 + 1 ∧
      (P.vertexAt (s + 1)) 0 = (P.vertexAt s) 0 - 1
    simp only [AxisSign.coefficient] at h0
    omega
  · left
    show (P.vertexAt s) 0 = (P.vertexAt s) 0 ∧ (P.vertexAt (s + 1)) 0 = (P.vertexAt s) 0 + 1
    simp only [AxisSign.coefficient] at h0
    omega

/-- Translating both endpoints of a horizontal bond translates its column and row. -/
theorem horizontalAt_translate (w a b : Position 2) (c r : ℤ) :
    HorizontalAt (Position.translate w a, Position.translate w b) c r ↔
      HorizontalAt (a, b) (c - w 0) (r - w 1) := by
  simp only [HorizontalAt, Position.translate_apply]
  omega

/-! ### Positional pump facts for equally oriented selected bonds -/

section Positional

variable (P : LatticePath 2) {i j : ℕ} (hij : i < j) {q : ℕ → Position 2}
  (q_prefix : ∀ v ≤ j, q v = P.vertexAt v)
  (q_period : ∀ v, i ≤ v →
    q (v + (j - i)) = Position.translate (P.vertexAt j - P.vertexAt i) (q v))
include hij q_prefix q_period

/-- For equally oriented selected bonds, the first pumped position is `q_(j+1) = P_(j+1)`. -/
theorem pump_succ_j {ε : AxisSign} (sign_i : SignedAt P ε i) (sign_j : SignedAt P ε j) :
    q (j + 1) = P.vertexAt (j + 1) := by
  have h := q_period (i + 1) (by omega)
  rw [show i + 1 + (j - i) = j + 1 by omega, q_prefix (i + 1) (by omega)] at h
  rw [h]
  obtain ⟨hi0, hi1⟩ := sign_i
  obtain ⟨hj0, hj1⟩ := sign_j
  apply position2_ext <;> simp only [Position.translate_apply, Pi.sub_apply] <;> omega

/-- Consecutive pump positions are grid-adjacent (given adjacency along `P[0..j]`). -/
theorem pump_adj (hj : j < P.vertices.length) (v : ℕ) : Adjacent (q v) (q (v + 1)) := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    by_cases hv : v < j
    · rw [q_prefix v hv.le, q_prefix (v + 1) hv]
      exact P.adjacent_vertexAt (by omega)
    · have hw : i ≤ v - (j - i) := by omega
      rw [show v = v - (j - i) + (j - i) by omega,
        show v - (j - i) + (j - i) + 1 = v - (j - i) + 1 + (j - i) by omega,
        q_period _ hw, q_period _ (by omega)]
      exact (ih _ (by omega)).translate _

end Positional

/-- **VIS3′ core, either sign.**  The east case is `pump_keeps_visible`, the west case
`pump_keeps_visible_west`; the column order is `ε x_t < ε x_j` and the displacement condition
`εΔ_x > 0`. -/
theorem pump_keeps_visible_signed (P : LatticePath 2) (ε : AxisSign) {i j : ℕ} (hij : i < j)
    (hj : j + 1 < P.vertices.length) (sign_i : SignedAt P ε i) (sign_j : SignedAt P ε j)
    (vis_i : VisibleAt P i) (vis_j : VisibleAt P j)
    (hdx : 0 < ε.coefficient * ((P.vertexAt j) 0 - (P.vertexAt i) 0))
    (q : ℕ → Position 2) (q_prefix : ∀ v ≤ j, q v = P.vertexAt v)
    (q_period : ∀ v, i ≤ v →
      q (v + (j - i)) = Position.translate (P.vertexAt j - P.vertexAt i) (q v))
    {K : ℕ} (hK : j ≤ K) (q_simple : ∀ u ≤ K, ∀ v ≤ K, q u = q v → u = v)
    {t : ℕ} (ht : t < j) (sign_t : SignedAt P ε t) (vis_t : VisibleAt P t)
    (hxt : ε.coefficient * (P.vertexAt t) 0 < ε.coefficient * (P.vertexAt j) 0) :
    VisibleFrom (pumpObstacles q K) south (P.vertexAt t) (P.vertexAt (t + 1)) := by
  obtain ⟨hi0, hi1⟩ := sign_i
  obtain ⟨hj0, hj1⟩ := sign_j
  obtain ⟨ht0, ht1⟩ := sign_t
  cases ε
  · simp only [AxisSign.coefficient] at hi0 hj0 ht0 hdx hxt
    exact pump_keeps_visible_west P hij hj ⟨by omega, hi1⟩ ⟨by omega, hj1⟩ vis_i vis_j
      (by omega) q q_prefix q_period hK q_simple ht ⟨by omega, ht1⟩ vis_t (by omega)
  · simp only [AxisSign.coefficient] at hi0 hj0 ht0 hdx hxt
    exact pump_keeps_visible P hij hj ⟨hi0, hi1⟩ ⟨hj0, hj1⟩ vis_i vis_j (by omega) q q_prefix
      q_period hK q_simple ht ⟨ht0, ht1⟩ vis_t (by omega)

/-- **VIS3e, positional core** (P r02 E2, F r03 §C.2, D r04 C.2).  For equally oriented
selected bonds `g_i`, `g_j` with `g_j` south-visible in `P`, and a prefix `q[0..K]`,
`K ≥ j + 1`: the joining bond `q_j q_(j+1)` is `g_j` and lies in `q[0..K]`; if `g_i` is
south-visible relative to `q[0..K]`, so is `g_j`. -/
theorem pump_join_visible_pos (P : LatticePath 2) (ε : AxisSign) {i j : ℕ} (hij : i < j)
    (hj : j + 1 < P.vertices.length) (sign_i : SignedAt P ε i) (sign_j : SignedAt P ε j)
    (vis_j : VisibleAt P j)
    (q : ℕ → Position 2) (q_prefix : ∀ v ≤ j, q v = P.vertexAt v)
    (q_period : ∀ v, i ≤ v →
      q (v + (j - i)) = Position.translate (P.vertexAt j - P.vertexAt i) (q v))
    {K : ℕ} (hK : j + 1 ≤ K)
    (hvisQ : VisibleFrom (pumpObstacles q K) south (P.vertexAt i) (P.vertexAt (i + 1))) :
    q j = P.vertexAt j ∧ q (j + 1) = P.vertexAt (j + 1) ∧
      (P.vertexAt j, P.vertexAt (j + 1)) ∈ pumpObstacles q K ∧
      VisibleFrom (pumpObstacles q K) south (P.vertexAt j) (P.vertexAt (j + 1)) := by
  have hqj1 := pump_succ_j P hij q_prefix q_period sign_i sign_j
  have hqj := q_prefix j le_rfl
  have hadj := pump_adj P hij q_prefix q_period (by omega)
  refine ⟨hqj, hqj1, ⟨j, hK, by rw [hqj, hqj1]⟩, ?_⟩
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
  · exact vis_j _ (hbondP v hv) x hx hseg
  obtain ⟨r, hr, hh⟩ := (southRay_hits_iff sign_j.horizontalAt (hadj v)).mp ⟨x, hx, hseg⟩
  -- rewind one period
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + (j - i) := ⟨v - (j - i), by omega⟩
  have hv'i : i ≤ v' := by omega
  rw [q_period v' hv'i, show v' + (j - i) + 1 = v' + 1 + (j - i) by omega,
    q_period (v' + 1) (by omega), horizontalAt_translate] at hh
  have hcol : bondColumn P ε j - (P.vertexAt j - P.vertexAt i) 0 = bondColumn P ε i := by
    obtain ⟨hi0, -⟩ := sign_i
    obtain ⟨hj0, -⟩ := sign_j
    cases ε <;> simp only [bondColumn, Pi.sub_apply] <;> omega
  rw [hcol] at hh
  have hrow : r - (P.vertexAt j - P.vertexAt i) 1 < (P.vertexAt i) 1 := by
    simp only [Pi.sub_apply]; omega
  obtain ⟨x', hx', hseg'⟩ :=
    (southRay_hits_iff sign_i.horizontalAt (hadj v')).mpr ⟨_, hrow, hh⟩
  exact hvisQ _ ⟨v', by omega, rfl⟩ x' hx' hseg'

/-! ### Typed pump prefixes -/

section Typed

variable {PortState : Type*} {law : Model.InteractionLaw PortState}

/-- The pump positions agree with `P` up to `j`. -/
theorem pumpPos_prefix (P : TypedPath 2 law) {i j : ℕ} (hij : i < j)
    (hj : j < P.nodes.length) :
    ∀ v ≤ j, (P.pumpWord i j hij hj v).1 = P.toLatticePath.vertexAt v := by
  intro v hv
  rw [P.pumpWord_prefix i j hij hj hv, P.toLatticePath_vertexAt (by omega)]

/-- The pump positions recur with displacement `P_j − P_i` from index `i` on (PUMP2). -/
theorem pumpPos_period (P : TypedPath 2 law) {i j : ℕ} (hij : i < j)
    (hj : j < P.nodes.length) :
    ∀ v, i ≤ v → (P.pumpWord i j hij hj (v + (j - i))).1 =
      Position.translate (P.toLatticePath.vertexAt j - P.toLatticePath.vertexAt i)
        (P.pumpWord i j hij hj v).1 := by
  intro v hv
  rw [(P.pumpWord_period i j hij hj).1 v hv, P.toLatticePath_vertexAt hj,
    P.toLatticePath_vertexAt (by omega)]
  rfl

/-- The bonds of a typed prefix `Q = f[0..r)` are the pump obstacles of `f` up to `r − 1`. -/
theorem pumpPrefix_obstacles {f : ℕ → Node 2 PortState} {r : ℕ} {Q : TypedPath 2 law}
    (hQ : Q.nodes = (List.range r).map f) :
    pathObstacles Q.toLatticePath = pumpObstacles (fun v => (f v).1) (r - 1) := by
  have hlen : Q.toLatticePath.vertices.length = r := by simp [hQ]
  have hget : ∀ k (hk : k < Q.toLatticePath.vertices.length),
      Q.toLatticePath.vertices[k] = (f k).1 := by
    intro k hk
    simp [hQ]
  ext s
  change s ∈ Q.toLatticePath.bonds ↔ _
  rw [LatticePath.mem_bonds_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, by omega, by rw [hget, hget]⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, by omega, by rw [hget, hget]⟩

/-- The positions of a typed prefix `Q = f[0..r)` are injective on `[0, r − 1]`. -/
theorem pumpPrefix_simple {f : ℕ → Node 2 PortState} {r : ℕ} {Q : TypedPath 2 law}
    (hQ : Q.nodes = (List.range r).map f) :
    ∀ u ≤ r - 1, ∀ v ≤ r - 1, (f u).1 = (f v).1 → u = v := by
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · exact absurd (by rw [hQ, h]; rfl) Q.ne_nil
    · exact h
  intro u hu v hv huv
  have hnd := Q.nodup
  rw [hQ, List.map_map] at hnd
  have := (hnd.getElem_inj_iff (i := u) (j := v) (hi := by simp; omega)
    (hj := by simp; omega)).mp (by simpa using huv)
  exact this

end Typed

/-! ### Supplied REP data -/

variable {PortState : Type*} {law : Model.InteractionLaw PortState}

/-- **Supplied REP data** (P r07 / D r08 convention): for the planar typed path `P`, the sign
`ε`, the column `c` of `ℓ` (`ℓ_x = c + 1/2`) and the scale `m`, the indices `p < i < j`, the
signs, the whole-`P` south visibility of `g_p`, `g_i`, `g_j`, `g_p` in column `c`, equal output
glue at `i`, `j` on face `ε`, `ε(x(P_i) − ℓ_x) > 0`, `εΔ_x ≥ 3m` and `|Δ_y| ≤ 3m`.  A data-only
record: no field asserts visibility in a pumped path, a branch or a contradiction. -/
structure RepData (P : TypedPath 2 law) (ε : AxisSign) (c m : ℤ) where
  /-- The lowest `ℓ`-crossing index. -/
  p : ℕ
  /-- First repetition index. -/
  i : ℕ
  /-- Second repetition index. -/
  j : ℕ
  p_lt_i : p < i
  i_lt_j : i < j
  j_succ_lt : j + 1 < P.nodes.length
  sign_p : SignedAt P.toLatticePath ε p
  sign_i : SignedAt P.toLatticePath ε i
  sign_j : SignedAt P.toLatticePath ε j
  col_p : bondColumn P.toLatticePath ε p = c
  vis_p : VisibleAt P.toLatticePath p
  vis_i : VisibleAt P.toLatticePath i
  vis_j : VisibleAt P.toLatticePath j
  label : (P.nodes[j]'(by omega)).2 ⟨0, ε⟩ = (P.nodes[i]'(by omega)).2 ⟨0, ε⟩
  side : 0 < ε.coefficient * (2 * (P.toLatticePath.vertexAt i) 0 - (2 * c + 1))
  disp : 3 * m ≤ ε.coefficient *
    ((P.toLatticePath.vertexAt j) 0 - (P.toLatticePath.vertexAt i) 0)
  dy : |(P.toLatticePath.vertexAt j) 1 - (P.toLatticePath.vertexAt i) 1| ≤ 3 * m

namespace RepData

variable {P : TypedPath 2 law} {ε : AxisSign} {c m : ℤ} (R : RepData P ε c m)

theorem hj : R.j < P.nodes.length := Nat.lt_of_succ_lt R.j_succ_lt

/-- The pump word of the REP pair. -/
abbrev q : ℕ → Node 2 PortState := P.pumpWord R.i R.j R.i_lt_j R.hj

theorem hlen : R.j + 1 < P.toLatticePath.vertices.length := by
  simpa using R.j_succ_lt

/-- The column order read off the supplied data: `ε x_p < ε x_i < ε x_j`. -/
theorem col_order (hm : 0 < m) :
    ε.coefficient * (P.toLatticePath.vertexAt R.p) 0 <
        ε.coefficient * (P.toLatticePath.vertexAt R.i) 0 ∧
      ε.coefficient * (P.toLatticePath.vertexAt R.i) 0 <
        ε.coefficient * (P.toLatticePath.vertexAt R.j) 0 := by
  have hs := R.side
  have hd := R.disp
  have hc := R.col_p
  cases ε <;> simp only [bondColumn, AxisSign.coefficient] at hs hd hc ⊢ <;> constructor <;>
    omega

end RepData

/-- **VIS3′, consumer form** (D r04 C.2).  With supplied REP data and `m > 0`, for every simple
prefix `Q = q[0..r)` of the pump word with `r > j`, the bonds `g_p` and `g_i` (south-visible in
the whole of `P`) stay south-visible in `Q`. -/
theorem pump_keeps_visible_of_rep {P : TypedPath 2 law} {ε : AxisSign} {c m : ℤ}
    (R : RepData P ε c m) (hm : 0 < m) {r : ℕ} (hjr : R.j < r) {Q : TypedPath 2 law}
    (hQ : Q.nodes = (List.range r).map R.q) :
    VisibleFrom (pathObstacles Q.toLatticePath) south (P.toLatticePath.vertexAt R.p)
        (P.toLatticePath.vertexAt (R.p + 1)) ∧
      VisibleFrom (pathObstacles Q.toLatticePath) south (P.toLatticePath.vertexAt R.i)
        (P.toLatticePath.vertexAt (R.i + 1)) := by
  rw [pumpPrefix_obstacles hQ]
  obtain ⟨hpi, hij⟩ := R.col_order hm
  have core := fun {t : ℕ} (ht : t < R.j) (st : SignedAt P.toLatticePath ε t)
      (vt : VisibleAt P.toLatticePath t)
      (hxt : ε.coefficient * (P.toLatticePath.vertexAt t) 0 <
        ε.coefficient * (P.toLatticePath.vertexAt R.j) 0) =>
    pump_keeps_visible_signed P.toLatticePath ε R.i_lt_j R.hlen R.sign_i R.sign_j R.vis_i
      R.vis_j (by have := R.disp; nlinarith) (fun v => (R.q v).1)
      (pumpPos_prefix P R.i_lt_j R.hj) (pumpPos_period P R.i_lt_j R.hj) (K := r - 1)
      (by omega) (pumpPrefix_simple hQ) ht st vt hxt
  exact ⟨core (by have := R.p_lt_i; have := R.i_lt_j; omega) R.sign_p R.vis_p (by omega),
    core R.i_lt_j R.sign_i R.vis_i hij⟩

/-- **VIS3e** (P r02 E2, F r03 §C.2, D r04 C.2).  With supplied REP data, let `P` avoid a
configuration `σ` (the seed), and let `Q = q[0..r)`, `r > j`, be a simple prefix of the pump
word that stops at `r` because `q_r` lies on `σ` or repeats an earlier position.  Then
`r > j + 1`, `q_j = P_j` (same tile, so the same output glue), `q_(j+1)` is at the original
position `P_(j+1)`, the step `q_j → q_(j+1)` is a positive bond of `Q`, `g_j` is a bond of `Q`,
and if `g_i` is south-visible in `Q` then so is `g_j`. -/
theorem pump_join_visible {P : TypedPath 2 law} {ε : AxisSign} {c m : ℤ}
    (R : RepData P ε c m) {α : Type*} (σ : Configuration (Position 2) α)
    (hvac : ∀ n ∈ P.nodes, n.1 ∉ σ.support) {r : ℕ} (hjr : R.j < r)
    (hbad : (R.q r).1 ∈ σ.support ∨ ∃ s < r, (R.q s).1 = (R.q r).1)
    {Q : TypedPath 2 law} (hQ : Q.nodes = (List.range r).map R.q)
    (hvisQ : VisibleFrom (pathObstacles Q.toLatticePath) south (P.toLatticePath.vertexAt R.i)
      (P.toLatticePath.vertexAt (R.i + 1))) :
    R.j + 1 < r ∧ R.q R.j = P.nodes[R.j]'R.hj ∧
      (R.q (R.j + 1)).1 = P.toLatticePath.vertexAt (R.j + 1) ∧
      PositiveRouteStep law (R.q R.j) (R.q (R.j + 1)) ∧
      (P.toLatticePath.vertexAt R.j, P.toLatticePath.vertexAt (R.j + 1)) ∈
        Q.toLatticePath.bonds ∧
      VisibleFrom (pathObstacles Q.toLatticePath) south (P.toLatticePath.vertexAt R.j)
        (P.toLatticePath.vertexAt (R.j + 1)) := by
  have hqj1 := pump_succ_j P.toLatticePath R.i_lt_j (pumpPos_prefix P R.i_lt_j R.hj)
    (pumpPos_period P R.i_lt_j R.hj) R.sign_i R.sign_j
  have hqj1' : (R.q (R.j + 1)).1 = (P.nodes[R.j + 1]'R.j_succ_lt).1 := by
    rw [hqj1, P.toLatticePath_vertexAt R.j_succ_lt]
  -- the joining node is not a stop
  have hr : R.j + 1 < r := by
    rcases Nat.lt_or_ge (R.j + 1) r with h | h
    · exact h
    · have hreq : r = R.j + 1 := by omega
      subst hreq
      exfalso
      have := R.j_succ_lt
      rcases hbad with hσ | ⟨s, hs, hpos⟩
      · exact hvac _ (List.getElem_mem R.j_succ_lt) (hqj1' ▸ hσ)
      · rw [hqj1', (pumpPos_prefix P R.i_lt_j R.hj) s (by omega),
          P.toLatticePath_vertexAt (by omega)] at hpos
        have := (List.Nodup.getElem_inj_iff P.nodup (i := s) (j := R.j + 1)
          (hi := by simp; omega) (hj := by simp; exact R.j_succ_lt)).mp (by simpa using hpos)
        omega
  have hqj : R.q R.j = P.nodes[R.j]'R.hj := P.pumpWord_prefix _ _ _ _ le_rfl
  have hQj : Q.nodes[R.j]'(by rw [hQ]; simp; omega) = R.q R.j := by simp [hQ]
  have hQj1 : Q.nodes[R.j + 1]'(by rw [hQ]; simp; omega) = R.q (R.j + 1) := by simp [hQ]
  have hstep : PositiveRouteStep law (R.q R.j) (R.q (R.j + 1)) := by
    rw [← hQj, ← hQj1]
    exact Q.chain.getElem R.j (by rw [hQ]; simp; omega)
  have hobs := pumpPrefix_obstacles hQ
  have hpos := pump_join_visible_pos P.toLatticePath ε R.i_lt_j R.hlen R.sign_i R.sign_j
    R.vis_j (fun v => (R.q v).1) (pumpPos_prefix P R.i_lt_j R.hj)
    (pumpPos_period P R.i_lt_j R.hj) (K := r - 1) (by omega) (by rw [← hobs]; exact hvisQ)
  refine ⟨hr, hqj, hqj1, hstep, ?_, by rw [hobs]; exact hpos.2.2.2⟩
  have := hpos.2.2.1
  rw [← hobs] at this
  exact this

/-- **P4L** (F r02 §C.3, P r02 E2, F r03 §C.2, D r04 C.3).  With supplied REP data and `m > 0`,
for every simple prefix `Q = q[0..r)` of the pump word with `r > j`, the original lowest
`ℓ`-bond `g_p` keeps its typed endpoints (`q_p = P_p`, `q_(p+1) = P_(p+1)`), is a bond of `Q`,
and is the unique south-visible horizontal bond of `Q` in column `c`, i.e. the unique lowest
crossing of `ℓ` in `Q`. -/
theorem pump_lowestCrossing_preserved {P : TypedPath 2 law} {ε : AxisSign} {c m : ℤ}
    (R : RepData P ε c m) (hm : 0 < m) {r : ℕ} (hjr : R.j < r) {Q : TypedPath 2 law}
    (hQ : Q.nodes = (List.range r).map R.q) :
    R.q R.p = P.nodes[R.p]'(by have := R.p_lt_i; have := R.i_lt_j; have := R.hj; omega) ∧
      R.q (R.p + 1) = P.nodes[R.p + 1]'(by
        have := R.p_lt_i; have := R.i_lt_j; have := R.hj; omega) ∧
      (P.toLatticePath.vertexAt R.p, P.toLatticePath.vertexAt (R.p + 1)) ∈
        Q.toLatticePath.bonds ∧
      ∀ s : Segment, (s ∈ Q.toLatticePath.bonds ∧ HorizontalAt s c (s.1 1) ∧
          VisibleFrom (pathObstacles Q.toLatticePath) south s.1 s.2) ↔
        s = (P.toLatticePath.vertexAt R.p, P.toLatticePath.vertexAt (R.p + 1)) := by
  have hpj : R.p + 1 ≤ R.j := by have := R.p_lt_i; have := R.i_lt_j; omega
  have hqp : R.q R.p = P.nodes[R.p]'(by have := R.hj; omega) :=
    P.pumpWord_prefix _ _ _ _ (by omega)
  have hqp1 : R.q (R.p + 1) = P.nodes[R.p + 1]'(by have := R.hj; omega) :=
    P.pumpWord_prefix _ _ _ _ hpj
  have hobs := pumpPrefix_obstacles hQ
  have hmem : (P.toLatticePath.vertexAt R.p, P.toLatticePath.vertexAt (R.p + 1)) ∈
      Q.toLatticePath.bonds := by
    change _ ∈ pathObstacles Q.toLatticePath
    rw [hobs]
    exact ⟨R.p, by omega, Prod.ext ((pumpPos_prefix P R.i_lt_j R.hj) R.p (by omega)).symm
      ((pumpPos_prefix P R.i_lt_j R.hj) (R.p + 1) hpj).symm⟩
  have hvis := (pump_keeps_visible_of_rep R hm hjr hQ).1
  have hh : HorizontalAt (P.toLatticePath.vertexAt R.p, P.toLatticePath.vertexAt (R.p + 1)) c
      ((P.toLatticePath.vertexAt R.p) 1) := by
    have := R.sign_p.horizontalAt
    rwa [R.col_p] at this
  have hgood : (P.toLatticePath.vertexAt R.p, P.toLatticePath.vertexAt (R.p + 1)) ∈
      Q.toLatticePath.bonds ∧
      HorizontalAt (P.toLatticePath.vertexAt R.p, P.toLatticePath.vertexAt (R.p + 1)) c
        ((P.toLatticePath.vertexAt R.p, P.toLatticePath.vertexAt (R.p + 1)).1 1) ∧
      VisibleFrom (pathObstacles Q.toLatticePath) south
        (P.toLatticePath.vertexAt R.p, P.toLatticePath.vertexAt (R.p + 1)).1
        (P.toLatticePath.vertexAt R.p, P.toLatticePath.vertexAt (R.p + 1)).2 :=
    ⟨hmem, hh, hvis⟩
  obtain ⟨s0, hs0, huniq⟩ := lowestCrossing_existsUnique Q.toLatticePath c ⟨_, hmem, _, hh⟩
  have hg := huniq _ hgood
  refine ⟨hqp, hqp1, hmem, fun s => ⟨fun hs => (huniq s hs).trans hg.symm, ?_⟩⟩
  rintro rfl
  exact hgood

/-! ### VIS2: the column order of visible bonds (Lemma 5.3 / Corollary 5.4) -/

/-- A bond of a simple path horizontal in the column of a south-visible east bond `g_t`, at a
row not above `g_t`, is `g_t` itself. -/
theorem bondIndex_eq_of_visible (P : LatticePath 2) {t s : ℕ}
    (ht : t + 1 < P.vertices.length) (hs : s + 1 < P.vertices.length)
    (heast : SignedAt P .positive t) (hvis : VisibleAt P t) {r : ℤ}
    (hh : HorizontalAt (P.vertexAt s, P.vertexAt (s + 1)) ((P.vertexAt t) 0) r)
    (hr : r ≤ (P.vertexAt t) 1) : s = t := by
  have hht := heast.horizontalAt
  have hv := (visible_openRay P (P.bond_vertexAt ht) hht).mp hvis _
    (P.bond_vertexAt hs) r hh
  by_cases he : (P.vertexAt s, P.vertexAt (s + 1)) = (P.vertexAt t, P.vertexAt (t + 1))
  · exact P.vertexAt_inj (by omega) (by omega) (Prod.mk.inj he).1
  · have := hv he; omega

/-- The VIS2 contradiction data (east case, P r02 E1): a simple path `P`, east bonds `g_j`
before `g_i` (`j + 2 ≤ i`), both south-visible in `P`, with `x_i < x_j`, and a baseline `Y`
at least two below every vertex of `P`. -/
structure OrderPolygonData where
  /-- The path. -/
  P : LatticePath 2
  /-- The later bond index. -/
  i : ℕ
  /-- The earlier bond index. -/
  j : ℕ
  hji : j + 2 ≤ i
  hi : i + 1 < P.vertices.length
  east_i : SignedAt P .positive i
  east_j : SignedAt P .positive j
  vis_i : VisibleAt P i
  vis_j : VisibleAt P j
  hx : (P.vertexAt i) 0 < (P.vertexAt j) 0
  /-- The baseline. -/
  Y : ℤ
  Y_low : ∀ s < P.vertices.length, Y + 2 ≤ (P.vertexAt s) 1

namespace OrderPolygonData

variable (D : OrderPolygonData)


/-- Length of the ray piece below `m_i`. -/
def L3 : ℕ := (4 * ((D.P.vertexAt D.i 1) - D.Y)).toNat
/-- Length of the baseline piece. -/
def L4 : ℕ := (4 * ((D.P.vertexAt D.j 0) - (D.P.vertexAt D.i 0))).toNat
/-- Length of the ray piece up to `m_j`. -/
def L5 : ℕ := (4 * ((D.P.vertexAt D.j 1) - D.Y)).toNat
/-- End of the arc `P[j+1..i]`. -/
def S1 : ℕ := 4 * (D.i - D.j - 1)
/-- End of the half-edge `P_i → m_i`. -/
def S2 : ℕ := D.S1 + 2
/-- End of the ray piece below `m_i`. -/
def S3 : ℕ := D.S2 + D.L3
/-- End of the baseline. -/
def S4 : ℕ := D.S3 + D.L4
/-- End of the ray piece up to `m_j`. -/
def S5 : ℕ := D.S4 + D.L5
/-- Length of the cycle. -/
def S6 : ℕ := D.S5 + 2

theorem adjP {s : ℕ} (hs : s ≤ D.i) : Adjacent (D.P.vertexAt s) (D.P.vertexAt (s + 1)) :=
  D.P.adjacent_vertexAt (by have := D.hi; omega)

theorem injP {s t : ℕ} (hs : s ≤ D.i + 1) (ht : t ≤ D.i + 1)
    (h : D.P.vertexAt s = D.P.vertexAt t) : s = t :=
  D.P.vertexAt_inj (by have := D.hi; omega) (by have := D.hi; omega) h

theorem ylow {s : ℕ} (hs : s < D.P.vertices.length) : D.Y + 2 ≤ (D.P.vertexAt s) 1 :=
  D.Y_low s hs

theorem facts :
    (D.L3 : ℤ) = 4 * ((D.P.vertexAt D.i 1) - D.Y) ∧ (D.L4 : ℤ) = 4 * ((D.P.vertexAt D.j 0) - (D.P.vertexAt D.i 0)) ∧
      (D.L5 : ℤ) = 4 * ((D.P.vertexAt D.j 1) - D.Y) ∧ D.S1 = 4 * (D.i - D.j - 1) ∧ D.S2 = D.S1 + 2 ∧
      D.S3 = D.S2 + D.L3 ∧ D.S4 = D.S3 + D.L4 ∧ D.S5 = D.S4 + D.L5 ∧ D.S6 = D.S5 + 2 ∧
      (D.P.vertexAt D.i 0) < (D.P.vertexAt D.j 0) ∧ D.Y + 2 ≤ (D.P.vertexAt D.i 1) ∧ D.Y + 2 ≤ (D.P.vertexAt D.j 1) ∧ 4 ≤ D.S1 := by
  have hyi := D.ylow (s := D.i) (by have := D.hi; omega)
  have hyj := D.ylow (s := D.j) (by have := D.hi; have := D.hji; omega)
  have hx := D.hx
  have hji := D.hji
  refine ⟨Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega), rfl, rfl, rfl, rfl, rfl, rfl, hx, hyi, hyj,
    by unfold S1; omega⟩

/-! The six pieces (P r02 E1), each from its first point on the 4× microgrid: the arc
`P[j+1..i]`, the half-edge `P_i → m_i`, the downward `g_i`-ray to the baseline, the baseline
east to the column of `m_j`, the upward `g_j`-ray to `m_j`, the half-edge `m_j → P_(j+1)`. -/

/-- Piece 1: the arc `P[j+1..i]`. -/
def g1 (n : ℕ) : Point := walkPt D.P.vertexAt (D.j + 1) n
/-- Piece 2: `P_i → m_i`. -/
def g2 (n : ℕ) : Point := (4 * (D.P.vertexAt D.i 0) + n, 4 * (D.P.vertexAt D.i 1))
/-- Piece 3: `m_i` down to the baseline. -/
def g3 (n : ℕ) : Point := (4 * (D.P.vertexAt D.i 0) + 2, 4 * (D.P.vertexAt D.i 1) - n)
/-- Piece 4: the baseline. -/
def g4 (n : ℕ) : Point := (4 * (D.P.vertexAt D.i 0) + 2 + n, 4 * D.Y)
/-- Piece 5: the baseline up to `m_j`. -/
def g5 (n : ℕ) : Point := (4 * (D.P.vertexAt D.j 0) + 2, 4 * D.Y + n)
/-- Piece 6: `m_j → P_(j+1)`. -/
def g6 (n : ℕ) : Point := (4 * (D.P.vertexAt D.j 0) + 2 + n, 4 * (D.P.vertexAt D.j 1))

/-- The cycle's vertex sequence. -/
def vertex (N : ℕ) : Point :=
  if N < D.S1 then D.g1 N
  else if N < D.S2 then D.g2 (N - D.S1)
  else if N < D.S3 then D.g3 (N - D.S2)
  else if N < D.S4 then D.g4 (N - D.S3)
  else if N < D.S5 then D.g5 (N - D.S4)
  else D.g6 (N - D.S5)

theorem g1_eq (n : ℕ) :
    D.g1 n = segPt (D.P.vertexAt (D.j + 1 + n / 4)) (D.P.vertexAt (D.j + 1 + n / 4 + 1))
      (n % 4) := rfl

theorem g1_zero : D.g1 0 = (4 * (D.P.vertexAt D.j 0) + 4, 4 * (D.P.vertexAt D.j 1)) := by
  rw [g1, walkPt_of_mod (by norm_num)]
  have := D.east_j
  simp only [SignedAt, AxisSign.coefficient] at this
  simp only [scale4Position, Nat.zero_div, add_zero, Prod.mk.injEq]
  omega

theorem g1_end : D.g1 D.S1 = (4 * (D.P.vertexAt D.i 0), 4 * (D.P.vertexAt D.i 1)) := by
  have := D.hji
  rw [g1, walkPt_of_mod (by unfold S1; omega),
    show D.j + 1 + D.S1 / 4 = D.i by unfold S1; omega]
  rfl

theorem g2_eq {n : ℕ} : D.g2 n = segPt (D.P.vertexAt D.i) (D.P.vertexAt (D.i + 1)) n := by
  have := D.east_i
  simp only [SignedAt, AxisSign.coefficient] at this
  simp [g2, segPt, this.1, this.2]

theorem g6_eq {n : ℕ} : D.g6 n = segPt (D.P.vertexAt D.j) (D.P.vertexAt (D.j + 1)) (2 + n) := by
  have := D.east_j
  simp only [SignedAt, AxisSign.coefficient] at this
  simp only [g6, segPt, this.1, this.2, Prod.mk.injEq]
  push_cast
  constructor <;> ring

theorem vertex_g1 {N : ℕ} (hN : N ≤ D.S1) : D.vertex N = D.g1 N := by
  obtain ⟨-, -, -, h1, h2, -⟩ := D.facts
  rcases Nat.lt_or_ge N D.S1 with hlt | hge
  · rw [vertex, if_pos hlt]
  · obtain rfl : N = D.S1 := by omega
    rw [vertex, if_neg (lt_irrefl _), if_pos (show D.S1 < D.S2 by omega), Nat.sub_self, g1_end]
    simp [g2]

theorem vertex_g2 {N : ℕ} (h0 : D.S1 ≤ N) (hN : N ≤ D.S2) : D.vertex N = D.g2 (N - D.S1) := by
  obtain ⟨-, -, -, h1, h2, h3, -⟩ := D.facts
  rcases Nat.lt_or_ge N D.S2 with hlt | hge
  · rw [vertex, if_neg (show ¬N < D.S1 by omega), if_pos hlt]
  · obtain rfl : N = D.S2 := by omega
    have hfy := D.facts.2.2.2.2.2.2.2.2.2.2.1
    rw [vertex, if_neg (show ¬D.S2 < D.S1 by omega), if_neg (lt_irrefl _),
      if_pos (show D.S2 < D.S3 by have := D.facts.1; omega), Nat.sub_self,
      show D.S2 - D.S1 = 2 by omega]
    simp [g2, g3]

theorem vertex_g3 {N : ℕ} (h0 : D.S2 ≤ N) (hN : N ≤ D.S3) : D.vertex N = D.g3 (N - D.S2) := by
  obtain ⟨hL3, hL4, -, h1, h2, h3, h4, -, -, hx, -⟩ := D.facts
  rcases Nat.lt_or_ge N D.S3 with hlt | hge
  · rw [vertex, if_neg (show ¬N < D.S1 by omega), if_neg (show ¬N < D.S2 by omega), if_pos hlt]
  · obtain rfl : N = D.S3 := by omega
    rw [vertex, if_neg (show ¬D.S3 < D.S1 by omega), if_neg (show ¬D.S3 < D.S2 by omega),
      if_neg (lt_irrefl _), if_pos (show D.S3 < D.S4 by omega), Nat.sub_self,
      show D.S3 - D.S2 = D.L3 by omega]
    simp only [g3, g4, Prod.mk.injEq, Nat.cast_zero]
    omega

theorem vertex_g4 {N : ℕ} (h0 : D.S3 ≤ N) (hN : N ≤ D.S4) : D.vertex N = D.g4 (N - D.S3) := by
  obtain ⟨hL3, hL4, hL5, h1, h2, h3, h4, h5, -, hx, -, hyj, -⟩ := D.facts
  rcases Nat.lt_or_ge N D.S4 with hlt | hge
  · rw [vertex, if_neg (show ¬N < D.S1 by omega), if_neg (show ¬N < D.S2 by omega),
      if_neg (show ¬N < D.S3 by omega), if_pos hlt]
  · obtain rfl : N = D.S4 := by omega
    rw [vertex, if_neg (show ¬D.S4 < D.S1 by omega), if_neg (show ¬D.S4 < D.S2 by omega),
      if_neg (show ¬D.S4 < D.S3 by omega), if_neg (lt_irrefl _),
      if_pos (show D.S4 < D.S5 by omega), Nat.sub_self, show D.S4 - D.S3 = D.L4 by omega]
    simp only [g4, g5, Prod.mk.injEq, Nat.cast_zero]
    omega

theorem vertex_g5 {N : ℕ} (h0 : D.S4 ≤ N) (hN : N ≤ D.S5) : D.vertex N = D.g5 (N - D.S4) := by
  obtain ⟨hL3, hL4, hL5, h1, h2, h3, h4, h5, -⟩ := D.facts
  rcases Nat.lt_or_ge N D.S5 with hlt | hge
  · rw [vertex, if_neg (show ¬N < D.S1 by omega), if_neg (show ¬N < D.S2 by omega),
      if_neg (show ¬N < D.S3 by omega), if_neg (show ¬N < D.S4 by omega), if_pos hlt]
  · obtain rfl : N = D.S5 := by omega
    rw [vertex, if_neg (show ¬D.S5 < D.S1 by omega), if_neg (show ¬D.S5 < D.S2 by omega),
      if_neg (show ¬D.S5 < D.S3 by omega), if_neg (show ¬D.S5 < D.S4 by omega),
      if_neg (lt_irrefl _), Nat.sub_self, show D.S5 - D.S4 = D.L5 by omega]
    simp only [g5, g6, Prod.mk.injEq, Nat.cast_zero]
    omega

theorem vertex_g6 {N : ℕ} (h0 : D.S5 ≤ N) : D.vertex N = D.g6 (N - D.S5) := by
  obtain ⟨-, -, -, h1, h2, h3, h4, h5, -⟩ := D.facts
  rw [vertex, if_neg (show ¬N < D.S1 by omega), if_neg (show ¬N < D.S2 by omega),
    if_neg (show ¬N < D.S3 by omega), if_neg (show ¬N < D.S4 by omega),
    if_neg (show ¬N < D.S5 by omega)]

theorem g1_step {n : ℕ} (hn : n < D.S1) : UnitStep (D.g1 n) (D.g1 (n + 1)) :=
  walkPt_unitStep (D.adjP (by unfold S1 at hn; omega))
theorem g2_step {n : ℕ} : UnitStep (D.g2 n) (D.g2 (n + 1)) := by
  dsimp only [g2, UnitStep]; push_cast; omega
theorem g3_step {n : ℕ} : UnitStep (D.g3 n) (D.g3 (n + 1)) := by
  dsimp only [g3, UnitStep]; push_cast; omega
theorem g4_step {n : ℕ} : UnitStep (D.g4 n) (D.g4 (n + 1)) := by
  dsimp only [g4, UnitStep]; push_cast; omega
theorem g5_step {n : ℕ} : UnitStep (D.g5 n) (D.g5 (n + 1)) := by
  dsimp only [g5, UnitStep]; push_cast; omega
theorem g6_step {n : ℕ} : UnitStep (D.g6 n) (D.g6 (n + 1)) := by
  dsimp only [g6, UnitStep]; push_cast; omega

theorem step {N : ℕ} (hN : N < D.S6) : UnitStep (D.vertex N) (D.vertex (N + 1)) := by
  obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6, -⟩ := D.facts
  by_cases c1 : N < D.S1
  · rw [D.vertex_g1 (by omega), D.vertex_g1 (by omega)]; exact D.g1_step c1
  by_cases c2 : N < D.S2
  · rw [D.vertex_g2 (by omega) (by omega), D.vertex_g2 (by omega) (by omega),
      show N + 1 - D.S1 = N - D.S1 + 1 by omega]
    exact D.g2_step
  by_cases c3 : N < D.S3
  · rw [D.vertex_g3 (by omega) (by omega), D.vertex_g3 (by omega) (by omega),
      show N + 1 - D.S2 = N - D.S2 + 1 by omega]
    exact D.g3_step
  by_cases c4 : N < D.S4
  · rw [D.vertex_g4 (by omega) (by omega), D.vertex_g4 (by omega) (by omega),
      show N + 1 - D.S3 = N - D.S3 + 1 by omega]
    exact D.g4_step
  by_cases c5 : N < D.S5
  · rw [D.vertex_g5 (by omega) (by omega), D.vertex_g5 (by omega) (by omega),
      show N + 1 - D.S4 = N - D.S4 + 1 by omega]
    exact D.g5_step
  · rw [D.vertex_g6 (by omega), D.vertex_g6 (by omega), show N + 1 - D.S5 = N - D.S5 + 1 by omega]
    exact D.g6_step

theorem closed : D.vertex D.S6 = D.vertex 0 := by
  obtain ⟨-, -, -, h1, -, -, -, -, h6, -, -, -, hS1⟩ := D.facts
  have e1 : D.vertex D.S6 = D.g6 2 := by
    rw [D.vertex_g6 (by omega)]; congr 1; omega
  have e2 : D.vertex 0 = D.g1 0 := D.vertex_g1 (by omega)
  rw [e1, e2, D.g1_zero]
  simp only [g6, Prod.mk.injEq, and_true]
  push_cast
  omega

/-- **The VIS2 polygon** (P r02 E1's six-piece instance): the closed microgrid walk. -/
def polygon : ClosedWalk where
  length := D.S6
  vertex := D.vertex
  step _ h := D.step h
  closed := D.closed

theorem vertex_cases {N : ℕ} (hN : N < D.S6) :
    (N < D.S1 ∧ D.vertex N = D.g1 N) ∨
      (D.S1 ≤ N ∧ N < D.S2 ∧ D.vertex N = D.g2 (N - D.S1)) ∨
      (D.S2 ≤ N ∧ N < D.S3 ∧ D.vertex N = D.g3 (N - D.S2)) ∨
      (D.S3 ≤ N ∧ N < D.S4 ∧ D.vertex N = D.g4 (N - D.S3)) ∨
      (D.S4 ≤ N ∧ N < D.S5 ∧ D.vertex N = D.g5 (N - D.S4)) ∨
      (D.S5 ≤ N ∧ N < D.S6 ∧ D.vertex N = D.g6 (N - D.S5)) := by
  by_cases c1 : N < D.S1
  · exact Or.inl ⟨c1, D.vertex_g1 (by omega)⟩
  by_cases c2 : N < D.S2
  · exact Or.inr (Or.inl ⟨by omega, c2, D.vertex_g2 (by omega) (by omega)⟩)
  by_cases c3 : N < D.S3
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, c3, D.vertex_g3 (by omega) (by omega)⟩))
  by_cases c4 : N < D.S4
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, c4, D.vertex_g4 (by omega) (by omega)⟩)))
  by_cases c5 : N < D.S5
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, c5,
      D.vertex_g5 (by omega) (by omega)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hN, D.vertex_g6 (by omega)⟩))))

/-- The points of the polygon, piece by piece. -/
theorem visits_cases {p : Point} (hp : D.polygon.Visits p) :
    (∃ n < D.S1, p = D.g1 n) ∨ (∃ n < 2, p = D.g2 n) ∨ (∃ n < D.L3, p = D.g3 n) ∨
      (∃ n < D.L4, p = D.g4 n) ∨ (∃ n < D.L5, p = D.g5 n) ∨ (∃ n ≤ 2, p = D.g6 n) := by
  obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6, -⟩ := D.facts
  obtain ⟨N, hN, rfl⟩ := hp
  change N ≤ D.S6 at hN
  rw [show D.polygon.vertex N = D.vertex N from rfl]
  rcases Nat.lt_or_ge N D.S6 with hlt | hge
  · rcases D.vertex_cases hlt with ⟨c, e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ |
        ⟨c, c', e⟩ <;> rw [e]
    · exact Or.inl ⟨N, c, rfl⟩
    · exact Or.inr (Or.inl ⟨_, by omega, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, by omega, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by omega, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by omega, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, by omega, rfl⟩))))
  · rw [D.vertex_g6 (by omega)]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, by omega, rfl⟩))))

/-! #### The arc against the other pieces -/

theorem g1_idx {n : ℕ} (hn : n < D.S1) : D.j + 1 + n / 4 < D.i := by
  unfold S1 at hn; omega

theorem g1_bounds {n : ℕ} (hn : n < D.S1) : 4 * D.Y + 8 ≤ (D.g1 n).2 := by
  have hs := D.g1_idx hn
  have b3 := D.ylow (s := D.j + 1 + n / 4) (by have := D.hi; omega)
  have b4 := D.ylow (s := D.j + 1 + n / 4 + 1) (by have := D.hi; omega)
  have hk : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [g1_eq]
  rcases segPt_cases (D.adjP hs.le) with ⟨h0, h1, e⟩ | ⟨h0, h1, e⟩ | ⟨h0, h1, e⟩ | ⟨h0, h1, e⟩ <;>
    rw [e] <;> dsimp only <;> omega

/-- A point of a bond `P_s P_(s+1)` (`s ≤ i`) in column `4x + m` (`0 < m < 4`), for the
column of a visible east bond `g_t` and a row not above `g_t`, forces `s = t`. -/
theorem seg_offcol_visible {s t : ℕ} (hs : s ≤ D.i) (ht : t + 1 < D.P.vertices.length)
    (heast : SignedAt D.P .positive t) (hvis : VisibleAt D.P t) {k : ℕ} (hk : k < 4)
    {mm y : ℤ} (hm0 : 0 < mm) (hm4 : mm < 4)
    (e : segPt (D.P.vertexAt s) (D.P.vertexAt (s + 1)) k = (4 * (D.P.vertexAt t) 0 + mm, y))
    (hy : y ≤ 4 * (D.P.vertexAt t) 1) : s = t := by
  obtain ⟨hh, hyy⟩ := segPt_offcol (D.adjP hs) hk hm0 hm4 e
  exact bondIndex_eq_of_visible D.P ht (by have := D.hi; omega) heast hvis hh (by omega)

theorem hj1 : D.j + 1 < D.P.vertices.length := by have := D.hi; have := D.hji; omega

theorem g1_inj {n n' : ℕ} (hn : n < D.S1) (hn' : n' < D.S1) (h : D.g1 n = D.g1 n') :
    n = n' := by
  have hs := D.g1_idx hn
  have hs' := D.g1_idx hn'
  rw [g1_eq, g1_eq] at h
  have m1 := segPt_meet (D.adjP hs.le) (D.adjP hs'.le) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)) h
  have m2 := segPt_meet (D.adjP hs'.le) (D.adjP hs.le) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)) h.symm
  rcases m1 with e | e
  · have he := D.injP (by omega) (by omega) e
    rw [show D.j + 1 + n / 4 = D.j + 1 + n' / 4 by omega] at h
    have := segPt_index_inj (D.adjP hs'.le) h
    omega
  · have he := D.injP (by omega) (by omega) e
    rcases m2 with e' | e'
    · have := D.injP (by omega) (by omega) e'; omega
    · have := D.injP (by omega) (by omega) e'; omega

theorem g1_ne_g2 {n m : ℕ} (hn : n < D.S1) (hm : m < 2) : D.g1 n ≠ D.g2 m := by
  intro h
  have hs := D.g1_idx hn
  rw [g1_eq, g2_eq] at h
  rcases segPt_meet (D.adjP hs.le) (D.adjP le_rfl) (Nat.mod_lt _ (by norm_num)) (by omega) h
    with h' | h'
  · have := D.injP (by omega) (by omega) h'; omega
  · have := D.injP (by omega) (by omega) h'; omega

theorem g1_ne_g3 {n m : ℕ} (hn : n < D.S1) (hm : m < D.L3) : D.g1 n ≠ D.g3 m := by
  intro h
  have hs := D.g1_idx hn
  rw [g1_eq, g3] at h
  have := D.seg_offcol_visible hs.le D.hi D.east_i D.vis_i (Nat.mod_lt _ (by norm_num))
    (mm := 2) (by norm_num) (by norm_num) h (by omega)
  omega

theorem g1_ne_g5 {n m : ℕ} (hn : n < D.S1) (hm : m < D.L5) : D.g1 n ≠ D.g5 m := by
  intro h
  have hs := D.g1_idx hn
  have hL5 := D.facts.2.2.1
  rw [g1_eq, g5] at h
  have := D.seg_offcol_visible hs.le D.hj1 D.east_j D.vis_j (Nat.mod_lt _ (by norm_num))
    (mm := 2) (by norm_num) (by norm_num) h (by omega)
  omega

theorem g1_ne_g6 {n m : ℕ} (hn : n < D.S1) (hm : m < 2) : D.g1 n ≠ D.g6 m := by
  intro h
  have hs := D.g1_idx hn
  rw [g1_eq, g6] at h
  have := D.seg_offcol_visible hs.le D.hj1 D.east_j D.vis_j (Nat.mod_lt _ (by norm_num))
    (mm := 2 + m) (y := 4 * (D.P.vertexAt D.j 1)) (by omega) (by omega)
    (by rw [h]; exact Prod.ext (by ring) rfl) (le_of_eq rfl)
  omega

/-- The VIS2 polygon is a simple cycle. -/
theorem polygon_isSimple : D.polygon.IsSimple := by
  obtain ⟨hL3, hL4, hL5, h1, h2, h3, h4, h5, h6, hx, hyi, hyj, hS1⟩ := D.facts
  refine ⟨by change 3 ≤ D.S6; omega, ?_⟩
  intro N hN N' hN' h
  change N < D.S6 at hN
  change N' < D.S6 at hN'
  change D.vertex N = D.vertex N' at h
  have b1 : ∀ n, n < D.S1 → 4 * D.Y + 8 ≤ (D.g1 n).2 := fun n hn => D.g1_bounds hn
  rcases D.vertex_cases hN with ⟨c, e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ |
      ⟨c, c', e⟩ <;>
    rcases D.vertex_cases hN' with ⟨d, e'⟩ | ⟨d, d', e'⟩ | ⟨d, d', e'⟩ | ⟨d, d', e'⟩ |
      ⟨d, d', e'⟩ | ⟨d, d', e'⟩ <;>
    rw [e, e'] at h
  all_goals first
    | (simp only [g2, g3, g4, g5, g6, Prod.mk.injEq] at h; omega)
    | (have := D.g1_inj (by omega) (by omega) h; omega)
    | exact absurd h (D.g1_ne_g2 (by omega) (by omega))
    | exact absurd h.symm (D.g1_ne_g2 (by omega) (by omega))
    | exact absurd h (D.g1_ne_g3 (by omega) (by omega))
    | exact absurd h.symm (D.g1_ne_g3 (by omega) (by omega))
    | exact absurd h (D.g1_ne_g5 (by omega) (by omega))
    | exact absurd h.symm (D.g1_ne_g5 (by omega) (by omega))
    | exact absurd h (D.g1_ne_g6 (by omega) (by omega))
    | exact absurd h.symm (D.g1_ne_g6 (by omega) (by omega))
    | (have hb := b1 _ c
       rw [h] at hb; simp only [g4] at hb; omega)
    | (have hb := b1 _ d
       rw [← h] at hb; simp only [g4] at hb; omega)

/-! #### Exterior bounds -/

theorem visits_y {p : Point} (hp : D.polygon.Visits p) : 4 * D.Y ≤ p.2 := by
  obtain ⟨hL3, hL4, hL5, -, -, -, -, -, -, hx, hyi, hyj, -⟩ := D.facts
  rcases D.visits_cases hp with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ |
      ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
  · have := D.g1_bounds hn; omega
  · simp only [g2]; omega
  · simp only [g3]; omega
  · simp only [g4]; omega
  · simp only [g5]; omega
  · simp only [g6]; omega

theorem parity_below {c : Cell} (hc : c.2 < 4 * D.Y) : D.polygon.parity c = 0 := by
  obtain ⟨b, hb⟩ := D.polygon.exists_box
  have hb' : D.polygon.InBox ⟨b.xmin, b.xmax, 4 * D.Y, b.ymax⟩ := by
    intro i hi
    have h1 := hb i hi
    have h2 := D.visits_y ⟨i, hi, rfl⟩
    exact ⟨h1.1, h1.2.1, h2, h1.2.2.2⟩
  exact D.polygon.parity_eq_zero_of_cellOutside hb' (Or.inr (Or.inr (Or.inl hc)))

/-- The column `x = 4x_i + 3`, between the baseline and `g_i`, is off the polygon. -/
theorem col3_not_visits {h : ℤ} (h1 : 4 * D.Y < h) (h2 : h ≤ 4 * (D.P.vertexAt D.i 1)) :
    ¬D.polygon.Visits (4 * (D.P.vertexAt D.i 0) + 3, h) := by
  obtain ⟨hL3, hL4, hL5, -, -, -, -, -, -, hx, hyi, hyj, -⟩ := D.facts
  intro hv
  rcases D.visits_cases hv with ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ |
      ⟨n, hn, e⟩ | ⟨n, hn, e⟩
  · have hs := D.g1_idx hn
    rw [g1_eq] at e
    have := D.seg_offcol_visible hs.le D.hi D.east_i D.vis_i (Nat.mod_lt _ (by norm_num))
      (mm := 3) (by norm_num) (by norm_num) e.symm (by omega)
    omega
  · simp only [g2, Prod.mk.injEq] at e; omega
  · simp only [g3, Prod.mk.injEq] at e; omega
  · simp only [g4, Prod.mk.injEq] at e; omega
  · simp only [g5, Prod.mk.injEq] at e; omega
  · simp only [g6, Prod.mk.injEq] at e; omega

/-! #### The walk `P[i+1..k]` avoids the polygon -/

/-- No microgrid point of the walk along `P[i+1..k]` lies on the polygon. -/
theorem walk_not_visits {k : ℕ} (hk : k < D.P.vertices.length) (hik : D.i + 1 ≤ k) {n : ℕ}
    (hn : n ≤ 4 * (k - (D.i + 1))) : ¬D.polygon.Visits (walkPt D.P.vertexAt (D.i + 1) n) := by
  obtain ⟨hL3, hL4, hL5, -, -, -, -, -, -, hx, hyi, hyj, -⟩ := D.facts
  obtain ⟨s, hsdef⟩ : ∃ s, s = D.i + 1 + n / 4 := ⟨_, rfl⟩
  have hsk : s ≤ k := by omega
  have hsl : s < D.P.vertices.length := by omega
  have hys := D.ylow hsl
  have hT : walkPt D.P.vertexAt (D.i + 1) n =
      segPt (D.P.vertexAt s) (D.P.vertexAt (s + 1)) (n % 4) := by rw [hsdef]; rfl
  have hk4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hne : ∀ u, u ≤ D.i → D.P.vertexAt u ≠ D.P.vertexAt s := fun u hu h => by
    have := D.P.vertexAt_inj (by have := D.hi; omega) hsl h
    omega
  intro hv
  by_cases h0 : n % 4 = 0
  · -- a tile point `4 P_s`
    rw [hT, h0, segPt_zero] at hv
    rcases D.visits_cases hv with ⟨m, hm, e⟩ | ⟨m, hm, e⟩ | ⟨m, hm, e⟩ | ⟨m, hm, e⟩ |
        ⟨m, hm, e⟩ | ⟨m, hm, e⟩
    · have hu := D.g1_idx hm
      rw [g1_eq] at e
      obtain ⟨-, e0, e1⟩ := segPt_tile (D.adjP hu.le) (Nat.mod_lt _ (by norm_num)) e.symm
      exact hne _ hu.le (position2_ext e0 e1)
    · simp only [g2, scale4Position, Prod.mk.injEq] at e
      have hm0 : m = 0 := by omega
      subst hm0
      exact hne D.i le_rfl (position2_ext (by omega) (by omega))
    · simp only [g3, scale4Position, Prod.mk.injEq] at e; omega
    · simp only [g4, scale4Position, Prod.mk.injEq] at e; omega
    · simp only [g5, scale4Position, Prod.mk.injEq] at e; omega
    · simp only [g6, scale4Position, Prod.mk.injEq] at e
      have hm2 : m = 2 := by omega
      subst hm2
      have ej := D.east_j
      simp only [SignedAt, AxisSign.coefficient] at ej
      exact hne (D.j + 1) (by have := D.hji; omega)
        (position2_ext (by omega) (by omega))
  · -- an interior point of the bond `P_s P_(s+1)`, `s + 1 ≤ k`
    have hs1 : s + 1 < D.P.vertices.length := by omega
    have hadj : Adjacent (D.P.vertexAt s) (D.P.vertexAt (s + 1)) := D.P.adjacent_vertexAt hs1
    have hys1 := D.ylow hs1
    rw [hT] at hv
    have hoff : ∀ {t : ℕ}, t + 1 < D.P.vertices.length → SignedAt D.P .positive t →
        VisibleAt D.P t → ∀ {mm y : ℤ}, 0 < mm → mm < 4 →
        segPt (D.P.vertexAt s) (D.P.vertexAt (s + 1)) (n % 4) = (4 * (D.P.vertexAt t) 0 + mm, y) →
        y ≤ 4 * (D.P.vertexAt t) 1 → s = t := by
      intro t ht heast hvis mm y hm0 hm4 e hy
      obtain ⟨hh, hyy⟩ := segPt_offcol hadj hk4 hm0 hm4 e
      exact bondIndex_eq_of_visible D.P ht hs1 heast hvis hh (by omega)
    rcases D.visits_cases hv with ⟨m, hm, e⟩ | ⟨m, hm, e⟩ | ⟨m, hm, e⟩ | ⟨m, hm, e⟩ |
        ⟨m, hm, e⟩ | ⟨m, hm, e⟩
    · have hu := D.g1_idx hm
      rw [g1_eq] at e
      rcases segPt_meet (D.adjP hu.le) hadj (Nat.mod_lt _ (by norm_num)) hk4 e.symm with h' | h'
      · exact hne _ hu.le h'
      · have := D.P.vertexAt_inj (by have := D.hi; omega) hs1 h'
        omega
    · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · simp only [g2, Nat.cast_zero, add_zero] at e
        obtain ⟨hk0, -⟩ := segPt_tile hadj hk4 e
        exact h0 hk0
      · have := hoff D.hi D.east_i D.vis_i (mm := 1) (y := 4 * (D.P.vertexAt D.i 1)) (by norm_num) (by norm_num)
          (by rw [e]; exact Prod.ext (by simp [g2]) rfl) (le_of_eq rfl)
        omega
    · have := hoff D.hi D.east_i D.vis_i (mm := 2) (y := 4 * (D.P.vertexAt D.i 1) - m) (by norm_num)
        (by norm_num) (by rw [e]; rfl) (by omega)
      omega
    · have hy : (segPt (D.P.vertexAt s) (D.P.vertexAt (s + 1)) (n % 4)).2 = 4 * D.Y := by
        rw [e]; rfl
      rcases segPt_cases hadj with ⟨a0, a1, e'⟩ | ⟨a0, a1, e'⟩ | ⟨a0, a1, e'⟩ | ⟨a0, a1, e'⟩ <;>
        rw [e'] at hy <;> dsimp only at hy <;> omega
    · have := hoff D.hj1 D.east_j D.vis_j (mm := 2) (y := 4 * D.Y + m) (by norm_num)
        (by norm_num) (by rw [e]; rfl) (by omega)
      have := D.hji
      omega
    · rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
      · have := hoff D.hj1 D.east_j D.vis_j (mm := 2) (y := 4 * (D.P.vertexAt D.j 1)) (by norm_num)
          (by norm_num) (by rw [e]; exact Prod.ext (by simp [g6]) rfl) (le_of_eq rfl)
        have := D.hji
        omega
      · have := hoff D.hj1 D.east_j D.vis_j (mm := 3) (y := 4 * (D.P.vertexAt D.j 1)) (by norm_num)
          (by norm_num) (by rw [e]; exact Prod.ext (by simp only [g6]; push_cast; ring) rfl)
          (le_of_eq rfl)
        have := D.hji
        omega
      · have e2 : segPt (D.P.vertexAt s) (D.P.vertexAt (s + 1)) (n % 4) =
            (4 * ((D.P.vertexAt D.j 0) + 1), 4 * (D.P.vertexAt D.j 1)) := by
          rw [e]; exact Prod.ext (by simp only [g6]; push_cast; ring) rfl
        obtain ⟨hk0, -⟩ := segPt_tile hadj hk4 e2
        exact h0 hk0

/-- Parity is constant along the walk `P[i+1..k]`. -/
theorem walk_parity {k : ℕ} (hk : k < D.P.vertices.length) (hik : D.i + 1 ≤ k) {n : ℕ}
    (hn : n ≤ 4 * (k - (D.i + 1))) :
    D.polygon.vertexParity (walkPt D.P.vertexAt (D.i + 1) n) =
      D.polygon.vertexParity (scale4Position (D.P.vertexAt (D.i + 1))) := by
  induction n with
  | zero => rw [walkPt_of_mod (by norm_num)]
  | succ n ih =>
    rw [← ih (by omega)]
    symm
    exact D.polygon.vertexParity_eq_of_unitStep
      (walkPt_unitStep (D.P.adjacent_vertexAt (by omega)))
      (D.walk_not_visits hk hik (by omega)) (D.walk_not_visits hk hik hn)

/-- The first vertex after `g_i` is inside: `4 P_(i+1)` has parity one (test column
`x = 4x_i + 3`, entering from below the baseline). -/
theorem succ_i_parity :
    D.polygon.vertexParity (scale4Position (D.P.vertexAt (D.i + 1))) = 1 := by
  obtain ⟨hL3, hL4, hL5, h1, h2, h3, h4, h5, h6, hx, hyi, hyj, hS1⟩ := D.facts
  -- the baseline edge in column `4x_i + 3`
  have hbot : D.polygon.parity (4 * (D.P.vertexAt D.i 0) + 3, 4 * D.Y) = 1 := by
    have hn := D.polygon.parity_north (4 * (D.P.vertexAt D.i 0) + 3, 4 * D.Y - 1)
    simp only [Cell.north, Cell.northEdge, sub_add_cancel] at hn
    rw [hn, D.parity_below (by simp), zero_add,
      D.polygon.cast_multiplicity_eq_one_iff D.polygon_isSimple]
    refine ⟨D.S3 + 1, by change D.S3 + 1 < D.S6; omega, ?_⟩
    change UnitEdge.Traverses _ (D.vertex (D.S3 + 1)) (D.vertex (D.S3 + 1 + 1))
    rw [D.vertex_g4 (by omega) (by omega), D.vertex_g4 (by omega) (by omega),
      show D.S3 + 1 - D.S3 = 1 by omega, show D.S3 + 1 + 1 - D.S3 = 2 by omega]
    left
    simp only [UnitEdge.tip, UnitEdge.base, g4, Prod.mk.injEq, and_true]
    push_cast
    omega
  have key : ∀ k : ℕ, 4 * D.Y + k ≤ 4 * (D.P.vertexAt D.i 1) →
      D.polygon.parity (4 * (D.P.vertexAt D.i 0) + 3, 4 * D.Y + k) = 1 := by
    intro k
    induction k with
    | zero => intro _; simpa using hbot
    | succ k ih =>
      intro hk
      have hnv := D.col3_not_visits (h := 4 * D.Y + k + 1) (by omega) (by push_cast at hk; omega)
      have := D.polygon.parity_north_of_not_visits (4 * (D.P.vertexAt D.i 0) + 3) (4 * D.Y + k) (Or.inl hnv)
      rw [show 4 * D.Y + ((k + 1 : ℕ) : ℤ) = 4 * D.Y + k + 1 by push_cast; ring, this]
      exact ih (by omega)
  have htop := key (4 * (D.P.vertexAt D.i 1) - 4 * D.Y).toNat (by rw [Int.toNat_of_nonneg (by omega)]; omega)
  rw [Int.toNat_of_nonneg (by omega), show 4 * D.Y + (4 * (D.P.vertexAt D.i 1) - 4 * D.Y) = 4 * (D.P.vertexAt D.i 1) by ring]
    at htop
  have hei := D.east_i
  simp only [SignedAt, AxisSign.coefficient] at hei
  have hpt : scale4Position (D.P.vertexAt (D.i + 1)) = (4 * (D.P.vertexAt D.i 0) + 3 + 1, 4 * (D.P.vertexAt D.i 1)) := by
    simp only [scale4Position, hei.1, hei.2, Prod.mk.injEq, and_true]
    omega
  have hnv0 := D.walk_not_visits (k := D.i + 1) (by have := D.hi; omega) le_rfl (n := 0) (Nat.zero_le _)
  rw [walkPt_of_mod (by norm_num)] at hnv0
  simp only [Nat.zero_div, add_zero] at hnv0
  rw [← htop]
  symm
  change D.polygon.vertexParity (4 * (D.P.vertexAt D.i 0) + 3, 4 * (D.P.vertexAt D.i 1)) = _
  rw [hpt]
  rw [hpt] at hnv0
  apply D.polygon.vertexParity_eq_of_unitStep
  · dsimp only [UnitStep]; omega
  · exact D.col3_not_visits (by omega) le_rfl
  · exact hnv0

/-- With a later vertex `P_k` weakly right of, weakly left of, or weakly above every vertex
of `P[j..i]`, the vertex `4P_k` has parity zero. -/
theorem witness_parity {k : ℕ} (hk : k < D.P.vertices.length) (hik : D.i + 1 ≤ k)
    (hwit : (∀ s, D.j ≤ s → s ≤ D.i → (D.P.vertexAt s) 0 ≤ (D.P.vertexAt k) 0) ∨
      (∀ s, D.j ≤ s → s ≤ D.i → (D.P.vertexAt k) 0 ≤ (D.P.vertexAt s) 0) ∨
      (∀ s, D.j ≤ s → s ≤ D.i → (D.P.vertexAt s) 1 ≤ (D.P.vertexAt k) 1)) :
    D.polygon.vertexParity (scale4Position (D.P.vertexAt k)) = 0 := by
  obtain ⟨hL3, hL4, hL5, -, -, -, -, -, -, hx, hyi, hyj, -⟩ := D.facts
  have hji := D.hji
  obtain ⟨b, hb⟩ := D.polygon.exists_box
  have ej := D.east_j
  simp only [SignedAt, AxisSign.coefficient] at ej
  -- coordinate bounds of the arc points
  have harc : ∀ n < D.S1, ∀ F : Position 2 → ℤ,
      (∀ s, D.j ≤ s → s ≤ D.i → F (D.P.vertexAt s) ≤ 0) →
      (∀ A B : Position 2, Adjacent A B → ∀ m < 4, F A ≤ 0 → F B ≤ 0 →
        (∃ v, segPt A B m = v ∧ True)) → True := fun _ _ _ _ _ => trivial
  clear harc
  have seg_le : ∀ {n : ℕ}, n < D.S1 → ∀ (c : Fin 2) (Z : ℤ),
      (∀ s, D.j ≤ s → s ≤ D.i → (D.P.vertexAt s) c ≤ Z) →
      (if c = 0 then (D.g1 n).1 else (D.g1 n).2) ≤ 4 * Z := by
    intro n hn c Z hZ
    have hs := D.g1_idx hn
    have b1 := hZ (D.j + 1 + n / 4) (by omega) (by omega)
    have b2 := hZ (D.j + 1 + n / 4 + 1) (by omega) (by omega)
    have hk4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rw [g1_eq]
    fin_cases c <;>
    rcases segPt_cases (D.adjP hs.le) with ⟨h0, h1, e⟩ | ⟨h0, h1, e⟩ | ⟨h0, h1, e⟩ |
        ⟨h0, h1, e⟩ <;> rw [e] <;> simp at b1 b2 ⊢ <;> omega
  have seg_ge : ∀ {n : ℕ}, n < D.S1 → ∀ (Z : ℤ),
      (∀ s, D.j ≤ s → s ≤ D.i → Z ≤ (D.P.vertexAt s) 0) → 4 * Z ≤ (D.g1 n).1 := by
    intro n hn Z hZ
    have hs := D.g1_idx hn
    have b1 := hZ (D.j + 1 + n / 4) (by omega) (by omega)
    have b2 := hZ (D.j + 1 + n / 4 + 1) (by omega) (by omega)
    have hk4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rw [g1_eq]
    rcases segPt_cases (D.adjP hs.le) with ⟨h0, h1, e⟩ | ⟨h0, h1, e⟩ | ⟨h0, h1, e⟩ |
        ⟨h0, h1, e⟩ <;> rw [e] <;> dsimp only <;> omega
  have hnvk := D.walk_not_visits hk hik (n := 4 * (k - (D.i + 1))) le_rfl
  rw [walkPt_of_mod (by omega), show D.i + 1 + 4 * (k - (D.i + 1)) / 4 = k by omega] at hnvk
  rcases hwit with hR | hL | hU
  · -- right: every polygon point has `x ≤ 4 x_k`
    have hxi := hR D.i (by omega) le_rfl
    have hxj1 := hR (D.j + 1) (by omega) (by omega)
    have hbd : ∀ p, D.polygon.Visits p → p.1 ≤ 4 * (D.P.vertexAt k) 0 := by
      intro p hp
      rcases D.visits_cases hp with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ |
          ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
      · simpa using seg_le hn 0 _ hR
      · simp only [g2]; omega
      · simp only [g3]; omega
      · simp only [g4]; omega
      · simp only [g5]; omega
      · simp only [g6]; omega
    have hbox : D.polygon.InBox ⟨b.xmin, 4 * (D.P.vertexAt k) 0, b.ymin, b.ymax⟩ := by
      intro i hi
      have h1 := hb i hi
      exact ⟨h1.1, hbd _ ⟨i, hi, rfl⟩, h1.2.2.1, h1.2.2.2⟩
    exact D.polygon.parity_eq_zero_of_cellOutside hbox (Or.inr (Or.inl (by simp [scale4Position])))
  · -- left: every polygon point has `x ≥ 4 x_k`
    have hxi := hL D.i (by omega) le_rfl
    have hbd : ∀ p, D.polygon.Visits p → 4 * (D.P.vertexAt k) 0 ≤ p.1 := by
      intro p hp
      rcases D.visits_cases hp with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ |
          ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
      · exact seg_ge hn _ hL
      · simp only [g2]; omega
      · simp only [g3]; omega
      · simp only [g4]; omega
      · simp only [g5]; omega
      · simp only [g6]; omega
    have hbox : D.polygon.InBox ⟨4 * (D.P.vertexAt k) 0, b.xmax, b.ymin, b.ymax⟩ := by
      intro i hi
      have h1 := hb i hi
      exact ⟨hbd _ ⟨i, hi, rfl⟩, h1.2.1, h1.2.2.1, h1.2.2.2⟩
    have hz : D.polygon.vertexParity (4 * (D.P.vertexAt k) 0 - 1, 4 * (D.P.vertexAt k) 1) = 0 :=
      D.polygon.parity_eq_zero_of_cellOutside hbox (Or.inl (by simp))
    rw [← hz]
    apply D.polygon.vertexParity_eq_of_unitStep
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact hnvk
    · intro hv; have := hbd _ hv; simp at this
  · -- above: every polygon point has `y ≤ 4 y_k`
    have hyi' := hU D.i (by omega) le_rfl
    have hyj' := hU D.j le_rfl (by omega)
    have hyk := D.ylow hk
    have hbd : ∀ p, D.polygon.Visits p → p.2 ≤ 4 * (D.P.vertexAt k) 1 := by
      intro p hp
      rcases D.visits_cases hp with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ |
          ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
      · simpa using seg_le hn 1 _ hU
      · simp only [g2]; omega
      · simp only [g3]; omega
      · simp only [g4]; omega
      · simp only [g5]; omega
      · simp only [g6]; omega
    have hbox : D.polygon.InBox ⟨b.xmin, b.xmax, b.ymin, 4 * (D.P.vertexAt k) 1⟩ := by
      intro i hi
      have h1 := hb i hi
      exact ⟨h1.1, h1.2.1, h1.2.2.1, hbd _ ⟨i, hi, rfl⟩⟩
    exact D.polygon.parity_eq_zero_of_cellOutside hbox
      (Or.inr (Or.inr (Or.inr (by simp [scale4Position]))))

/-- The VIS2 contradiction: a witness after `i` cannot exist. -/
theorem false_of_witness {k : ℕ} (hk : k < D.P.vertices.length) (hik : D.i + 1 ≤ k)
    (hwit : (∀ s, D.j ≤ s → s ≤ D.i → (D.P.vertexAt s) 0 ≤ (D.P.vertexAt k) 0) ∨
      (∀ s, D.j ≤ s → s ≤ D.i → (D.P.vertexAt k) 0 ≤ (D.P.vertexAt s) 0) ∨
      (∀ s, D.j ≤ s → s ≤ D.i → (D.P.vertexAt s) 1 ≤ (D.P.vertexAt k) 1)) : False := by
  have h1 := D.walk_parity hk hik (n := 4 * (k - (D.i + 1))) le_rfl
  rw [walkPt_of_mod (by omega), show D.i + 1 + 4 * (k - (D.i + 1)) / 4 = k by omega,
    D.witness_parity hk hik hwit, D.succ_i_parity] at h1
  exact absurd h1 (by decide)

end OrderPolygonData

/-- A baseline at least two below every vertex of a finite path. -/
theorem exists_pathBaseline (P : LatticePath 2) :
    ∃ Y : ℤ, ∀ s < P.vertices.length, Y + 2 ≤ (P.vertexAt s) 1 := by
  obtain ⟨Y, hY⟩ := exists_baseline P.vertexAt P.vertices.length
  exact ⟨Y, fun s hs => hY s hs.le⟩

/-- **VIS2, east (MW17 Lemma 5.3 with the printed weak premise; P r02 E1, F r03 §C.1).**  Let
`g_i`, `g_j` be east bonds of a simple path, both south-visible in the whole path, with
`x(m_i) < x(m_j)`.  If some later vertex `P_k`, `k > max(i, j)`, is weakly right of, weakly
left of, or weakly above every vertex of `P[min(i,j)..max(i,j)]`, then `i < j`. -/
theorem visible_columnOrder_east (P : LatticePath 2) {i j k : ℕ}
    (hi : i + 1 < P.vertices.length) (hj : j + 1 < P.vertices.length)
    (hk : k < P.vertices.length) (east_i : SignedAt P .positive i)
    (east_j : SignedAt P .positive j) (vis_i : VisibleAt P i) (vis_j : VisibleAt P j)
    (hx : (P.vertexAt i) 0 < (P.vertexAt j) 0) (hki : i < k) (hkj : j < k)
    (hwit : (∀ s, min i j ≤ s → s ≤ max i j → (P.vertexAt s) 0 ≤ (P.vertexAt k) 0) ∨
      (∀ s, min i j ≤ s → s ≤ max i j → (P.vertexAt k) 0 ≤ (P.vertexAt s) 0) ∨
      (∀ s, min i j ≤ s → s ≤ max i j → (P.vertexAt s) 1 ≤ (P.vertexAt k) 1)) :
    i < j := by
  by_contra hij
  have hne : i ≠ j := by rintro rfl; omega
  have hji : j < i := by omega
  have hj2 : j + 2 ≤ i := by
    by_contra h
    have hi' : i = j + 1 := by omega
    subst hi'
    have := east_j.1
    simp only [AxisSign.coefficient] at this
    omega
  obtain ⟨Y, hY⟩ := exists_pathBaseline P
  let D : OrderPolygonData :=
    { P := P, i := i, j := j, hji := hj2, hi := hi, east_i := east_i, east_j := east_j,
      vis_i := vis_i, vis_j := vis_j, hx := hx, Y := Y, Y_low := hY }
  have hmin : min i j = j := by omega
  have hmax : max i j = i := by omega
  rw [hmin, hmax] at hwit
  exact D.false_of_witness (k := k) hk (by change i + 1 ≤ k; omega) hwit

/-- **VIS2, either sign (Lemma 5.3 and Corollary 5.4).**  Let `g_i`, `g_j` be horizontal bonds
of orientation `ε`, both south-visible in the whole simple path, with `ε x(m_i) < ε x(m_j)`.
If some later vertex `P_k`, `k > max(i, j)`, is weakly right of, weakly left of, or weakly
above every vertex of `P[min(i,j)..max(i,j)]` (in particular under the printed right-or-above
clause), then `i < j`.  The west case is the VIS4 reflection `x ↦ −x` of the east case; the
right and left clauses are exchanged and the above clause is kept. -/
theorem visible_columnOrder (P : LatticePath 2) (ε : AxisSign) {i j k : ℕ}
    (hi : i + 1 < P.vertices.length) (hj : j + 1 < P.vertices.length)
    (hk : k < P.vertices.length) (sign_i : SignedAt P ε i) (sign_j : SignedAt P ε j)
    (vis_i : VisibleAt P i) (vis_j : VisibleAt P j)
    (hx : ε.coefficient * (P.vertexAt i) 0 < ε.coefficient * (P.vertexAt j) 0)
    (hki : i < k) (hkj : j < k)
    (hwit : (∀ s, min i j ≤ s → s ≤ max i j → (P.vertexAt s) 0 ≤ (P.vertexAt k) 0) ∨
      (∀ s, min i j ≤ s → s ≤ max i j → (P.vertexAt k) 0 ≤ (P.vertexAt s) 0) ∨
      (∀ s, min i j ≤ s → s ≤ max i j → (P.vertexAt s) 1 ≤ (P.vertexAt k) 1)) :
    i < j := by
  cases ε
  · -- west: reflect
    set P' := LatticePath.reflect 0 P with hP'
    have hv : ∀ s, P'.vertexAt s = reflectPosition 0 (P.vertexAt s) := reflect_vertexAt 0 P
    have hc0 : ∀ p : Position 2, reflectPosition 0 p 0 = -p 0 :=
      fun p => (reflectPosition_zero_apply p).1
    have hc1 : ∀ p : Position 2, reflectPosition 0 p 1 = p 1 :=
      fun p => (reflectPosition_zero_apply p).2
    have hsouth : reflectDirection 0 south = south := reflectDirection_zero_east.2.2.2
    have hlen : P'.vertices.length = P.vertices.length := by
      simp [hP', LatticePath.reflect, LatticePath.map_vertices]
    have hvis : ∀ s, VisibleAt P s → VisibleAt P' s := by
      intro s h
      unfold VisibleAt at h ⊢
      rw [hv, hv, hP', obstacles_reflect, ← hsouth]
      exact (visible_signTransport 0 _ _ _ _).mpr h
    have heast : ∀ s, SignedAt P .negative s → SignedAt P' .positive s := by
      intro s h
      unfold SignedAt at h ⊢
      rw [hv, hv, hc0, hc0, hc1, hc1]
      simp only [AxisSign.coefficient] at h ⊢
      omega
    simp only [AxisSign.coefficient] at hx
    refine visible_columnOrder_east P' (k := k) (by rw [hlen]; exact hi) (by rw [hlen]; exact hj)
      (by rw [hlen]; exact hk) (heast i sign_i) (heast j sign_j) (hvis i vis_i) (hvis j vis_j)
      (by rw [hv, hv, hc0, hc0]; omega) hki hkj ?_
    simp only [hv, hc0, hc1]
    rcases hwit with h | h | h
    · exact Or.inr (Or.inl fun s h1 h2 => by have := h s h1 h2; omega)
    · exact Or.inl fun s h1 h2 => by have := h s h1 h2; omega
    · exact Or.inr (Or.inr h)
  · simp only [AxisSign.coefficient, one_mul] at hx
    exact visible_columnOrder_east P hi hj hk sign_i sign_j vis_i vis_j hx hki hkj hwit

/-- Visibility of a bond is transported by the reflection `x ↦ −x` of the path (VIS4). -/
theorem visibleAt_reflect {P : LatticePath 2} {s : ℕ} (h : VisibleAt P s) :
    VisibleAt (LatticePath.reflect 0 P) s := by
  unfold VisibleAt at h ⊢
  rw [reflect_vertexAt, reflect_vertexAt, obstacles_reflect, ← reflectDirection_zero_east.2.2.2]
  exact (visible_signTransport 0 _ _ _ _).mpr h

/-- The reflection `x ↦ −x` reverses the orientation of a horizontal bond. -/
theorem signedAt_reflect {P : LatticePath 2} {ε : AxisSign} {s : ℕ} (h : SignedAt P ε s) :
    SignedAt (LatticePath.reflect 0 P) ε.opposite s := by
  unfold SignedAt at h ⊢
  rw [reflect_vertexAt, reflect_vertexAt, (reflectPosition_zero_apply _).1,
    (reflectPosition_zero_apply _).1, (reflectPosition_zero_apply _).2,
    (reflectPosition_zero_apply _).2]
  cases ε <;> simp only [AxisSign.coefficient, AxisSign.opposite] at h ⊢ <;> omega

/-! ### Non-vacuity -/

namespace VisibilityExample

open ATAM.Paths.Example (unitLaw unitTile)

/-- The row node `((v, 0), unit tile)`. -/
def rowNode (v : ℤ) : Node 2 Unit := (pos2 v 0, unitTile)

theorem rowNode_step (v : ℤ) : PositiveRouteStep unitLaw (rowNode v) (rowNode (v + 1)) := by
  refine ⟨west, ?_, by simp [bondStrength, unitLaw]⟩
  funext a
  fin_cases a <;> simp [rowNode, pos2, Position.translate, west, Direction.step,
    AxisSign.coefficient]

/-- The row ray `(0,0), (1,0), (2,0), …`. -/
def rowRay : TypedRay 2 unitLaw where
  node v := rowNode v
  injective := by
    intro a b h
    have := congrFun h 0
    simpa [rowNode, pos2] using this
  step v := by simpa using rowNode_step v

/-- The row path `(0,0), …, (5,0)`. -/
abbrev P : TypedPath 2 unitLaw := rowRay.prefixPath 5

theorem P_nodes_getElem (s : ℕ) (hs : s < P.nodes.length) : P.nodes[s] = rowNode s := by
  simp [rowRay]

theorem P_vertexAt (s : ℕ) (hs : s < 6) : P.toLatticePath.vertexAt s = pos2 s 0 := by
  rw [P.toLatticePath_vertexAt (by simpa using hs), P_nodes_getElem]
  rfl

theorem P_signed (s : ℕ) (hs : s < 5) : SignedAt P.toLatticePath .positive s := by
  rw [SignedAt, P_vertexAt s (by omega), P_vertexAt (s + 1) (by omega)]
  simp [pos2, AxisSign.coefficient]

theorem P_visible (s : ℕ) (hs : s < 5) : VisibleAt P.toLatticePath s := by
  have hh := (P_signed s hs).horizontalAt
  unfold VisibleAt
  rw [visible_south_iff (pathObstacles P.toLatticePath)
    (fun s hs => P.toLatticePath.adjacent_of_mem_bonds hs) hh]
  rintro b hb ⟨r, hr, hbr⟩
  obtain ⟨k, hk, rfl⟩ := P.toLatticePath.mem_bonds_iff.mp hb
  have hlen : P.toLatticePath.vertices.length = 6 := by simp
  rw [← P.toLatticePath.vertexAt_eq (by omega), ← P.toLatticePath.vertexAt_eq hk,
    P_vertexAt k (by omega), P_vertexAt (k + 1) (by omega)] at hbr
  rw [P_vertexAt s (by omega)] at hr
  obtain ⟨h1, -, -⟩ := hbr
  simp [pos2] at h1 hr
  omega

/-- The REP data `p = 0`, `i = 1`, `j = 4`, `ε = east`, `c = 0`, `m = 1`. -/
def R : RepData P .positive 0 1 where
  p := 0
  i := 1
  j := 4
  p_lt_i := by norm_num
  i_lt_j := by norm_num
  j_succ_lt := by simp
  sign_p := P_signed 0 (by norm_num)
  sign_i := P_signed 1 (by norm_num)
  sign_j := P_signed 4 (by norm_num)
  col_p := by simp [bondColumn, P_vertexAt 0 (by norm_num), pos2]
  vis_p := P_visible 0 (by norm_num)
  vis_i := P_visible 1 (by norm_num)
  vis_j := P_visible 4 (by norm_num)
  label := by rw [P_nodes_getElem, P_nodes_getElem]
  side := by simp [P_vertexAt 1 (by norm_num), pos2, AxisSign.coefficient]
  disp := by
    simp [P_vertexAt 1 (by norm_num), P_vertexAt 4 (by norm_num), pos2, AxisSign.coefficient]
  dy := by simp [P_vertexAt 1 (by norm_num), P_vertexAt 4 (by norm_num), pos2]

/-- The pump word of `R` is the row. -/
theorem R_q (v : ℕ) : R.q v = rowNode v := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    by_cases hv : v ≤ 4
    · rw [show R.q v = P.nodes[v]'(by simp; omega) from P.pumpWord_prefix _ _ _ _ hv,
        P_nodes_getElem]
    · have h := (P.pumpWord_period R.i R.j R.i_lt_j R.hj).2 (v - 3) (by change 1 < v - 3; omega)
      change R.q (v - 3 + (4 - 1)) = _ at h
      have ih' := ih (v - 3) (by omega)
      change P.pumpWord R.i R.j R.i_lt_j R.hj (v - 3) = _ at ih'
      rw [show v - 3 + (4 - 1) = v by omega, ih'] at h
      rw [h]
      have hvec : P.pumpVector R.i R.j (by change 1 < P.nodes.length; simp) R.hj = pos2 3 0 := by
        unfold TypedPath.pumpVector
        rw [P_nodes_getElem, P_nodes_getElem]
        change pos2 (4 : ℕ) 0 - pos2 (1 : ℕ) 0 = pos2 3 0
        funext a; fin_cases a <;> simp [pos2]
      rw [hvec]
      apply Prod.ext
      · funext a
        fin_cases a <;> simp [rowNode, Node.translate, pos2, Position.translate] <;> omega
      · rfl

/-- The prefix `q[0..8)`. -/
abbrev Q : TypedPath 2 unitLaw := rowRay.prefixPath 7

theorem hQ : Q.nodes = (List.range 8).map R.q := by
  simp only [TypedRay.prefixPath_nodes]
  congr 1
  funext v
  rw [R_q]
  rfl

/-- The blocking configuration: one cell at `(8, 0)`. -/
def σ : Configuration (Position 2) Unit := fun x => if x = pos2 8 0 then some () else none

theorem mem_σ {x : Position 2} : x ∈ σ.support ↔ x = pos2 8 0 := by
  rw [Configuration.mem_support]
  unfold σ
  split_ifs with h <;> simp [h]

/-- VIS3′ consumer form applies. -/
theorem example_keeps_visible :
    VisibleFrom (pathObstacles Q.toLatticePath) south (P.toLatticePath.vertexAt R.p)
        (P.toLatticePath.vertexAt (R.p + 1)) ∧
      VisibleFrom (pathObstacles Q.toLatticePath) south (P.toLatticePath.vertexAt R.i)
        (P.toLatticePath.vertexAt (R.i + 1)) :=
  pump_keeps_visible_of_rep R (by norm_num) (r := 8) (by change 4 < 8; norm_num) hQ

/-- VIS3e applies: `q[0..8)` stops at the blocking cell. -/
theorem example_join_visible :
    R.j + 1 < 8 ∧ R.q R.j = P.nodes[R.j]'R.hj ∧
      (R.q (R.j + 1)).1 = P.toLatticePath.vertexAt (R.j + 1) ∧
      PositiveRouteStep unitLaw (R.q R.j) (R.q (R.j + 1)) ∧
      (P.toLatticePath.vertexAt R.j, P.toLatticePath.vertexAt (R.j + 1)) ∈
        Q.toLatticePath.bonds ∧
      VisibleFrom (pathObstacles Q.toLatticePath) south (P.toLatticePath.vertexAt R.j)
        (P.toLatticePath.vertexAt (R.j + 1)) :=
  pump_join_visible R σ (by
      intro n hn hσ
      rw [mem_σ] at hσ
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hn
      rw [P_nodes_getElem] at hσ
      have := congrFun hσ 0
      simp [rowNode, pos2] at this hk
      omega)
    (r := 8) (by change 4 < 8; norm_num) (Or.inl (by rw [R_q, mem_σ]; rfl)) hQ
    example_keeps_visible.2

/-- P4L applies. -/
theorem example_lowestCrossing :
    R.q R.p = P.nodes[R.p]'(by simp [R]) ∧ R.q (R.p + 1) = P.nodes[R.p + 1]'(by simp [R]) ∧
      (P.toLatticePath.vertexAt R.p, P.toLatticePath.vertexAt (R.p + 1)) ∈
        Q.toLatticePath.bonds ∧
      ∀ s : Segment, (s ∈ Q.toLatticePath.bonds ∧ HorizontalAt s 0 (s.1 1) ∧
          VisibleFrom (pathObstacles Q.toLatticePath) south s.1 s.2) ↔
        s = (P.toLatticePath.vertexAt R.p, P.toLatticePath.vertexAt (R.p + 1)) :=
  pump_lowestCrossing_preserved R (by norm_num) (r := 8) (by change 4 < 8; norm_num) hQ

/-- VIS2 applies (east): on the row path, `g_1`, `g_4` east and visible, witness `P_5` right
of `P[1..4]`. -/
theorem example_columnOrder_east : (1 : ℕ) < 4 :=
  visible_columnOrder P.toLatticePath .positive (i := 1) (j := 4) (k := 5) (by simp) (by simp)
    (by simp) (P_signed 1 (by norm_num)) (P_signed 4 (by norm_num)) (P_visible 1 (by norm_num))
    (P_visible 4 (by norm_num))
    (by simp [P_vertexAt 1 (by norm_num), P_vertexAt 4 (by norm_num), pos2, AxisSign.coefficient])
    (by norm_num) (by norm_num)
    (Or.inl fun s h1 h2 => by
      norm_num at h1 h2
      rw [P_vertexAt s (by omega), P_vertexAt 5 (by norm_num)]
      simp [pos2]
      omega)

/-- VIS2 applies (west, Corollary 5.4): on the reflected row path, `g_1`, `g_4` west and
visible, witness `P_5` left of `P[1..4]`. -/
theorem example_columnOrder_west : (1 : ℕ) < 4 := by
  have hv : ∀ s, s < 6 → (LatticePath.reflect 0 P.toLatticePath).vertexAt s = pos2 (-(s : ℤ)) 0 := by
    intro s hs
    rw [reflect_vertexAt, P_vertexAt s hs]
    funext a
    fin_cases a <;> simp [pos2, reflectPosition]
  have hlen : (LatticePath.reflect 0 P.toLatticePath).vertices.length = 6 := by
    simp [LatticePath.reflect, LatticePath.map_vertices]
  refine visible_columnOrder (LatticePath.reflect 0 P.toLatticePath) .negative (i := 1) (j := 4)
    (k := 5) (by rw [hlen]; norm_num) (by rw [hlen]; norm_num) (by rw [hlen]; norm_num)
    (signedAt_reflect (P_signed 1 (by norm_num))) (signedAt_reflect (P_signed 4 (by norm_num)))
    (visibleAt_reflect (P_visible 1 (by norm_num))) (visibleAt_reflect (P_visible 4 (by norm_num)))
    ?_ (by norm_num) (by norm_num) (Or.inr (Or.inl fun s h1 h2 => ?_))
  · rw [hv 1 (by norm_num), hv 4 (by norm_num)]
    simp [pos2, AxisSign.coefficient]
  · norm_num at h1 h2
    rw [hv s (by omega), hv 5 (by norm_num)]
    simp [pos2]
    omega

end VisibilityExample

end MW17
end Tile
