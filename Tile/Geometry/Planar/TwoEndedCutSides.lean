/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Planar.TwoEndedCut
import Tile.Geometry.Planar.Turn

/-!
# Sides of a two-ended cut: local laws, calibrated shores, far references (MRW20 group B2)

Rows G1.5–G1.8 and the calibrated vertical-ray row G1.18 of PLAN v10 §5.11.3 (B2), proved on
the one carrier `TwoEndedCut` of `Geometry/Planar/TwoEndedCut`.  G1.10/G1.11 are in the second
half of this file (mixed tails only).
-/

namespace Tile
namespace Geometry
namespace Planar

/-- The lower flank cell of a unit edge (below a horizontal edge, left of a vertical one). -/
def UnitEdge.flankLo : UnitEdge → Cell
  | .horizontal b => (b.1, b.2 - 1)
  | .vertical b => (b.1 - 1, b.2)

/-- The upper flank cell of a unit edge (above a horizontal edge, right of a vertical one). -/
def UnitEdge.flankHi : UnitEdge → Cell
  | .horizontal b => b
  | .vertical b => b

/-- A cell is incident to the lattice point `p` when `p` is one of its four corners. -/
def CellIncident (p : Point) (c : Cell) : Prop :=
  (c.1 = p.1 ∨ c.1 = p.1 - 1) ∧ (c.2 = p.2 ∨ c.2 = p.2 - 1)

namespace TwoEndedCut
variable (κ : TwoEndedCut)

theorem ind_eq_one_iff (P : Prop) [Decidable P] : ind P = 1 ↔ P := by
  unfold ind; split_ifs with h <;> simp [h]

theorem add_ne_self_iff (a i : ZMod 2) : a + i ≠ a ↔ i = 1 := by revert a i; decide

theorem ind_false (P : Prop) [Decidable P] (h : ¬P) : ind P = 0 := by unfold ind; rw [if_neg h]

/-- The endpoints of a cut edge are cut points. -/
theorem cutEdge_endpoints {e : UnitEdge} (h : κ.isCutEdge e) :
    κ.OnCut e.base ∧ κ.OnCut e.tip := by
  obtain ⟨k, hk⟩ := h
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨⟨k, h1⟩, ⟨k + 1, h2⟩⟩
  · exact ⟨⟨k + 1, h2⟩, ⟨k, h1⟩⟩

theorem not_isCutEdge_of_endpoint {p : Point} (hp : ¬κ.OnCut p) {e : UnitEdge}
    (he : e.base = p ∨ e.tip = p) : ¬κ.isCutEdge e := by
  intro h
  have := κ.cutEdge_endpoints h
  rcases he with he | he
  · exact hp (he ▸ this.1)
  · exact hp (he ▸ this.2)

/-- **G1.5, edge form.** The two cells flanking `e` have different side parity iff `e` is a
cut edge. -/
theorem flank_parity_ne_iff (e : UnitEdge) :
    κ.sideParity e.flankHi ≠ κ.sideParity e.flankLo ↔ κ.isCutEdge e := by
  cases e with
  | horizontal b =>
    have h := κ.sideParity_north (b.1, b.2 - 1)
    simp only [Cell.north, Cell.northEdge, sub_add_cancel] at h
    simp only [UnitEdge.flankHi, UnitEdge.flankLo]
    rw [h, add_ne_self_iff, ind_eq_one_iff]
  | vertical b =>
    have h := κ.sideParity_east (b.1 - 1, b.2)
    simp only [Cell.east, Cell.eastEdge, sub_add_cancel] at h
    simp only [UnitEdge.flankHi, UnitEdge.flankLo]
    rw [h, add_ne_self_iff, ind_eq_one_iff]

theorem flank_parity_eq_of_not (e : UnitEdge) (h : ¬κ.isCutEdge e) :
    κ.sideParity e.flankHi = κ.sideParity e.flankLo := by
  by_contra hne
  exact h ((κ.flank_parity_ne_iff e).mp hne)

/-- The four cells at an off-cut point all have the point's parity. -/
theorem cells_at_offcut {p : Point} (hp : ¬κ.OnCut p) {c : Cell} (hc : CellIncident p c) :
    κ.sideParity c = κ.pointParity p := by
  obtain ⟨a, b⟩ := p
  have hW := κ.flank_parity_eq_of_not (.vertical (a, b))
    (κ.not_isCutEdge_of_endpoint hp (Or.inl rfl))
  have hS := κ.flank_parity_eq_of_not (.horizontal (a, b))
    (κ.not_isCutEdge_of_endpoint hp (Or.inl rfl))
  have hSW := κ.flank_parity_eq_of_not (.horizontal (a - 1, b))
    (κ.not_isCutEdge_of_endpoint hp (Or.inr (by simp [UnitEdge.tip])))
  simp only [UnitEdge.flankHi, UnitEdge.flankLo] at hW hS hSW
  obtain ⟨h1, h2⟩ := hc
  simp only at h1 h2
  unfold pointParity
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have : c = (a, b) := Prod.ext h1 h2
    rw [this]
  · have : c = (a, b - 1) := Prod.ext h1 h2
    rw [this, ← hS]
  · have : c = (a - 1, b) := Prod.ext h1 h2
    rw [this, ← hW]
  · have : c = (a - 1, b - 1) := Prod.ext h1 h2
    rw [this, ← hSW]
    exact hW.symm

/-- **G1.5.** (i) Across the cells flanking `e` the parity differs iff `e` is a cut edge;
(ii) at every off-cut point all four incident cells have the point's parity; (iii) adjacent
off-cut points have equal point parity. -/
theorem g1_5 :
    (∀ e : UnitEdge, κ.sideParity e.flankHi ≠ κ.sideParity e.flankLo ↔ κ.isCutEdge e) ∧
    (∀ p, ¬κ.OnCut p → ∀ c, CellIncident p c → κ.sideParity c = κ.pointParity p) ∧
    (∀ p q, UnitStep p q → ¬κ.OnCut p → ¬κ.OnCut q → κ.pointParity p = κ.pointParity q) := by
  refine ⟨κ.flank_parity_ne_iff, fun p hp c hc => κ.cells_at_offcut hp hc, ?_⟩
  intro p q hpq hp hq
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  simp only [UnitStep] at hpq
  -- the cell shared by the two points
  have inc : ∀ a b x y : ℤ, CellIncident (a, b) (x, y) ↔ (x = a ∨ x = a - 1) ∧
      (y = b ∨ y = b - 1) :=
    fun _ _ _ _ => Iff.rfl
  have key : ∃ c : Cell, CellIncident (a, b) c ∧ CellIncident (a', b') c := by
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(a, b), by rw [inc]; omega, by rw [inc]; omega⟩
    · exact ⟨(a', b), by rw [inc]; omega, by rw [inc]; omega⟩
    · exact ⟨(a, b), by rw [inc]; omega, by rw [inc]; omega⟩
    · exact ⟨(a, b'), by rw [inc]; omega, by rw [inc]; omega⟩
  obtain ⟨c, hc1, hc2⟩ := key
  rw [← κ.cells_at_offcut hp hc1, ← κ.cells_at_offcut hq hc2]

/-! ### G1.6 -/

/-- Dual-cell adjacency across a non-cut edge. -/
def DualAdj (c c' : Cell) : Prop :=
  (c' = c.east ∧ ¬κ.isCutEdge c.eastEdge) ∨ (c = c'.east ∧ ¬κ.isCutEdge c'.eastEdge) ∨
  (c' = c.north ∧ ¬κ.isCutEdge c.northEdge) ∨ (c = c'.north ∧ ¬κ.isCutEdge c'.northEdge)

/-- Finite dual-cell walks across non-cut edges. -/
def DualReach : Cell → Cell → Prop := Relation.ReflTransGen κ.DualAdj

theorem DualAdj.symm {κ : TwoEndedCut} {c c' : Cell} (h : κ.DualAdj c c') : κ.DualAdj c' c := by
  unfold DualAdj at *
  tauto

theorem DualReach.symm {κ : TwoEndedCut} {c c' : Cell} (h : κ.DualReach c c') :
    κ.DualReach c' c := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih

theorem DualReach.trans {κ : TwoEndedCut} {c c' c'' : Cell} (h : κ.DualReach c c')
    (h' : κ.DualReach c' c'') : κ.DualReach c c'' := Relation.ReflTransGen.trans h h'

theorem DualAdj.parity {κ : TwoEndedCut} {c c' : Cell} (h : κ.DualAdj c c') :
    κ.sideParity c = κ.sideParity c' := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [κ.sideParity_east, ind_false _ h, add_zero]
  · rw [κ.sideParity_east, ind_false _ h, add_zero]
  · rw [κ.sideParity_north, ind_false _ h, add_zero]
  · rw [κ.sideParity_north, ind_false _ h, add_zero]

/-- **G1.6 (dual walks).** A finite dual-cell walk across non-cut edges has constant
side parity. -/
theorem DualReach.parity {κ : TwoEndedCut} {c c' : Cell} (h : κ.DualReach c c') :
    κ.sideParity c = κ.sideParity c' := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => rw [ih, hbc.parity]

/-- **G1.6 (primal walks).** A finite unit-step walk whose vertices avoid `OnCut κ` has constant
point parity. -/
theorem pointParity_walk (β : ℕ → Point) (n : ℕ) (hstep : ∀ i < n, UnitStep (β i) (β (i + 1)))
    (hoff : ∀ i ≤ n, ¬κ.OnCut (β i)) : ∀ i ≤ n, κ.pointParity (β i) = κ.pointParity (β 0) := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [← ih (by omega)]
    exact (κ.g1_5.2.2 _ _ (hstep i (by omega)) (hoff i (by omega)) (hoff (i + 1) hi)).symm

/-- **G1.6 (contact).** A finite unit-step walk from a strictly left point to a strictly right
point meets the cut. -/
theorem contact_of_opposite (β : ℕ → Point) (n : ℕ) (hstep : ∀ i < n, UnitStep (β i) (β (i + 1)))
    (h0 : κ.StrictLeft (β 0)) (hn : κ.StrictRight (β n)) : ∃ i ≤ n, κ.OnCut (β i) := by
  by_contra hno
  have hno' : ∀ i ≤ n, ¬κ.OnCut (β i) := fun i hi h => hno ⟨i, hi, h⟩
  have := κ.pointParity_walk β n hstep hno' n le_rfl
  rw [h0.2] at this
  have h2 := hn.2
  rw [this] at h2
  have hz : ∀ a : ZMod 2, a ≠ a + 1 := by decide
  exact hz _ h2

/-- **G1.6.** Constancy along avoiding vertex walks and dual walks; opposite strict sides force
a cut contact. -/
theorem g1_6 :
    (∀ (β : ℕ → Point) (n : ℕ), (∀ i < n, UnitStep (β i) (β (i + 1))) → (∀ i ≤ n, ¬κ.OnCut (β i)) →
      ∀ i ≤ n, κ.pointParity (β i) = κ.pointParity (β 0)) ∧
    (∀ c c', κ.DualReach c c' → κ.sideParity c = κ.sideParity c') ∧
    (∀ (β : ℕ → Point) (n : ℕ), (∀ i < n, UnitStep (β i) (β (i + 1))) → κ.StrictLeft (β 0) →
      κ.StrictRight (β n) → ∃ i ≤ n, κ.OnCut (β i)) :=
  ⟨fun β n h1 h2 => κ.pointParity_walk β n h1 h2, fun _ _ h => h.parity,
    fun β n h1 h2 h3 => κ.contact_of_opposite β n h1 h2 h3⟩

/-! ### G1.7 far references and the `leftValue` table -/

theorem rayRow_below (d : AxisSign) {y b : ℤ} (h : b < y) : RayRow d y b ↔ d = .negative := by
  cases d <;> simp [RayRow] <;> omega

theorem rayRow_above (d : AxisSign) {y b : ℤ} (h : y ≤ b) : RayRow d y b ↔ d = .positive := by
  cases d <;> simp [RayRow] <;> omega

/-- Cells in a row below the whole core: only the south tails contribute. -/
theorem sideParity_below (c : Cell) (hy : ∀ i ≤ κ.m, c.2 < (κ.core.pt i).2) :
    κ.sideParity c =
      ind (κ.d0 = .negative ∧ κ.X0 ≤ c.1) + ind (κ.d1 = .negative ∧ κ.X1 ≤ c.1) := by
  rw [sideParity_eq]
  have hcore : ∑ i ∈ Finset.range κ.m, ind (LeftCross c (κ.core.pt i) (κ.core.pt (i + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi := Finset.mem_range.mp hi
    have h1 := hy i (by omega)
    have h2 := hy (i + 1) (by omega)
    apply ind_false
    unfold LeftCross
    omega
  have h0 : c.2 < κ.y0 := hy 0 (Nat.zero_le _)
  have hm : c.2 < κ.y1 := hy κ.m le_rfl
  rw [hcore, zero_add]
  rw [ind_congr (and_congr_left' (rayRow_below κ.d0 h0)),
    ind_congr (and_congr_left' (rayRow_below κ.d1 hm))]

/-- Cells in a row above the whole core: only the north tails contribute. -/
theorem sideParity_above (c : Cell) (hy : ∀ i ≤ κ.m, (κ.core.pt i).2 ≤ c.2) :
    κ.sideParity c =
      ind (κ.d0 = .positive ∧ κ.X0 ≤ c.1) + ind (κ.d1 = .positive ∧ κ.X1 ≤ c.1) := by
  rw [sideParity_eq]
  have hcore : ∑ i ∈ Finset.range κ.m, ind (LeftCross c (κ.core.pt i) (κ.core.pt (i + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi := Finset.mem_range.mp hi
    have h1 := hy i (by omega)
    have h2 := hy (i + 1) (by omega)
    apply ind_false
    unfold LeftCross
    omega
  have h0 : κ.y0 ≤ c.2 := hy 0 (Nat.zero_le _)
  have hm : κ.y1 ≤ c.2 := hy κ.m le_rfl
  rw [hcore, zero_add]
  rw [ind_congr (and_congr_left' (rayRow_above κ.d0 h0)),
    ind_congr (and_congr_left' (rayRow_above κ.d1 hm))]

/-- Cells west of the whole core have parity zero. -/
theorem sideParity_west (c : Cell) (hx : ∀ i ≤ κ.m, c.1 < (κ.core.pt i).1) :
    κ.sideParity c = 0 := by
  rw [sideParity_eq]
  have hcore : ∑ i ∈ Finset.range κ.m, ind (LeftCross c (κ.core.pt i) (κ.core.pt (i + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi := Finset.mem_range.mp hi
    have h1 := hx i (by omega)
    apply ind_false
    unfold LeftCross
    omega
  have h0 : c.1 < κ.X0 := hx 0 (Nat.zero_le _)
  have hm : c.1 < κ.X1 := hx κ.m le_rfl
  rw [hcore, ind_false _ (fun h => by have := h.2; omega),
      ind_false _ (fun h => by have := h.2; omega)]
  rfl

theorem ind_not_eq (P : Prop) [Decidable P] : ind (¬P) = 1 + ind P := by
  unfold ind; split_ifs <;> first | rfl | (exfalso; tauto) | decide

theorem leftValue_neg (hd : κ.d0 = .negative) :
    κ.leftValue = ind (κ.d1 = .negative ∧ κ.X1 < κ.X0) := by
  obtain ⟨B, hB, -⟩ := κ.exists_covers []
  have h := (κ.step_cells (-(κ.N0 B : ℤ))).1
  have hc0 : κ.d0.coefficient = -1 := (negative_iff _).mp hd
  have n0 := hB.N0_pos
  have h0 := hB.x0
  have e1 := hB.cutPt_start
  have e2 := κ.cutPt_ray0' (κ.N0 B - 1)
  have hsp : tailRow B κ.d0.coefficient = B.ymin - 1 ∧ (κ.N0 B : ℤ) = κ.y0 - B.ymin + 1 := by
    rcases hB.spec0 with ⟨c, t, hN⟩ | ⟨c, t, hN⟩ <;> omega
  rw [show -(κ.N0 B : ℤ) + 1 = -((κ.N0 B - 1 : ℕ) : ℤ) by omega, e1, e2, hsp.1] at h
  have e3 : κ.y0 + κ.d0.coefficient * ((κ.N0 B - 1 : ℕ) : ℤ) = B.ymin := by
    rw [hc0]; omega
  rw [e3] at h
  have hl := leftCell_from_south κ.X0 B.ymin
  rw [hl] at h
  have hb : ∀ i ≤ κ.m, (κ.X0 - 1, B.ymin - 1).2 < (κ.core.pt i).2 := by
    intro i hi; have := hB i hi; simp only [Box.Contains] at this; simp only; omega
  rw [← h, κ.sideParity_below _ hb]
  simp only
  rw [ind_false _ (fun h => by have := h.2; omega), zero_add]
  apply ind_congr
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩

theorem leftValue_pos (hd : κ.d0 = .positive) :
    κ.leftValue = 1 + ind (κ.d1 = .positive ∧ κ.X1 ≤ κ.X0) := by
  obtain ⟨B, hB, -⟩ := κ.exists_covers []
  have h := (κ.step_cells (-(κ.N0 B : ℤ))).1
  have hc0 : κ.d0.coefficient = 1 := (positive_iff _).mp hd
  have n0 := hB.N0_pos
  have h0 := hB.x0
  have e1 := hB.cutPt_start
  have e2 := κ.cutPt_ray0' (κ.N0 B - 1)
  have hsp : tailRow B κ.d0.coefficient = B.ymax + 1 ∧ (κ.N0 B : ℤ) = B.ymax + 1 - κ.y0 := by
    rcases hB.spec0 with ⟨c, t, hN⟩ | ⟨c, t, hN⟩ <;> omega
  rw [show -(κ.N0 B : ℤ) + 1 = -((κ.N0 B - 1 : ℕ) : ℤ) by omega, e1, e2, hsp.1] at h
  have e3 : κ.y0 + κ.d0.coefficient * ((κ.N0 B - 1 : ℕ) : ℤ) = B.ymax := by
    rw [hc0]; omega
  rw [e3] at h
  have hl := leftCell_south κ.X0 (B.ymax + 1)
  simp only [add_sub_cancel_right] at hl
  rw [hl] at h
  have hb : ∀ i ≤ κ.m, (κ.core.pt i).2 ≤ (κ.X0, B.ymax).2 := by
    intro i hi; have := hB i hi; simp only [Box.Contains] at this; simp only; omega
  rw [← h, κ.sideParity_above _ hb]
  simp only
  rw [ind_congr (show (κ.d0 = .positive ∧ κ.X0 ≤ κ.X0) ↔
      True from ⟨fun _ => trivial, fun _ => ⟨hd, le_rfl⟩⟩)]
  unfold ind
  simp

/-- **G1.7.** Far references and the four-case `leftValue` table. -/
theorem g1_7 :
    (∀ c : Cell, (∀ i ≤ κ.m, c.1 < (κ.core.pt i).1) → κ.sideParity c = 0) ∧
    (∀ c : Cell, (∀ i ≤ κ.m, (κ.core.pt i).1 ≤ c.1) → (∀ i ≤ κ.m, c.2 < (κ.core.pt i).2) →
      κ.sideParity c = ind (κ.d0 = .negative) + ind (κ.d1 = .negative)) ∧
    (∀ c : Cell, (∀ i ≤ κ.m, (κ.core.pt i).1 ≤ c.1) → (∀ i ≤ κ.m, (κ.core.pt i).2 ≤ c.2) →
      κ.sideParity c = ind (κ.d0 = .positive) + ind (κ.d1 = .positive)) ∧
    (κ.d0 = .negative ∧ κ.d1 = .positive → κ.leftValue = 0) ∧
    (κ.d0 = .positive ∧ κ.d1 = .negative → κ.leftValue = 1) ∧
    (κ.d0 = .negative ∧ κ.d1 = .negative → κ.leftValue = ind (κ.X1 < κ.X0)) ∧
    (κ.d0 = .positive ∧ κ.d1 = .positive → κ.leftValue = ind (κ.X0 < κ.X1)) ∧
    (κ.d0 = .negative ∧ κ.d1 = .positive →
      (∀ c : Cell, (∀ i ≤ κ.m, c.1 < (κ.core.pt i).1) → κ.LeftCell c) ∧
      (∀ c : Cell, (∀ i ≤ κ.m, (κ.core.pt i).1 ≤ c.1) →
        ((∀ i ≤ κ.m, c.2 < (κ.core.pt i).2) ∨ (∀ i ≤ κ.m, (κ.core.pt i).2 ≤ c.2)) →
        κ.RightCell c)) := by
  have hW := fun c hc => κ.sideParity_west c hc
  have hE1 : ∀ c : Cell, (∀ i ≤ κ.m, (κ.core.pt i).1 ≤ c.1) → (∀ i ≤ κ.m, c.2 < (κ.core.pt i).2) →
      κ.sideParity c = ind (κ.d0 = .negative) + ind (κ.d1 = .negative) := by
    intro c hx hy
    rw [κ.sideParity_below c hy]
    have a0 : κ.X0 ≤ c.1 := hx 0 (Nat.zero_le _)
    have a1 : κ.X1 ≤ c.1 := hx κ.m le_rfl
    rw [ind_congr (and_iff_left a0), ind_congr (and_iff_left a1)]
  have hE2 : ∀ c : Cell, (∀ i ≤ κ.m, (κ.core.pt i).1 ≤ c.1) → (∀ i ≤ κ.m, (κ.core.pt i).2 ≤ c.2) →
      κ.sideParity c = ind (κ.d0 = .positive) + ind (κ.d1 = .positive) := by
    intro c hx hy
    rw [κ.sideParity_above c hy]
    have a0 : κ.X0 ≤ c.1 := hx 0 (Nat.zero_le _)
    have a1 : κ.X1 ≤ c.1 := hx κ.m le_rfl
    rw [ind_congr (and_iff_left a0), ind_congr (and_iff_left a1)]
  have tN : κ.d0 = .negative ∧ κ.d1 = .positive → κ.leftValue = 0 := by
    rintro ⟨h0, h1⟩
    rw [κ.leftValue_neg h0, ind_false _ (fun h => by have := h.1; rw [h1] at this; cases this)]
  refine ⟨hW, hE1, hE2, tN, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h0, h1⟩
    rw [κ.leftValue_pos h0, ind_false _ (fun h => by have := h.1; rw [h1] at this; cases this)]
    rfl
  · rintro ⟨h0, h1⟩
    rw [κ.leftValue_neg h0]
    apply ind_congr
    simp [h1]
  · rintro ⟨h0, h1⟩
    rw [κ.leftValue_pos h0]
    have hne : κ.X0 ≠ κ.X1 := fun hX => κ.same_col_same_dir_false hX
      (by rw [(positive_iff _).mp h0, (positive_iff _).mp h1])
    by_cases hlt : κ.X1 ≤ κ.X0
    · rw [ind_congr (show (κ.d1 = .positive ∧ κ.X1 ≤ κ.X0) ↔ True from
        ⟨fun _ => trivial, fun _ => ⟨h1, hlt⟩⟩), ind_false (κ.X0 < κ.X1) (by omega)]
      unfold ind; simp; decide
    · rw [ind_false (κ.d1 = .positive ∧ κ.X1 ≤ κ.X0) (fun h => hlt h.2)]
      unfold ind; rw [if_pos (by omega)]; simp
  · rintro ⟨h0, h1⟩
    have hz := tN ⟨h0, h1⟩
    refine ⟨fun c hc => ?_, fun c hx hy => ?_⟩
    · unfold LeftCell; rw [hW c hc, hz]
    · unfold RightCell
      rw [hz]
      rcases hy with hy | hy
      · rw [hE1 c hx hy, h0, h1]; decide
      · rw [hE2 c hx hy, h0, h1]; decide

/-! ### G1.8 -/

theorem leftCell_incident {p q : Point} (h : UnitStep p q) :
    CellIncident p (leftCell p q) ∧ CellIncident p (rightCell p q) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  simp only [UnitStep] at h
  unfold leftCell rightCell CellIncident
  constructor <;> (split_ifs <;> simp)

/-- **G1.8 (flank calibration).** Every oriented cut step `p → q` has left cell of parity
`leftValue` and right cell of parity `leftValue + 1`; every cut point has incident cells of both
labels.  No G1.7 and no connectivity is used. -/
theorem g1_8 :
    (∀ p q, κ.IsCutStep p q →
      κ.sideParity (leftCell p q) = κ.leftValue ∧
      κ.sideParity (rightCell p q) = κ.leftValue + 1) ∧
    (∀ p, κ.OnCut p → (∃ c, CellIncident p c ∧ κ.LeftCell c) ∧
      (∃ c, CellIncident p c ∧ κ.RightCell c)) := by
  constructor
  · rintro p q ⟨k, rfl, rfl⟩
    exact κ.step_cells k
  · rintro p ⟨k, rfl⟩
    have hs := κ.step_cells k
    have hi := leftCell_incident (κ.cutPt_unitStep k)
    exact ⟨⟨_, hi.1, hs.1⟩, ⟨_, hi.2, hs.2⟩⟩

/-! ### G1.18-cal : calibrated vertical rays -/

/-- The far-ray count `F_d(x) = ∑_{j=0,1} ind (d_j = d ∧ X_j ≤ x)` of **G1.18-cal**. -/
def farCount (d : AxisSign) (x : ℤ) : ZMod 2 :=
  ind (κ.d0 = d ∧ κ.X0 ≤ x) + ind (κ.d1 = d ∧ κ.X1 ≤ x)

theorem pointParity_ray (b : Point) (d : AxisSign) (q : ℕ → Point)
    (hq : ∀ n, q n = (b.1, b.2 + d.coefficient * (n : ℤ))) (k : ℕ)
    (hoff : ∀ n, k ≤ n → ¬κ.OnCut (q n)) :
    ∀ n, k ≤ n → κ.pointParity (q n) = κ.farCount d b.1 := by
  intro n hn
  obtain ⟨B, hB, -⟩ := κ.exists_covers []
  obtain ⟨N, hNn, hN1, hN2⟩ : ∃ N : ℕ, n ≤ N ∧ (d = .negative → b.2 - N < B.ymin) ∧
      (d = .positive → B.ymax < b.2 + N) :=
    ⟨n + (b.2 - B.ymin).toNat + (B.ymax - b.2).toNat + 1, by omega, fun _ => by omega,
      fun _ => by omega⟩
  have hc := coeff_cases d
  have hstep : ∀ i < N - n, UnitStep (q (n + i)) (q (n + i + 1)) := by
    intro i _
    rw [hq, hq]
    rcases hc with h | h <;> (simp only [UnitStep, h, true_and]; push_cast; omega)
  have hw := κ.pointParity_walk (fun i => q (n + i)) (N - n) hstep
    (fun i hi => hoff (n + i) (by omega)) (N - n) le_rfl
  have e : n + (N - n) = N := by omega
  simp only [e, Nat.add_zero] at hw
  rw [← hw]
  cases d with
  | negative =>
    have h1 := hN1 rfl
    have := κ.sideParity_below (q N) (fun i hi => by
      have := hB i hi; simp only [Box.Contains] at this
      rw [hq]; simp only [AxisSign.coefficient]; omega)
    rw [hq] at this
    unfold pointParity farCount
    rw [hq]
    exact this
  | positive =>
    have h1 := hN2 rfl
    have := κ.sideParity_above (q N) (fun i hi => by
      have := hB i hi; simp only [Box.Contains] at this
      rw [hq]; simp only [AxisSign.coefficient]; omega)
    rw [hq] at this
    unfold pointParity farCount
    rw [hq]
    exact this

/-- **G1.18-cal.** Calibrated vertical rays for all four outward sign pairs: along a ray
`q_n = b + n · v(d)` (`d ∈ {d0,d1}`, start index `k ∈ {0,1}`) avoiding the cut from index `k` on,
the point parity is the constant `F_d(b.x)`, and strict left/right is decided by comparing it with
`leftValue`.  (`k = 0` is the closed start, `k = 1` the open one.) -/
theorem g1_18_cal (b : Point) (d : AxisSign) (_hd : d = κ.d0 ∨ d = κ.d1) (k : ℕ)
    (_hk : k = 0 ∨ k = 1) (q : ℕ → Point)
    (hq : ∀ n, q n = (b.1, b.2 + d.coefficient * (n : ℤ)))
    (hoff : ∀ n, k ≤ n → ¬κ.OnCut (q n)) :
    ∀ n, k ≤ n → κ.pointParity (q n) = κ.farCount d b.1 ∧
      (κ.StrictLeft (q n) ↔ κ.farCount d b.1 = κ.leftValue) ∧
      (κ.StrictRight (q n) ↔ κ.farCount d b.1 = κ.leftValue + 1) := by
  intro n hn
  have h := κ.pointParity_ray b d q hq k hoff n hn
  refine ⟨h, ?_, ?_⟩
  · unfold StrictLeft
    rw [h]
    exact ⟨fun x => x.2, fun x => ⟨hoff n hn, x⟩⟩
  · unfold StrictRight
    rw [h]
    exact ⟨fun x => x.2, fun x => ⟨hoff n hn, x⟩⟩

/-- **G1.18, upward (south → north) specialization.** For `d0 = south`, `d1 = north` and an upward
ray avoiding the cut from index `k` on, the point parity is `ind (X1 ≤ b.x)`; the ray is strictly
left iff `b.x < X1` and strictly right iff `X1 ≤ b.x`. -/
theorem g1_18_up (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive) (b : Point) (k : ℕ)
    (hk : k = 0 ∨ k = 1) (q : ℕ → Point) (hq : ∀ n, q n = (b.1, b.2 + (n : ℤ)))
    (hoff : ∀ n, k ≤ n → ¬κ.OnCut (q n)) :
    ∀ n, k ≤ n → κ.pointParity (q n) = ind (κ.X1 ≤ b.1) ∧
      (κ.StrictLeft (q n) ↔ b.1 < κ.X1) ∧ (κ.StrictRight (q n) ↔ κ.X1 ≤ b.1) := by
  intro n hn
  have hq' : ∀ n, q n = (b.1, b.2 + AxisSign.positive.coefficient * (n : ℤ)) := by
    intro n; rw [hq]; simp [AxisSign.coefficient]
  have h := κ.g1_18_cal b .positive (Or.inr hd1.symm) k hk q hq' hoff n hn
  have hF : κ.farCount .positive b.1 = ind (κ.X1 ≤ b.1) := by
    unfold farCount
    rw [ind_false (κ.d0 = .positive ∧ κ.X0 ≤ b.1) (fun h => by have :=
                                                                h.1; rw [hd0] at this; cases this),
      ind_congr (and_iff_right_of_imp (fun _ => hd1)), zero_add]
  have hlv : κ.leftValue = 0 := (κ.g1_7.2.2.2.1) ⟨hd0, hd1⟩
  rw [hF, hlv] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · rw [h2]
    unfold ind
    split_ifs with hh <;> simp [hh] <;> omega
  · rw [h3]
    unfold ind
    split_ifs with hh <;> simp [hh] <;> omega

end TwoEndedCut

/-! ### Sectors at a lattice point (shared with the contact module) -/

/-- The cell at `p` on the left of the edge leaving `p` in direction `d` (the "sector" of `d`). -/
def sectorCell (p : Point) (d : Direction 2) : Cell := leftCell p (p + stepVector d)

theorem sectorCell_east (a b : ℤ) : sectorCell (a, b) east = (a, b) := by
  rw [sectorCell, stepVector_east]; simpa using leftCell_east a b
theorem sectorCell_west (a b : ℤ) : sectorCell (a, b) west = (a - 1, b - 1) := by
  rw [sectorCell, stepVector_west]; simpa [sub_eq_add_neg] using leftCell_west a b
theorem sectorCell_north (a b : ℤ) : sectorCell (a, b) north = (a - 1, b) := by
  rw [sectorCell, stepVector_north]; simpa using leftCell_north a b
theorem sectorCell_south (a b : ℤ) : sectorCell (a, b) south = (a, b - 1) := by
  rw [sectorCell, stepVector_south]; simpa [sub_eq_add_neg] using leftCell_south a b

theorem traverses_other {e : UnitEdge} {p a b : Point} (h1 : e.Traverses p a)
    (h2 : e.Traverses p b) : a = b := by
  cases e <;>
    (simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.ext_iff] at h1 h2 ⊢; omega)

theorem exists_dir {p q : Point} (h : UnitStep p q) : ∃ d : Direction 2, q = p + stepVector d := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only [UnitStep] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨east, by rw [stepVector_east]; simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega⟩
  · exact ⟨west, by rw [stepVector_west]; simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega⟩
  · exact ⟨north, by rw [stepVector_north]; simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega⟩
  · exact ⟨south, by rw [stepVector_south]; simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega⟩

theorem rightCell_sector (p : Point) (d : Direction 2) :
    rightCell p (p + stepVector d) = sectorCell p (turnRight d) := by
  obtain ⟨a, b⟩ := p
  rcases direction_cases d with rfl | rfl | rfl | rfl
  · rw [turnRight_east, sectorCell_south, stepVector_east]; simpa using rightCell_east a b
  · rw [turnRight_west, sectorCell_north, stepVector_west]
    simpa [sub_eq_add_neg] using rightCell_west a b
  · rw [turnRight_north, sectorCell_east, stepVector_north]; simpa using rightCell_north a b
  · rw [turnRight_south, sectorCell_west, stepVector_south]
    simpa [sub_eq_add_neg] using rightCell_south a b

theorem turnRight_turnLeft (h : Direction 2) : turnRight (turnLeft h) = h := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide
theorem turnRight_opposite (h : Direction 2) : turnRight h.opposite = turnLeft h := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide
theorem turnRight_turnRight (h : Direction 2) : turnRight (turnRight h) = h.opposite := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide

theorem stepVector_injective : Function.Injective stepVector := fun _ _ hab =>
  Direction.step_injective (Point.ofPosition_injective hab)

theorem stepVector_opposite (d : Direction 2) : stepVector d.opposite = -stepVector d := by
  apply Prod.ext <;> simp [stepVector, Point.ofPosition, Direction.step_opposite]

/-! ### G1.10 : dual-walk combinatorics -/

theorem dr_left {A : Cell → Cell → Prop} (S : Direction 2 → Cell) (h o : Direction 2)
    (ho : o ≠ h.opposite)
    (hadj : ∀ d, ¬(d = h.opposite ∨ d = o) → A (S d) (S (turnRight d))) :
    Relation.ReflTransGen A (S (turnLeft h)) (S o) := by
  rcases (nonbacktracking_iff h o).mp ho with h1 | h1 | h1
  · rw [h1]
  · rw [h1] at hadj ⊢
    have := hadj (turnLeft h) (by
      rintro (e | e)
      · exact turnLeft_ne_opposite h e
      · exact turnLeft_ne_self h e)
    rw [turnRight_turnLeft] at this
    exact Relation.ReflTransGen.single this
  · rw [h1] at hadj ⊢
    have h1' := hadj (turnLeft h) (by
      rintro (e | e)
      · exact turnLeft_ne_opposite h e
      · exact turnLeft_ne_turnRight h e)
    rw [turnRight_turnLeft] at h1'
    have h2' := hadj h (by
      rintro (e | e)
      · exact Direction.opposite_ne_self h e.symm
      · exact turnRight_ne_self h e.symm)
    exact Relation.ReflTransGen.head h1' (Relation.ReflTransGen.single h2')

theorem dr_right {A : Cell → Cell → Prop} (S : Direction 2 → Cell) (hsymm : ∀ a b, A a b → A b a)
    (h o : Direction 2) (ho : o ≠ h.opposite)
    (hadj : ∀ d, ¬(d = h.opposite ∨ d = o) → A (S d) (S (turnRight d))) :
    Relation.ReflTransGen A (S h.opposite) (S (turnRight o)) := by
  rcases (nonbacktracking_iff h o).mp ho with h1 | h1 | h1
  · rw [h1] at hadj ⊢
    rw [turnRight_turnLeft]
    have a1 := hadj (turnRight h) (by
      rintro (e | e)
      · exact turnRight_ne_opposite h e
      · exact turnLeft_ne_turnRight h e.symm)
    rw [turnRight_turnRight] at a1
    have a2 := hadj h (by
      rintro (e | e)
      · exact Direction.opposite_ne_self h e.symm
      · exact turnLeft_ne_self h e.symm)
    exact Relation.ReflTransGen.head (hsymm _ _ a1)
      (Relation.ReflTransGen.single (hsymm _ _ a2))
  · rw [h1] at hadj ⊢
    have a1 := hadj (turnRight h) (by
      rintro (e | e)
      · exact turnRight_ne_opposite h e
      · exact turnRight_ne_self h e)
    rw [turnRight_turnRight] at a1
    exact Relation.ReflTransGen.single (hsymm _ _ a1)
  · rw [h1, turnRight_turnRight]

namespace TwoEndedCut
variable (κ : TwoEndedCut)

/-- Cut-ness of an edge at the cut point `cutPt k`: exactly when the other endpoint is the
predecessor or the successor. -/
theorem isCutEdge_at_iff {e : UnitEdge} {p q : Point} {k : ℤ} (hk : κ.cutPt k = p)
    (he : e.Traverses p q) :
    κ.isCutEdge e ↔ (q = κ.cutPt (k - 1) ∨ q = κ.cutPt (k + 1)) := by
  subst hk
  constructor
  · intro hc
    have hb : e.base = κ.cutPt k ∨ e.tip = κ.cutPt k := by
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h1.symm
      · exact Or.inr h1.symm
    rcases κ.cutEdge_at hb hc with h | h
    · left
      exact (traverses_other ((UnitEdge.traverses_comm _ _ _).mp h) he).symm
    · right
      exact (traverses_other h he).symm
  · rintro (rfl | rfl)
    · refine ⟨k - 1, ?_⟩
      rw [sub_add_cancel]
      exact (UnitEdge.traverses_comm _ _ _).mp he
    · exact ⟨k, he⟩

theorem star_of_steps {u p v : Point} (h1 : κ.IsCutStep u p) (h2 : κ.IsCutStep p v) :
    ∃ k : ℤ, κ.cutPt (k - 1) = u ∧ κ.cutPt k = p ∧ κ.cutPt (k + 1) = v := by
  obtain ⟨i, hi1, hi2⟩ := h1
  obtain ⟨j, hj1, hj2⟩ := h2
  have : j = i + 1 := κ.cutPt_injective (hj1.trans hi2.symm)
  subst this
  exact ⟨i + 1, by rw [add_sub_cancel_right]; exact hi1, hj1, hj2⟩

/-- The edge leaving `p` in direction `d` has the sector of `d` and the next sector clockwise as
its two flanks. -/
theorem sector_edge (p : Point) (d : Direction 2) :
    ∃ e : UnitEdge, e.Traverses p (p + stepVector d) ∧
      ((sectorCell p d = e.flankHi ∧ sectorCell p (turnRight d) = e.flankLo) ∨
        (sectorCell p d = e.flankLo ∧ sectorCell p (turnRight d) = e.flankHi)) := by
  obtain ⟨a, b⟩ := p
  rcases direction_cases d with rfl | rfl | rfl | rfl
  · refine ⟨.horizontal (a, b), ?_, ?_⟩
    · rw [stepVector_east]
      left
      simp [UnitEdge.base, UnitEdge.tip]
    · rw [turnRight_east, sectorCell_east, sectorCell_south]
      left; simp [UnitEdge.flankHi, UnitEdge.flankLo]
  · refine ⟨.horizontal (a - 1, b), ?_, ?_⟩
    · rw [stepVector_west]
      right
      simp [UnitEdge.base, UnitEdge.tip, sub_eq_add_neg]
    · rw [turnRight_west, sectorCell_west, sectorCell_north]
      right; simp [UnitEdge.flankHi, UnitEdge.flankLo]
  · refine ⟨.vertical (a, b), ?_, ?_⟩
    · rw [stepVector_north]
      left
      simp [UnitEdge.base, UnitEdge.tip]
    · rw [turnRight_north, sectorCell_north, sectorCell_east]
      right; simp [UnitEdge.flankHi, UnitEdge.flankLo]
  · refine ⟨.vertical (a, b - 1), ?_, ?_⟩
    · rw [stepVector_south]
      right
      simp [UnitEdge.base, UnitEdge.tip, sub_eq_add_neg]
    · rw [turnRight_south, sectorCell_south, sectorCell_west]
      left; simp [UnitEdge.flankHi, UnitEdge.flankLo]

/-- The flanks of a non-cut edge are dual-adjacent. -/
theorem dualAdj_of_flanks (e : UnitEdge) (hnc : ¬κ.isCutEdge e) :
    κ.DualAdj e.flankLo e.flankHi := by
  cases e with
  | horizontal b =>
    obtain ⟨a, c⟩ := b
    refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
    · simp [UnitEdge.flankLo, UnitEdge.flankHi, Cell.north]
    · simpa [UnitEdge.flankLo, Cell.northEdge] using hnc
  | vertical b =>
    obtain ⟨a, c⟩ := b
    refine Or.inl ⟨?_, ?_⟩
    · simp [UnitEdge.flankLo, UnitEdge.flankHi, Cell.east]
    · simpa [UnitEdge.flankLo, Cell.eastEdge] using hnc

/-- The left flank cell of the cut step `k → k + 1`. -/
def LF (i : ℤ) : Cell := leftCell (κ.cutPt i) (κ.cutPt (i + 1))

/-- The right flank cell of the cut step `k → k + 1`. -/
def RF (i : ℤ) : Cell := rightCell (κ.cutPt i) (κ.cutPt (i + 1))

theorem sideParity_LF (i : ℤ) : κ.sideParity (κ.LF i) = κ.leftValue := (κ.step_cells i).1
theorem sideParity_RF (i : ℤ) : κ.sideParity (κ.RF i) = κ.leftValue + 1 := (κ.step_cells i).2

/-- Local data at the cut point `cutPt j`: the headings `h` (in) and `o` (out), the flank cells
as sectors, and dual adjacency of consecutive sectors across the non-cut edges. -/
theorem star_data (j : ℤ) :
    ∃ h o : Direction 2, o ≠ h.opposite ∧
      leftCell (κ.cutPt (j - 1)) (κ.cutPt j) = sectorCell (κ.cutPt j) (turnLeft h) ∧
      leftCell (κ.cutPt j) (κ.cutPt (j + 1)) = sectorCell (κ.cutPt j) o ∧
      rightCell (κ.cutPt (j - 1)) (κ.cutPt j) = sectorCell (κ.cutPt j) h.opposite ∧
      rightCell (κ.cutPt j) (κ.cutPt (j + 1)) = sectorCell (κ.cutPt j) (turnRight o) ∧
      ∀ d, ¬(d = h.opposite ∨ d = o) →
        κ.DualAdj (sectorCell (κ.cutPt j) d) (sectorCell (κ.cutPt j) (turnRight d)) := by
  have hu : UnitStep (κ.cutPt (j - 1)) (κ.cutPt j) := by
    simpa using κ.cutPt_unitStep (j - 1)
  obtain ⟨h, hh⟩ := exists_dir hu
  obtain ⟨o, ho⟩ := exists_dir (κ.cutPt_unitStep j)
  obtain ⟨p, hp⟩ : ∃ p, κ.cutPt j = p := ⟨_, rfl⟩
  rw [hp] at hh ho hu ⊢
  have hpu : κ.cutPt (j - 1) = p + stepVector h.opposite := by
    rw [stepVector_opposite, hh]; exact (add_neg_cancel_right _ _).symm
  have hoh : o ≠ h.opposite := by
    intro hoo
    have : κ.cutPt (j + 1) = κ.cutPt (j - 1) := by rw [ho, hpu, hoo]
    have := κ.cutPt_injective this
    omega
  refine ⟨h, o, hoh, ?_, ?_, ?_, ?_, ?_⟩
  · rw [leftCell_swap hu.symm, hpu, rightCell_sector, turnRight_opposite]
  · rw [ho]; rfl
  · rw [← leftCell_swap hu, hpu]; rfl
  · rw [ho, rightCell_sector]
  · intro d hd
    obtain ⟨e, he, hfl⟩ := sector_edge p d
    have hnc : ¬κ.isCutEdge e := by
      rw [κ.isCutEdge_at_iff hp he]
      rintro (hc | hc)
      · apply hd; left
        rw [hpu] at hc
        exact stepVector_injective (add_left_cancel hc)
      · apply hd; right
        rw [ho] at hc
        exact stepVector_injective (add_left_cancel hc)
    rcases hfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact (κ.dualAdj_of_flanks e hnc).symm
    · rw [h1, h2]; exact κ.dualAdj_of_flanks e hnc

theorem LF_step (i : ℤ) : κ.DualReach (κ.LF i) (κ.LF (i + 1)) := by
  obtain ⟨h, o, ho, e1, e2, -, -, hadj⟩ := κ.star_data (i + 1)
  have := dr_left (A := κ.DualAdj) (sectorCell (κ.cutPt (i + 1))) h o ho hadj
  rw [← e1, ← e2, add_sub_cancel_right] at this
  exact this

theorem RF_step (i : ℤ) : κ.DualReach (κ.RF i) (κ.RF (i + 1)) := by
  obtain ⟨h, o, ho, -, -, e3, e4, hadj⟩ := κ.star_data (i + 1)
  have := dr_right (A := κ.DualAdj) (sectorCell (κ.cutPt (i + 1))) (fun _ _ h => h.symm) h o ho hadj
  rw [← e3, ← e4, add_sub_cancel_right] at this
  exact this

theorem DualReach.single {c c' : Cell} (h : κ.DualAdj c c') : κ.DualReach c c' :=
  Relation.ReflTransGen.single h

theorem LF_reach_nat (i : ℤ) (n : ℕ) : κ.DualReach (κ.LF i) (κ.LF (i + n)) := by
  induction n with
  | zero => simp only [Nat.cast_zero, add_zero]; exact Relation.ReflTransGen.refl
  | succ n ih =>
    have := κ.LF_step (i + n)
    rw [show i + ((n + 1 : ℕ) : ℤ) = i + n + 1 by push_cast; ring]
    exact ih.trans this

theorem LF_conn (j k : ℤ) : κ.DualReach (κ.LF j) (κ.LF k) := by
  rcases le_total j k with h | h
  · have := κ.LF_reach_nat j (k - j).toNat
    rwa [show j + ((k - j).toNat : ℤ) = k by omega] at this
  · have := κ.LF_reach_nat k (j - k).toNat
    rw [show k + ((j - k).toNat : ℤ) = j by omega] at this
    exact this.symm

theorem RF_reach_nat (i : ℤ) (n : ℕ) : κ.DualReach (κ.RF i) (κ.RF (i + n)) := by
  induction n with
  | zero => simp only [Nat.cast_zero, add_zero]; exact Relation.ReflTransGen.refl
  | succ n ih =>
    have := κ.RF_step (i + n)
    rw [show i + ((n + 1 : ℕ) : ℤ) = i + n + 1 by push_cast; ring]
    exact ih.trans this

theorem RF_conn (j k : ℤ) : κ.DualReach (κ.RF j) (κ.RF k) := by
  rcases le_total j k with h | h
  · have := κ.RF_reach_nat j (k - j).toNat
    rwa [show j + ((k - j).toNat : ℤ) = k by omega] at this
  · have := κ.RF_reach_nat k (j - k).toNat
    rw [show k + ((j - k).toNat : ℤ) = j by omega] at this
    exact this.symm

end TwoEndedCut

theorem flank_pair {e : UnitEdge} {p q : Point} (h : e.Traverses p q) :
    (leftCell p q = e.flankHi ∧ leftCell q p = e.flankLo) ∨
      (leftCell p q = e.flankLo ∧ leftCell q p = e.flankHi) := by
  cases e with
  | horizontal b =>
    obtain ⟨a, c⟩ := b
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      simp only [UnitEdge.base, UnitEdge.tip, UnitEdge.flankHi, UnitEdge.flankLo]
      exact ⟨leftCell_east a c, leftCell_from_east a c⟩
    · right
      simp only [UnitEdge.base, UnitEdge.tip, UnitEdge.flankHi, UnitEdge.flankLo]
      exact ⟨leftCell_from_east a c, leftCell_east a c⟩
  | vertical b =>
    obtain ⟨a, c⟩ := b
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right
      simp only [UnitEdge.base, UnitEdge.tip, UnitEdge.flankHi, UnitEdge.flankLo]
      exact ⟨leftCell_north a c, leftCell_from_north a c⟩
    · left
      simp only [UnitEdge.base, UnitEdge.tip, UnitEdge.flankHi, UnitEdge.flankLo]
      exact ⟨leftCell_from_north a c, leftCell_north a c⟩

namespace TwoEndedCut
variable (κ : TwoEndedCut)

theorem cutEdge_flanks {e : UnitEdge} (hc : κ.isCutEdge e) :
    ∃ k, (e.flankHi = κ.LF k ∧ e.flankLo = κ.RF k) ∨
      (e.flankLo = κ.LF k ∧ e.flankHi = κ.RF k) := by
  obtain ⟨k, hk⟩ := hc
  refine ⟨k, ?_⟩
  have hr : leftCell (κ.cutPt (k + 1)) (κ.cutPt k) = κ.RF k := leftCell_swap (κ.cutPt_unitStep k)
  rcases flank_pair hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm.trans hr⟩
  · exact Or.inr ⟨h1.symm, h2.symm.trans hr⟩

/-- A cell is *good* when it is dual-connected to a left or a right flank cell of the cut. -/
def Good (c : Cell) : Prop := κ.DualReach c (κ.LF 0) ∨ κ.DualReach c (κ.RF 0)

theorem good_of_reach {c c' : Cell} (h : κ.DualReach c c') (hg : κ.Good c') : κ.Good c := by
  rcases hg with hg | hg
  · exact Or.inl (h.trans hg)
  · exact Or.inr (h.trans hg)

theorem good_LF (k : ℤ) : κ.Good (κ.LF k) := Or.inl (κ.LF_conn k 0)
theorem good_RF (k : ℤ) : κ.Good (κ.RF k) := Or.inr (κ.RF_conn k 0)

theorem good_flanks {e : UnitEdge} (hc : κ.isCutEdge e) :
    κ.Good e.flankHi ∧ κ.Good e.flankLo := by
  obtain ⟨k, h | h⟩ := κ.cutEdge_flanks hc
  · rw [h.1, h.2]; exact ⟨κ.good_LF k, κ.good_RF k⟩
  · rw [h.1, h.2]; exact ⟨κ.good_RF k, κ.good_LF k⟩

/-- Reaching a flank: if a column `X` of vertical cut edges runs down to a row `Y` and no other
vertical edge at or below row `Y` is a cut edge, every cell is dual-connected to a flank. -/
theorem good_all (X Y : ℤ) (hcol : ∀ y ≤ Y, κ.isCutEdge (.vertical (X, y)))
    (hoth : ∀ x y, y ≤ Y → x ≠ X → ¬κ.isCutEdge (.vertical (x, y))) : ∀ c : Cell, κ.Good c := by
  have hadjE : ∀ x y, y ≤ Y → x + 1 ≠ X → κ.DualAdj (x, y) (x + 1, y) := by
    intro x y hy hx
    exact Or.inl ⟨rfl, hoth _ _ hy hx⟩
  have row : ∀ y ≤ Y, ∀ x, κ.Good (x, y) := by
    intro y hy x
    have hE : κ.Good (X, y) := (κ.good_flanks (hcol y hy)).1
    have hW : κ.Good (X - 1, y) := (κ.good_flanks (hcol y hy)).2
    have east : ∀ n : ℕ, κ.Good (X + n, y) := by
      intro n
      induction n with
      | zero => simpa using hE
      | succ n ih =>
        have hA : κ.DualAdj (X + n, y) (X + n + 1, y) := hadjE (X + n) y hy (by omega)
        have : κ.DualReach (X + ((n + 1 : ℕ) : ℤ), y) (X + n, y) := by
          rw [show X + ((n + 1 : ℕ) : ℤ) = X + n + 1 by push_cast; ring]
          exact (DualReach.single (κ := κ) hA).symm
        exact κ.good_of_reach this ih
    have west : ∀ n : ℕ, κ.Good (X - 1 - n, y) := by
      intro n
      induction n with
      | zero => simpa using hW
      | succ n ih =>
        have hA : κ.DualAdj (X - 1 - n - 1, y) (X - 1 - n - 1 + 1, y) :=
          hadjE (X - 1 - n - 1) y hy (by omega)
        rw [show X - 1 - (n : ℤ) - 1 + 1 = X - 1 - n by ring] at hA
        have : κ.DualReach (X - 1 - ((n + 1 : ℕ) : ℤ), y) (X - 1 - n, y) := by
          rw [show X - 1 - ((n + 1 : ℕ) : ℤ) = X - 1 - n - 1 by push_cast; ring]
          exact DualReach.single (κ := κ) hA
        exact κ.good_of_reach this ih
    by_cases hx : X ≤ x
    · have := east (x - X).toNat
      rwa [show X + ((x - X).toNat : ℤ) = x by omega] at this
    · have := west (X - 1 - x).toNat
      rwa [show X - 1 - ((X - 1 - x).toNat : ℤ) = x by omega] at this
  have up : ∀ n : ℕ, ∀ x, κ.Good (x, Y + n) := by
    intro n
    induction n with
    | zero => intro x; simpa using row Y le_rfl x
    | succ n ih =>
      intro x
      rw [show Y + ((n + 1 : ℕ) : ℤ) = Y + n + 1 by push_cast; ring]
      by_cases hc : κ.isCutEdge (.horizontal (x, Y + n + 1))
      · exact (κ.good_flanks hc).1
      · have hA : κ.DualAdj (x, Y + n) (x, Y + n + 1) := Or.inr (Or.inr (Or.inl ⟨rfl, hc⟩))
        exact κ.good_of_reach (DualReach.single (κ := κ) hA).symm (ih x)
  rintro ⟨x, y⟩
  by_cases hy : y ≤ Y
  · exact row y hy x
  · have := up (y - Y).toNat x
    rwa [show Y + ((y - Y).toNat : ℤ) = y by omega] at this

/-- For a (south, north) cut every cell is dual-connected to a flank. -/
theorem good_all_negpos (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive) :
    ∀ c : Cell, κ.Good c := by
  obtain ⟨B, hB, -⟩ := κ.exists_covers []
  have hc0 : κ.d0.coefficient = -1 := (negative_iff _).mp hd0
  have hc1 : κ.d1.coefficient = 1 := (positive_iff _).mp hd1
  have low : ∀ j : ℤ, (κ.cutPt j).2 < B.ymin → j ≤ 0 ∧ κ.cutPt j = (κ.X0, κ.y0 + j) := by
    intro j hj
    rcases κ.cls j with ⟨hj0, e⟩ | ⟨n, rfl, hn, e⟩ | ⟨hjm, e⟩
    · refine ⟨hj0, ?_⟩
      rw [e, hc0]
      exact Prod.ext rfl (by simp only []; ring)
    · exfalso
      have h1 := hB n hn
      simp only [Box.Contains] at h1
      have e2 : (κ.cutPt (n : ℤ)).2 = (κ.core.pt n).2 := congrArg Prod.snd e
      omega
    · exfalso
      have h1 := hB κ.m le_rfl
      simp only [Box.Contains] at h1
      have e2 : (κ.cutPt j).2 = κ.y1 + κ.d1.coefficient * (j - κ.m) := congrArg Prod.snd e
      have h' : κ.y1 = (κ.core.pt κ.m).2 := rfl
      rw [hc1] at e2
      omega
  have hy0 : B.ymin ≤ κ.y0 := (hB 0 (Nat.zero_le _)).2.2.1
  apply κ.good_all κ.X0 (B.ymin - 2)
  · intro y hy
    refine ⟨y - κ.y0, Or.inl ⟨?_, ?_⟩⟩
    · rw [κ.cutPt_ray0 (by omega), hc0]
      exact Prod.ext rfl (by show _ = y; ring)
    · rw [κ.cutPt_ray0 (by omega), hc0]
      exact Prod.ext rfl (by show _ = y + 1; ring)
  · intro x y hy hx hc
    obtain ⟨k, hk⟩ := hc
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hl := low k (by rw [h1]; show y < B.ymin; omega)
      exact hx (congrArg Prod.fst (h1.symm.trans hl.2))
    · have hl := low (k + 1) (by rw [h2]; show y < B.ymin; omega)
      exact hx (congrArg Prod.fst (h2.symm.trans hl.2))

theorem dualAdj_reverse {c c' : Cell} (h : κ.reverse.DualAdj c c') : κ.DualAdj c c' := by
  unfold DualAdj at *
  simpa only [reverse_isCutEdge] using h

theorem dualReach_reverse {c c' : Cell} (h : κ.reverse.DualReach c c') : κ.DualReach c c' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (κ.dualAdj_reverse hbc)

theorem g1_10_negpos (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive) (c c' : Cell)
    (h : κ.sideParity c = κ.sideParity c') : κ.DualReach c c' := by
  have g := κ.good_all_negpos hd0 hd1
  have p1 := κ.sideParity_LF 0
  have p2 := κ.sideParity_RF 0
  have hz : ∀ a : ZMod 2, a ≠ a + 1 := by decide
  rcases g c with a | a <;> rcases g c' with b | b
  · exact a.trans b.symm
  · exfalso
    have e1 := a.parity
    have e2 := b.parity
    rw [p1] at e1
    rw [p2] at e2
    exact hz _ (e1.symm.trans (h.trans e2))
  · exfalso
    have e1 := a.parity
    have e2 := b.parity
    rw [p2] at e1
    rw [p1] at e2
    exact hz _ (e2.symm.trans (h.symm.trans e1))
  · exact a.trans b.symm

/-- **G1.10 (two dual components, mixed tails).**  For a cut with one south and one north tail,
two cells have equal side parity iff they are joined by a finite dual walk across non-cut edges;
both labels occur, so these are exactly the two non-empty dual components. -/
theorem g1_10 (hmix : κ.d0 ≠ κ.d1) :
    (∀ c c' : Cell, κ.sideParity c = κ.sideParity c' ↔ κ.DualReach c c') ∧
      (∃ c, κ.LeftCell c) ∧ (∃ c, κ.RightCell c) := by
  refine ⟨fun c c' => ⟨?_, fun h => h.parity⟩, ?_, ?_⟩
  · intro h
    cases hd0 : κ.d0 <;> cases hd1 : κ.d1
    · exact absurd (hd0.trans hd1.symm) hmix
    · exact κ.g1_10_negpos hd0 hd1 c c' h
    · have := κ.reverse.g1_10_negpos (by simpa [reverse] using hd1)
        (by simpa [reverse] using hd0) c c' (by rw [κ.sideParity_reverse,
                                                    κ.sideParity_reverse]; exact h)
      exact κ.dualReach_reverse this
    · exact absurd (hd0.trans hd1.symm) hmix
  · obtain ⟨c, -, hc⟩ := (κ.g1_8.2 (κ.cutPt 0) ⟨0, rfl⟩).1
    exact ⟨c, hc⟩
  · obtain ⟨c, -, hc⟩ := (κ.g1_8.2 (κ.cutPt 0) ⟨0, rfl⟩).2
    exact ⟨c, hc⟩

/-! ### G1.11 : nesting (mixed tails) -/

/-- Both flank cells of an edge are incident to both of its endpoints. -/
theorem flank_incident {e : UnitEdge} {p q : Point} (h : e.Traverses p q) :
    (CellIncident p e.flankLo ∧ CellIncident p e.flankHi) ∧
      (CellIncident q e.flankLo ∧ CellIncident q e.flankHi) := by
  cases e with
  | horizontal b =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (simp [CellIncident, UnitEdge.flankLo, UnitEdge.flankHi, UnitEdge.base, UnitEdge.tip]) <;>
      omega
  | vertical b =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (simp [CellIncident, UnitEdge.flankLo, UnitEdge.flankHi, UnitEdge.base, UnitEdge.tip]) <;>
      omega

/-- A cut edge only joins cut points. -/
theorem onCut_of_cutEdge {e : UnitEdge} {p q : Point} (h : e.Traverses p q)
    (hc : κ.isCutEdge e) : κ.OnCut p ∧ κ.OnCut q := by
  have := κ.cutEdge_endpoints hc
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact this
  · exact ⟨this.2, this.1⟩

/-- Off-cut endpoint: the flank cells of a non-cut-edge step carry that endpoint's parity. -/
theorem flank_parity_of_offcut {e : UnitEdge} {p q : Point} (h : e.Traverses p q)
    (hq : ¬κ.OnCut q) :
    κ.sideParity e.flankLo = κ.pointParity q ∧ κ.sideParity e.flankHi = κ.pointParity q ∧
      ¬κ.isCutEdge e := by
  have hi := (flank_incident h).2
  exact ⟨κ.cells_at_offcut hq hi.1, κ.cells_at_offcut hq hi.2,
    fun hc => hq (κ.onCut_of_cutEdge h hc).2⟩

/-- **G1.11 / G1.16′ (definition).** A unit edge is `κ`-right if it is a cut edge or both its
flanking cells are `κ`-right. -/
def RightEdge (e : UnitEdge) : Prop :=
  κ.isCutEdge e ∨ (κ.RightCell e.flankLo ∧ κ.RightCell e.flankHi)

/-- **G1.16′ (definition, mirror).** A unit edge is `κ`-left if it is a cut edge or both its
flanking cells are `κ`-left. -/
def LeftEdge (e : UnitEdge) : Prop :=
  κ.isCutEdge e ∨ (κ.LeftCell e.flankLo ∧ κ.LeftCell e.flankHi)

/-- **G1.11 (definition).** `σ` lies in the closed right side of `κ`: every `σ`-cut edge is a
`κ`-cut edge or has both flanking cells `κ`-right. -/
def CurveInClosedRight (σ : TwoEndedCut) : Prop := ∀ e : UnitEdge, σ.isCutEdge e → κ.RightEdge e

theorem dualAdj_edge {a b : Cell} (h : κ.DualAdj a b) :
    ∃ e : UnitEdge, ¬κ.isCutEdge e ∧
      ((a = e.flankLo ∧ b = e.flankHi) ∨ (a = e.flankHi ∧ b = e.flankLo)) := by
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := b
  rcases h with ⟨hb, hn⟩ | ⟨ha, hn⟩ | ⟨hb, hn⟩ | ⟨ha, hn⟩
  · refine ⟨Cell.eastEdge (x, y), hn, Or.inl ⟨?_, ?_⟩⟩
    · simp [Cell.eastEdge, UnitEdge.flankLo]
    · simpa [Cell.eastEdge, UnitEdge.flankHi, Cell.east] using hb
  · refine ⟨Cell.eastEdge (x', y'), hn, Or.inr ⟨?_, ?_⟩⟩
    · simpa [Cell.eastEdge, UnitEdge.flankHi, Cell.east] using ha
    · simp [Cell.eastEdge, UnitEdge.flankLo]
  · refine ⟨Cell.northEdge (x, y), hn, Or.inl ⟨?_, ?_⟩⟩
    · simp [Cell.northEdge, UnitEdge.flankLo]
    · simpa [Cell.northEdge, UnitEdge.flankHi, Cell.north] using hb
  · refine ⟨Cell.northEdge (x', y'), hn, Or.inr ⟨?_, ?_⟩⟩
    · simpa [Cell.northEdge, UnitEdge.flankHi, Cell.north] using ha
    · simp [Cell.northEdge, UnitEdge.flankLo]

theorem zmod2_not_self_add_one (a : ZMod 2) : a ≠ a + 1 := by revert a; decide
theorem zmod2_eq_of_ne_add_one (a b : ZMod 2) (h : a ≠ b + 1) : a = b := by revert a b; decide

theorem nest_step (σ : TwoEndedCut) (hc : κ.CurveInClosedRight σ) {a b : Cell}
    (hab : κ.DualAdj a b) (ha : κ.LeftCell a) : σ.sideParity a = σ.sideParity b := by
  obtain ⟨e, hne, hfl⟩ := κ.dualAdj_edge hab
  have hpar := κ.flank_parity_eq_of_not e hne
  have hs : ¬σ.isCutEdge e := by
    intro hs
    rcases hc e hs with hk | ⟨hr1, hr2⟩
    · exact hne hk
    · rcases hfl with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [h1] at ha
        exact zmod2_not_self_add_one _ (ha.symm.trans hr1)
      · rw [h1] at ha
        exact zmod2_not_self_add_one _ (ha.symm.trans hr2)
  have := σ.flank_parity_eq_of_not e hs
  rcases hfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact this.symm
  · rw [h1, h2]; exact this

theorem nest_cell (σ : TwoEndedCut) (hmix : κ.d0 ≠ κ.d1) (hc : κ.CurveInClosedRight σ)
    (w : Cell) (hwk : κ.LeftCell w) (hws : σ.LeftCell w) (c : Cell) (hck : κ.LeftCell c) :
    σ.LeftCell c := by
  have hreach : κ.DualReach c w := ((κ.g1_10 hmix).1 c w).mp (hck.trans hwk.symm)
  have key : ∀ b, κ.DualReach c b → σ.sideParity c = σ.sideParity b := by
    intro b hb
    induction hb with
    | refl => rfl
    | @tail b' b hcb' hbb ih =>
      have hp : κ.LeftCell b' := by
        unfold LeftCell; rw [← DualReach.parity (κ := κ) hcb']; exact hck
      rw [ih]; exact κ.nest_step σ hc hbb hp
  unfold LeftCell
  rw [key w hreach]
  exact hws

theorem sigma_closedRight (σ : TwoEndedCut) (hc : κ.CurveInClosedRight σ) {p : Point}
    (hp : σ.OnCut p) : κ.ClosedRight p := by
  obtain ⟨j, rfl⟩ := hp
  obtain ⟨e, he⟩ := UnitEdge.exists_traverses (σ.cutPt_unitStep j)
  rcases hc e ⟨j, he⟩ with hk | ⟨hr1, hr2⟩
  · exact Or.inl (κ.onCut_of_cutEdge he hk).1
  · by_cases hon : κ.OnCut (σ.cutPt j)
    · exact Or.inl hon
    · right
      refine ⟨hon, ?_⟩
      have hi := (flank_incident he).1
      rw [← κ.cells_at_offcut hon hi.1]
      exact hr1

theorem strictLeft_not_sigma (σ : TwoEndedCut) (hc : κ.CurveInClosedRight σ) {p : Point}
    (hp : κ.StrictLeft p) : ¬σ.OnCut p := by
  intro hs
  rcases κ.sigma_closedRight σ hc hs with h | h
  · exact hp.1 h
  · exact zmod2_not_self_add_one _ (hp.2.symm.trans h.2)

/-- **G1.11 (nesting, mixed tails).** If `σ` lies in the closed right side of `κ` and `w` is a
cell that is left for both cuts, then `κ`-left cells are `σ`-left, and consequently
`StrictLeft κ ⊆ StrictLeft σ`, `ClosedRight σ ⊆ ClosedRight κ`, `StrictRight σ ⊆
StrictRight κ`, and a `κ`-cut point that is not on the `σ`-cut is strictly left of `σ`. -/
theorem g1_11 (σ : TwoEndedCut) (hmix : κ.d0 ≠ κ.d1) (_hmixσ : σ.d0 ≠ σ.d1)
    (hc : κ.CurveInClosedRight σ) (w : Cell) (hwk : κ.LeftCell w) (hws : σ.LeftCell w) :
    (∀ c, κ.LeftCell c → σ.LeftCell c) ∧
    (∀ p, κ.StrictLeft p → σ.StrictLeft p) ∧
    (∀ p, σ.ClosedRight p → κ.ClosedRight p) ∧
    (∀ p, σ.StrictRight p → κ.StrictRight p) ∧
    (∀ p, κ.OnCut p → ¬σ.OnCut p → σ.StrictLeft p) := by
  have hcell := κ.nest_cell σ hmix hc w hwk hws
  have hsl : ∀ p, κ.StrictLeft p → σ.StrictLeft p := fun p hp =>
    ⟨κ.strictLeft_not_sigma σ hc hp, hcell p hp.2⟩
  have hon : ∀ p, κ.OnCut p → ¬σ.OnCut p → σ.StrictLeft p := by
    intro p hp hnp
    obtain ⟨c, hinc, hcl⟩ := (κ.g1_8.2 p hp).1
    refine ⟨hnp, ?_⟩
    rw [← σ.cells_at_offcut hnp hinc]
    exact hcell c hcl
  have hcr : ∀ p, σ.ClosedRight p → κ.ClosedRight p := by
    intro p hp
    rcases hp with hp | hp
    · exact κ.sigma_closedRight σ hc hp
    · by_contra hno
      have hnk : ¬κ.OnCut p := fun h => hno (Or.inl h)
      have hpp : κ.pointParity p = κ.leftValue := by
        apply zmod2_eq_of_ne_add_one
        intro h
        exact hno (Or.inr ⟨hnk, h⟩)
      have := hsl p ⟨hnk, hpp⟩
      exact zmod2_not_self_add_one _ (this.2.symm.trans hp.2)
  refine ⟨hcell, hsl, hcr, ?_, hon⟩
  intro p hp
  have h1 := hcr p (Or.inr hp)
  rcases h1 with h1 | h1
  · exfalso
    have := hon p h1 hp.1
    exact zmod2_not_self_add_one _ (this.2.symm.trans hp.2)
  · exact h1

end TwoEndedCut

end Planar
end Geometry
end Tile
