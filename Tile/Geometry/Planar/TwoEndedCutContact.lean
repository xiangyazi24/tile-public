/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Planar.TwoEndedCutSides
import Tile.Geometry.Planar.Turn
import Tile.Geometry.Planar.Visibility

/-!
# Contact and turn adapters of a two-ended cut (MRW20 group B3)

Rows G1.9, G1.12, G1.13, G1.14, G1.16′ and G1.17 of PLAN v10 §5.11.3 (B3): the germ adapter,
the common-arc agreement, first contact, final entry, first departure, and the geometric turn
order theorem (with the `outgoingTurnOrder` form of `Geometry/Planar/Turn`).  `TurnBeats` is
downstream and is not mentioned here.
-/

namespace Tile
namespace Geometry
namespace Planar

namespace TwoEndedCut
variable (κ : TwoEndedCut)

theorem zmod2_ne_iff (a ℓ : ZMod 2) : a ≠ ℓ ↔ a = ℓ + 1 := by revert a ℓ; decide

/-- **G1.9 (germ adapter).** Let `p` be a cut point and `q` an off-cut neighbour.  Either flank
`c` (the left or the right cell of `p → q`) decides the strict side of `q`: `q` is strictly left
iff `πκ c = λκ`, and strictly right iff `πκ c = λκ + 1`. -/
theorem g1_9 {p q : Point} (_hp : κ.OnCut p) (hpq : UnitStep p q) (hq : ¬κ.OnCut q)
    (c : Cell) (hc : c = leftCell p q ∨ c = rightCell p q) :
    (κ.StrictLeft q ↔ κ.sideParity c = κ.leftValue) ∧
      (κ.StrictRight q ↔ κ.sideParity c = κ.leftValue + 1) := by
  have hinc : CellIncident q c := by
    have h1 := leftCell_incident hpq.symm
    have e1 : leftCell p q = rightCell q p := (leftCell_swap hpq.symm)
    have e2 : rightCell p q = leftCell q p := (leftCell_swap hpq).symm
    rcases hc with rfl | rfl
    · rw [e1]; exact h1.2
    · rw [e2]; exact h1.1
  have := κ.cells_at_offcut hq hinc
  rw [this]
  exact ⟨⟨fun h => h.2, fun h => ⟨hq, h⟩⟩, ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩⟩

/-! ### G1.13 first contact, G1.14 final entry -/

/-- **G1.13 (first contact).** A finite unit-step walk `β₀,…,βₙ` (`n ≥ 1`) with `βₙ` not strictly
right and `β₁` strictly right meets the cut at a least `t ≥ 1`, and `β₁,…,β_{t-1}` are strictly
right.  (The hypotheses `OnCut β₀` and "first edge non-cut" are the setting of the row; the proof
does not need them.) -/
theorem g1_13 (β : ℕ → Point) (n : ℕ) (hn : 1 ≤ n) (hstep : ∀ i < n, UnitStep (β i) (β (i + 1)))
    (_h0 : κ.OnCut (β 0))
    (_hfirst : ∀ e : UnitEdge, e.Traverses (β 0) (β 1) → ¬κ.isCutEdge e)
    (h1 : κ.StrictRight (β 1)) (hn' : ¬κ.StrictRight (β n)) :
    ∃ t, 1 ≤ t ∧ t ≤ n ∧ κ.OnCut (β t) ∧ (∀ i, 1 ≤ i → i < t → ¬κ.OnCut (β i)) ∧
      (∀ i, 1 ≤ i → i < t → κ.StrictRight (β i)) := by
  classical
  have hex : ∃ t, 1 ≤ t ∧ t ≤ n ∧ κ.OnCut (β t) := by
    by_contra hno
    have hoff : ∀ i, i ≤ n - 1 → ¬κ.OnCut (β (1 + i)) := fun i hi hc =>
        hno ⟨1 + i, by omega, by omega, hc⟩
    have hw := κ.pointParity_walk (fun i => β (1 + i)) (n - 1) (fun i hi => by
      have := hstep (1 + i) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm] using this) hoff (n - 1) le_rfl
    simp only [show 1 + (n - 1) = n by omega, Nat.add_zero] at hw
    apply hn'
    exact ⟨hoff (n - 1) le_rfl |> fun h => by simpa [show 1 + (n - 1) = n by omega] using h,
      by rw [hw]; exact h1.2⟩
  let t := Nat.find hex
  obtain ⟨ht1, htn, htc⟩ := Nat.find_spec hex
  have hmin : ∀ i, 1 ≤ i → i < t → ¬κ.OnCut (β i) := by
    intro i hi1 hit hc
    exact Nat.find_min hex hit ⟨hi1, by omega, hc⟩
  refine ⟨t, ht1, htn, htc, hmin, ?_⟩
  intro i hi1 hit
  have hw := κ.pointParity_walk (fun j => β (1 + j)) (i - 1) (fun j hj => by
      have := hstep (1 + j) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm] using this)
    (fun j hj => hmin (1 + j) (by omega) (by omega)) (i - 1) le_rfl
  simp only [show 1 + (i - 1) = i by omega, Nat.add_zero] at hw
  exact ⟨hmin i hi1 hit, by rw [hw]; exact h1.2⟩

/-- **G1.14 (final entry).** A finite unit-step walk that starts on the cut and ends strictly left
has a last cut vertex `τ < n`; every later vertex is strictly left, and the edge `β_τ β_{τ+1}` is
not a cut edge. -/
theorem g1_14 (β : ℕ → Point) (n : ℕ) (hstep : ∀ i < n, UnitStep (β i) (β (i + 1)))
    (h0 : κ.OnCut (β 0)) (hn : κ.StrictLeft (β n)) :
    ∃ τ, τ < n ∧ κ.OnCut (β τ) ∧ (∀ i, i ≤ n → κ.OnCut (β i) → i ≤ τ) ∧
      (∀ j, τ < j → j ≤ n → κ.StrictLeft (β j)) ∧
      (∀ e : UnitEdge, e.Traverses (β τ) (β (τ + 1)) → ¬κ.isCutEdge e) := by
  classical
  have hex : ∃ i, i ≤ n ∧ κ.OnCut (β i) := ⟨0, Nat.zero_le _, h0⟩
  -- the greatest index: apply `Nat.findGreatest`
  let τ := Nat.findGreatest (fun i => κ.OnCut (β i)) n
  have hτ : κ.OnCut (β τ) := by
    have := Nat.findGreatest_spec (P := fun i => κ.OnCut (β i)) (Nat.zero_le n) h0
    exact this
  have hτn : τ ≤ n := Nat.findGreatest_le n
  have hτlt : τ < n := by
    rcases Nat.lt_or_ge τ n with h | h
    · exact h
    · exfalso
      have : τ = n := le_antisymm hτn h
      rw [this] at hτ
      exact hn.1 hτ
  have hgreat : ∀ i, i ≤ n → κ.OnCut (β i) → i ≤ τ := fun i hi hc => Nat.le_findGreatest hi hc
  have hafter : ∀ j, τ < j → j ≤ n → ¬κ.OnCut (β j) := by
    intro j hj hjn hc
    have := hgreat j hjn hc
    omega
  refine ⟨τ, hτlt, hτ, hgreat, ?_, ?_⟩
  · intro j hj hjn
    have hw := κ.pointParity_walk (fun i => β (τ + 1 + i)) (n - (τ + 1)) (fun i hi => by
        have := hstep (τ + 1 + i) (by omega)
        simpa [Nat.add_assoc] using this)
      (fun i hi => hafter (τ + 1 + i) (by omega) (by omega))
    have hwn := hw (n - (τ + 1)) le_rfl
    have hwj := hw (j - (τ + 1)) (by omega)
    simp only [show τ + 1 + (n - (τ + 1)) = n by omega, Nat.add_zero] at hwn
    simp only [show τ + 1 + (j - (τ + 1)) = j by omega, Nat.add_zero] at hwj
    exact ⟨hafter j hj hjn, by rw [hwj, ← hwn]; exact hn.2⟩
  · intro e he hc
    have := (κ.onCut_of_cutEdge he hc).2
    exact hafter (τ + 1) (by omega) (by omega) this

/-! ### G1.16′ first departure -/

/-- A step is `ℓ`-labelled: it traverses a cut edge or an edge whose two flanks have side
parity `ℓ`. -/
def LabStep (ℓ : ZMod 2) (p q : Point) : Prop :=
  ∃ e : UnitEdge, e.Traverses p q ∧
    (κ.isCutEdge e ∨ (κ.sideParity e.flankLo = ℓ ∧ κ.sideParity e.flankHi = ℓ))

/-- **G1.16′ (definition).** The step `p → q` is `κ`-right if the edge it traverses is. -/
def RightStep (p q : Point) : Prop := ∃ e : UnitEdge, e.Traverses p q ∧ κ.RightEdge e

/-- **G1.16′ (definition, mirror).** The step `p → q` is `κ`-left if the edge it traverses is. -/
def LeftStep (p q : Point) : Prop := ∃ e : UnitEdge, e.Traverses p q ∧ κ.LeftEdge e

theorem first_departure (ℓ : ZMod 2) (β : ℕ → Point) (n : ℕ)
    (hstep : ∀ i < n, UnitStep (β i) (β (i + 1))) (h0 : κ.OnCut (β 0))
    (hbad : ∃ i, i < n ∧ ¬κ.LabStep ℓ (β i) (β (i + 1))) :
    ∃ s, s < n ∧ ¬κ.LabStep ℓ (β s) (β (s + 1)) ∧
      (∀ i, i < s → κ.LabStep ℓ (β i) (β (i + 1))) ∧ κ.OnCut (β s) ∧
      (∀ e : UnitEdge, e.Traverses (β s) (β (s + 1)) → ¬κ.isCutEdge e ∧
        κ.sideParity e.flankLo = ℓ + 1 ∧ κ.sideParity e.flankHi = ℓ + 1) ∧
      (∀ i, i ≤ s → κ.OnCut (β i) ∨ (¬κ.OnCut (β i) ∧ κ.pointParity (β i) = ℓ)) ∧
      (¬κ.OnCut (β (s + 1)) → κ.pointParity (β (s + 1)) = ℓ + 1) := by
  classical
  obtain ⟨hsn, hsbad⟩ := Nat.find_spec hbad
  set s := Nat.find hbad with hs
  have hearly : ∀ i, i < s → κ.LabStep ℓ (β i) (β (i + 1)) := by
    intro i hi
    by_contra hc
    exact Nat.find_min hbad hi ⟨by omega, hc⟩
  have hclosed : ∀ i, i ≤ s →
      κ.OnCut (β i) ∨ (¬κ.OnCut (β i) ∧ κ.pointParity (β i) = ℓ) := by
    intro i hi
    cases i with
    | zero => exact Or.inl h0
    | succ j =>
      by_cases hc : κ.OnCut (β (j + 1))
      · exact Or.inl hc
      · right
        refine ⟨hc, ?_⟩
        obtain ⟨e, he, hl⟩ := hearly j (by omega)
        obtain ⟨f1, f2, f3⟩ := κ.flank_parity_of_offcut he hc
        rcases hl with hl | ⟨hl1, hl2⟩
        · exact absurd hl f3
        · rw [← f1]; exact hl1
  have hson : κ.OnCut (β s) := by
    by_contra hc
    have hpp : κ.pointParity (β s) = ℓ := by
      rcases hclosed s le_rfl with h | h
      · exact absurd h hc
      · exact h.2
    apply hsbad
    obtain ⟨e, he⟩ := UnitEdge.exists_traverses (hstep s hsn)
    obtain ⟨f1, f2, f3⟩ := κ.flank_parity_of_offcut ((UnitEdge.traverses_comm _ _ _).mp he) hc
    exact ⟨e, he, Or.inr ⟨f1.trans hpp, f2.trans hpp⟩⟩
  have hbadprops : ∀ e : UnitEdge, e.Traverses (β s) (β (s + 1)) → ¬κ.isCutEdge e ∧
      κ.sideParity e.flankLo = ℓ + 1 ∧ κ.sideParity e.flankHi = ℓ + 1 := by
    intro e he
    have hnb : ¬(κ.isCutEdge e ∨ (κ.sideParity e.flankLo = ℓ ∧ κ.sideParity e.flankHi = ℓ)) :=
      fun h => hsbad ⟨e, he, h⟩
    have hnc : ¬κ.isCutEdge e := fun hc => hnb (Or.inl hc)
    have heq := κ.flank_parity_eq_of_not e hnc
    have hne : κ.sideParity e.flankLo ≠ ℓ := fun h => hnb (Or.inr ⟨h, heq.trans h⟩)
    have := (zmod2_ne_iff _ _).mp hne
    exact ⟨hnc, this, heq.trans this⟩
  refine ⟨s, hsn, hsbad, hearly, hson, hbadprops, hclosed, ?_⟩
  intro hq
  obtain ⟨e, he⟩ := UnitEdge.exists_traverses (hstep s hsn)
  obtain ⟨f1, f2, f3⟩ := κ.flank_parity_of_offcut he hq
  obtain ⟨-, g2, -⟩ := hbadprops e he
  rw [← f1]; exact g2

/-- **G1.16′ (first departure).** A finite unit-step walk that starts on the cut and has a step
which is not `κ`-right has a least such step `s`; `βₛ` is on the cut, that step is a non-cut
step with both flanks `κ`-left, every earlier step is `κ`-right, every `βᵢ` with `i ≤ s` is
`ClosedRight`, and an off-cut endpoint `β_{s+1}` is `StrictLeft`. -/
theorem g1_16' (β : ℕ → Point) (n : ℕ) (hstep : ∀ i < n, UnitStep (β i) (β (i + 1)))
    (h0 : κ.OnCut (β 0)) (hbad : ∃ i, i < n ∧ ¬κ.RightStep (β i) (β (i + 1))) :
    ∃ s, s < n ∧ ¬κ.RightStep (β s) (β (s + 1)) ∧
      (∀ i, i < s → κ.RightStep (β i) (β (i + 1))) ∧ κ.OnCut (β s) ∧
      (∀ e : UnitEdge, e.Traverses (β s) (β (s + 1)) → ¬κ.isCutEdge e ∧
        κ.LeftCell e.flankLo ∧ κ.LeftCell e.flankHi) ∧
      (∀ i, i ≤ s → κ.ClosedRight (β i)) ∧
      (¬κ.OnCut (β (s + 1)) → κ.StrictLeft (β (s + 1))) := by
  obtain ⟨s, hsn, hsb, hearly, hon, hprops, hcl, hend⟩ :=
    κ.first_departure (κ.leftValue + 1) β n hstep h0 hbad
  refine ⟨s, hsn, hsb, hearly, hon, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, b, c⟩ := hprops e he
    refine ⟨a, ?_, ?_⟩ <;> unfold LeftCell
    · rw [b, zmod2_add_one_add_one]
    · rw [c, zmod2_add_one_add_one]
  · intro i hi
    rcases hcl i hi with h | h
    · exact Or.inl h
    · exact Or.inr h
  · intro hq
    exact ⟨hq, by rw [hend hq, zmod2_add_one_add_one]⟩

/-- **G1.16′ (mirror).** The same with left and right interchanged: a walk from the cut with a
step which is not `κ`-left has a least such step `s`; it leaves the cut at `βₛ` along a non-cut
edge with both flanks `κ`-right, all earlier steps are `κ`-left, all `βᵢ` (`i ≤ s`) are
`ClosedLeft`, and an off-cut endpoint `β_{s+1}` is `StrictRight`. -/
theorem g1_16'_mirror (β : ℕ → Point) (n : ℕ)
    (hstep : ∀ i < n, UnitStep (β i) (β (i + 1))) (h0 : κ.OnCut (β 0))
    (hbad : ∃ i, i < n ∧ ¬κ.LeftStep (β i) (β (i + 1))) :
    ∃ s, s < n ∧ ¬κ.LeftStep (β s) (β (s + 1)) ∧
      (∀ i, i < s → κ.LeftStep (β i) (β (i + 1))) ∧ κ.OnCut (β s) ∧
      (∀ e : UnitEdge, e.Traverses (β s) (β (s + 1)) → ¬κ.isCutEdge e ∧
        κ.RightCell e.flankLo ∧ κ.RightCell e.flankHi) ∧
      (∀ i, i ≤ s → κ.ClosedLeft (β i)) ∧
      (¬κ.OnCut (β (s + 1)) → κ.StrictRight (β (s + 1))) :=
  by
  obtain ⟨s, hsn, hsb, hearly, hon, hprops, hcl, hend⟩ :=
    κ.first_departure κ.leftValue β n hstep h0 hbad
  refine ⟨s, hsn, hsb, hearly, hon, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, b, c⟩ := hprops e he
    exact ⟨a, b, c⟩
  · intro i hi
    rcases hcl i hi with h | h
    · exact Or.inl h
    · exact Or.inr h
  · intro hq
    exact ⟨hq, hend hq⟩

end TwoEndedCut

/-! ### Sectors at a lattice point (definitions in `TwoEndedCutSides`) -/

theorem zmod2_sum_ne (a b : ZMod 2) (h : a ≠ b) : a + b = 1 := by revert a b; decide
theorem zmod2_sum_eq (a b : ZMod 2) (h : a = b) : a + b = 0 := by revert a b; decide
theorem zmod2_swap (a b c d : ZMod 2) (h : a + b = c + d) : a + c = b + d := by
  revert a b c d; decide

namespace TwoEndedCut
variable (κ : TwoEndedCut)

theorem flank_sum (e : UnitEdge) :
    κ.sideParity e.flankHi + κ.sideParity e.flankLo = ind (κ.isCutEdge e) := by
  by_cases hc : κ.isCutEdge e
  · have h1 : ind (κ.isCutEdge e) = 1 := by unfold ind; rw [if_pos hc]
    rw [h1]
    exact zmod2_sum_ne _ _ ((κ.flank_parity_ne_iff e).mpr hc)
  · have h1 : ind (κ.isCutEdge e) = 0 := ind_false _ hc
    rw [h1]
    exact zmod2_sum_eq _ _ (κ.flank_parity_eq_of_not e hc)

/-- Across the edge leaving `p` in direction `d`, the sector of `d` and the next sector clockwise
are the two flanks. -/
theorem sector_sum (p : Point) (d : Direction 2) :
    ∃ e : UnitEdge, e.Traverses p (p + stepVector d) ∧
      κ.sideParity (sectorCell p d) + κ.sideParity (sectorCell p (turnRight d)) =
        ind (κ.isCutEdge e) := by
  obtain ⟨a, b⟩ := p
  rcases direction_cases d with rfl | rfl | rfl | rfl
  · refine ⟨.horizontal (a, b), ?_, ?_⟩
    · rw [stepVector_east]
      left
      simp [UnitEdge.base, UnitEdge.tip]
    · rw [turnRight_east, sectorCell_east, sectorCell_south]
      have := κ.flank_sum (.horizontal (a, b))
      simpa only [UnitEdge.flankHi, UnitEdge.flankLo] using this
  · refine ⟨.horizontal (a - 1, b), ?_, ?_⟩
    · rw [stepVector_west]
      right
      simp [UnitEdge.base, UnitEdge.tip, sub_eq_add_neg]
    · rw [turnRight_west, sectorCell_west, sectorCell_north]
      have := κ.flank_sum (.horizontal (a - 1, b))
      simp only [UnitEdge.flankHi, UnitEdge.flankLo] at this
      rw [add_comm]; exact this
  · refine ⟨.vertical (a, b), ?_, ?_⟩
    · rw [stepVector_north]
      left
      simp [UnitEdge.base, UnitEdge.tip]
    · rw [turnRight_north, sectorCell_north, sectorCell_east]
      have := κ.flank_sum (.vertical (a, b))
      simp only [UnitEdge.flankHi, UnitEdge.flankLo] at this
      rw [add_comm]; exact this
  · refine ⟨.vertical (a, b - 1), ?_, ?_⟩
    · rw [stepVector_south]
      right
      simp [UnitEdge.base, UnitEdge.tip, sub_eq_add_neg]
    · rw [turnRight_south, sectorCell_south, sectorCell_west]
      have := κ.flank_sum (.vertical (a, b - 1))
      simp only [UnitEdge.flankHi, UnitEdge.flankLo] at this
      exact this

/-- The sector parities around a cut point `cutPt k`: adjacent sectors differ exactly across the
incoming and outgoing cut edges. -/
theorem star_sectors {k : ℤ} {p : Point} (hk : κ.cutPt k = p) (d : Direction 2) :
    κ.sideParity (sectorCell p d) + κ.sideParity (sectorCell p (turnRight d)) =
      ind (p + stepVector d = κ.cutPt (k - 1) ∨ p + stepVector d = κ.cutPt (k + 1)) := by
  obtain ⟨e, he, h⟩ := κ.sector_sum p d
  rw [h]
  exact ind_congr (κ.isCutEdge_at_iff hk he)

end TwoEndedCut

theorem exists_sector {p : Point} {c : Cell} (hc : CellIncident p c) : ∃ d, sectorCell p d = c := by
  obtain ⟨a, b⟩ := p
  obtain ⟨x, y⟩ := c
  obtain ⟨h1, h2⟩ := hc
  simp only at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact ⟨east, sectorCell_east _ _⟩
  · exact ⟨south, sectorCell_south _ _⟩
  · exact ⟨north, sectorCell_north _ _⟩
  · exact ⟨west, sectorCell_west _ _⟩

theorem zmod2_cycle (s t : Direction 2 → ZMod 2)
    (h : ∀ d, s d + s (turnRight d) = t d + t (turnRight d)) (d d' : Direction 2) :
    s d + s d' = t d + t d' := by
  have hD : ∀ d, s d + t d = s (turnRight d) + t (turnRight d) := fun d =>
    zmod2_swap _ _ _ _ (h d)
  have hE : ∀ d, s d + t d = s east + t east := by
    intro d
    rcases direction_cases d with rfl | rfl | rfl | rfl
    · rfl
    · have h1 := hD east; have h2 := hD south
      rw [turnRight_east] at h1; rw [turnRight_south] at h2
      exact h2.symm.trans h1.symm
    · have h1 := hD east; have h2 := hD south; have h3 := hD west
      rw [turnRight_east] at h1; rw [turnRight_south] at h2; rw [turnRight_west] at h3
      exact h3.symm.trans (h2.symm.trans h1.symm)
    · have h1 := hD east
      rw [turnRight_east] at h1
      exact h1.symm
  have := zmod2_swap _ _ _ _ ((hE d).trans (hE d').symm)
  exact this

theorem zmod2_iff_left (x a y b : ZMod 2) (h : x + a = y + b) : (x = a ↔ y = b) := by
  revert x a y b; decide
theorem zmod2_iff_right (x a y b : ZMod 2) (h : x + a = y + b) : (x = a + 1 ↔ y = b + 1) := by
  revert x a y b; decide

namespace TwoEndedCut
variable (κ : TwoEndedCut)

theorem IsCutStep.unitStep {κ : TwoEndedCut} {p q : Point} (h : κ.IsCutStep p q) :
    UnitStep p q := by
  obtain ⟨k, rfl, rfl⟩ := h
  exact κ.cutPt_unitStep k

theorem onCut_of_step_right {u p : Point} (h : κ.IsCutStep u p) : κ.OnCut p := by
  obtain ⟨k, -, h⟩ := h
  exact ⟨k + 1, h⟩

theorem leftCell_in_incident {u p : Point} (h : UnitStep u p) : CellIncident p (leftCell u p) := by
  rw [leftCell_swap h.symm]
  exact (leftCell_incident h.symm).2

/-- Two cuts sharing the incoming and outgoing steps at `p` have the same sector pattern at `p`,
up to the calibrations. -/
theorem common_arc (σ : TwoEndedCut) {u p v : Point} (h1 : κ.IsCutStep u p)
    (h2 : κ.IsCutStep p v) (h3 : σ.IsCutStep u p) (h4 : σ.IsCutStep p v) (c : Cell)
    (hc : CellIncident p c) :
    κ.sideParity c + κ.leftValue = σ.sideParity c + σ.leftValue := by
  obtain ⟨kk, a1, a2, a3⟩ := κ.star_of_steps h1 h2
  obtain ⟨ks, b1, b2, b3⟩ := σ.star_of_steps h3 h4
  have hs : ∀ d, κ.sideParity (sectorCell p d) + κ.sideParity (sectorCell p (turnRight d)) =
      σ.sideParity (sectorCell p d) + σ.sideParity (sectorCell p (turnRight d)) := by
    intro d
    rw [κ.star_sectors a2, σ.star_sectors b2, a1, a3, b1, b3]
  obtain ⟨dc, hdc⟩ := exists_sector hc
  obtain ⟨dL, hdL⟩ := exists_sector (leftCell_in_incident h1.unitStep)
  have := zmod2_cycle (fun d => κ.sideParity (sectorCell p d))
    (fun d => σ.sideParity (sectorCell p d)) hs dc dL
  simp only [hdc, hdL] at this
  have e1 := (κ.g1_8.1 u p h1).1
  have e2 := (σ.g1_8.1 u p h3).1
  rw [e1, e2] at this
  exact this

/-- **G1.12 (common arc agreement).** If `u → p` and `p → v` are oriented cut steps of both `κ` and
`σ`, then at `p`: every incident cell has the same label for `κ` and `σ`; the strict-side labels
agree for neighbours off both cuts; and both flanks of every non-cut incident edge have the same
labels. -/
theorem g1_12 (σ : TwoEndedCut) {u p v : Point} (h1 : κ.IsCutStep u p) (h2 : κ.IsCutStep p v)
    (h3 : σ.IsCutStep u p) (h4 : σ.IsCutStep p v) :
    (∀ c, CellIncident p c → (κ.LeftCell c ↔ σ.LeftCell c) ∧ (κ.RightCell c ↔ σ.RightCell c)) ∧
    (∀ q, UnitStep p q → ¬κ.OnCut q → ¬σ.OnCut q →
      (κ.StrictLeft q ↔ σ.StrictLeft q) ∧ (κ.StrictRight q ↔ σ.StrictRight q)) ∧
    (∀ e : UnitEdge, (e.base = p ∨ e.tip = p) → ¬κ.isCutEdge e → ¬σ.isCutEdge e →
      ((κ.LeftCell e.flankLo ↔ σ.LeftCell e.flankLo) ∧ (κ.RightCell e.flankLo ↔
          σ.RightCell e.flankLo)) ∧
      ((κ.LeftCell e.flankHi ↔ σ.LeftCell e.flankHi) ∧ (κ.RightCell e.flankHi ↔
          σ.RightCell e.flankHi))) := by
  have hcell : ∀ c, CellIncident p c →
      (κ.LeftCell c ↔ σ.LeftCell c) ∧ (κ.RightCell c ↔ σ.RightCell c) := fun c hc =>
    ⟨zmod2_iff_left _ _ _ _ (κ.common_arc σ h1 h2 h3 h4 c hc),
      zmod2_iff_right _ _ _ _ (κ.common_arc σ h1 h2 h3 h4 c hc)⟩
  refine ⟨hcell, ?_, ?_⟩
  · intro q hpq hq1 hq2
    have hc := (leftCell_incident hpq).1
    have g1 := κ.g1_9 (κ.onCut_of_step_right h1) hpq hq1 _ (Or.inl rfl)
    have g2 := σ.g1_9 (σ.onCut_of_step_right h3) hpq hq2 _ (Or.inl rfl)
    obtain ⟨l, r⟩ := hcell _ hc
    exact ⟨g1.1.trans (l.trans g2.1.symm), g1.2.trans (r.trans g2.2.symm)⟩
  · intro e he _ _
    have hT : ∃ q, e.Traverses p q := by
      rcases he with he | he
      · exact ⟨e.tip, Or.inl ⟨he.symm, rfl⟩⟩
      · exact ⟨e.base, Or.inr ⟨he.symm, rfl⟩⟩
    obtain ⟨q, hq⟩ := hT
    have hi := (flank_incident hq).1
    exact ⟨hcell _ hi.1, hcell _ hi.2⟩

end TwoEndedCut

/-! ### G1.17 turn order -/

/-- The pure combinatorics of G1.17: sector parities around a point with one incoming and one
outgoing cut edge. -/
theorem comb17 (s : Direction 2 → ZMod 2) (h o e : Direction 2)
    (hs : ∀ d, s d + s (turnRight d) = ind (d = h.opposite ∨ d = o))
    (hoh : o ≠ h.opposite) (heh : e ≠ h.opposite) (heo : e ≠ o) :
    (s e = s o + 1 ↔ signedOutgoingOrder .positive h o e) ∧
      (s e = s o ↔ signedOutgoingOrder .positive h e o) := by
  have e1 := hs east
  have e2 := hs west
  have e3 := hs north
  have e4 := hs south
  rw [turnRight_east] at e1
  rw [turnRight_west] at e2
  rw [turnRight_north] at e3
  rw [turnRight_south] at e4
  clear hs
  rcases direction_cases h with rfl | rfl | rfl | rfl <;>
    rcases direction_cases o with rfl | rfl | rfl | rfl <;>
    rcases direction_cases e with rfl | rfl | rfl | rfl <;>
    (revert e1 e2 e3 e4 hoh heh heo
     generalize s east = x1
     generalize s west = x2
     generalize s north = x3
     generalize s south = x4
     revert x1 x2 x3 x4
     decide)

namespace TwoEndedCut
variable (κ : TwoEndedCut)

/-- **G1.17 (geometric turn order).** At a cut point `p` entered with heading `h` (`p = u + v(h)`)
and left with heading `o` (`v = p + v(o)`), an off-cut neighbour `q = p + v(e)` is strictly right
iff `o` precedes `e` in the clockwise signed outgoing order, and strictly left iff `e` precedes
`o`. -/
theorem g1_17 {u p v q : Point} {h o e : Direction 2} (h1 : κ.IsCutStep u p)
    (h2 : κ.IsCutStep p v) (hu : p = u + stepVector h) (hv : v = p + stepVector o)
    (hq : q = p + stepVector e) (hoff : ¬κ.OnCut q) :
    (κ.StrictRight q ↔ signedOutgoingOrder .positive h o e) ∧
      (κ.StrictLeft q ↔ signedOutgoingOrder .positive h e o) := by
  obtain ⟨k, a1, a2, a3⟩ := κ.star_of_steps h1 h2
  have hpu : u = p + stepVector h.opposite := by
    rw [stepVector_opposite, hu]; exact (add_neg_cancel_right _ _).symm
  have hiff : ∀ d, (p + stepVector d = u ∨ p + stepVector d = v) ↔ (d = h.opposite ∨ d = o) := by
    intro d
    constructor
    · rintro (h' | h')
      · left
        have : p + stepVector d = p + stepVector h.opposite := h'.trans hpu
        exact stepVector_injective (add_left_cancel this)
      · right
        have : p + stepVector d = p + stepVector o := h'.trans hv
        exact stepVector_injective (add_left_cancel this)
    · rintro (rfl | rfl)
      · left; exact hpu.symm
      · right; exact hv.symm
  have hs : ∀ d, κ.sideParity (sectorCell p d) + κ.sideParity (sectorCell p (turnRight d)) =
      ind (d = h.opposite ∨ d = o) := by
    intro d
    have := κ.star_sectors a2 d
    rw [a1, a3] at this
    rw [this]
    exact ind_congr (hiff d)
  have hoh : o ≠ h.opposite := by
    intro ho
    have : κ.cutPt (k + 1) = κ.cutPt (k - 1) := by rw [a3, a1, hv, hpu, ho]
    have := κ.cutPt_injective this
    omega
  have heh : e ≠ h.opposite := by
    intro he'
    apply hoff
    refine ⟨k - 1, ?_⟩
    rw [a1, hq, he']
    exact hpu
  have heo : e ≠ o := by
    intro he'
    apply hoff
    refine ⟨k + 1, ?_⟩
    rw [a3, hq, he', hv]
  have hc := comb17 (fun d => κ.sideParity (sectorCell p d)) h o e hs hoh heh heo
  have hlo : κ.sideParity (sectorCell p o) = κ.leftValue := by
    show κ.sideParity (leftCell p (p + stepVector o)) = _
    rw [← hv]
    exact (κ.g1_8.1 p v h2).1
  have hpq : UnitStep p q := by rw [hq]; exact unitStep_add_stepVector p e
  have g9 := κ.g1_9 (κ.onCut_of_step_right h1) hpq hoff (sectorCell p e)
    (Or.inl (by rw [sectorCell, hq]))
  simp only [hlo] at hc
  exact ⟨g9.2.trans hc.1, g9.1.trans hc.2⟩

theorem ofPosition_translate (e : Direction 2) (p : Position 2) :
    Point.ofPosition (Position.translate e.step p) = Point.ofPosition p + stepVector e := by
  simp [Point.ofPosition, stepVector, Position.translate, add_comm]

/-- **G1.17 (positional / `outgoingTurnOrder` form).** For tile positions `u → x → y` forming
consecutive oriented cut steps (read at scale one), `x → z` an adjacent off-cut neighbour:
`z` is strictly right iff `outgoingTurnOrder .positive` ranks `y` before `z`, and strictly left
iff it ranks `z` before `y`. -/
theorem g1_17_positional {u x y z : Position 2} (hux : Adjacent u x) (hxy : Adjacent x y)
    (hxz : Adjacent x z) (h1 : κ.IsCutStep (Point.ofPosition u) (Point.ofPosition x))
    (h2 : κ.IsCutStep (Point.ofPosition x) (Point.ofPosition y))
    (hoff : ¬κ.OnCut (Point.ofPosition z)) :
    (κ.StrictRight (Point.ofPosition z) ↔ outgoingTurnOrder .positive hux hxy hxz) ∧
      (κ.StrictLeft (Point.ofPosition z) ↔ outgoingTurnOrder .positive hux hxz hxy) := by
  have hu := congrArg Point.ofPosition (incomingHeading_spec hux)
  have hv := congrArg Point.ofPosition (incomingHeading_spec hxy)
  have hz := congrArg Point.ofPosition (incomingHeading_spec hxz)
  rw [ofPosition_translate] at hu hv hz
  exact κ.g1_17 h1 h2 hu hv hz hoff

end TwoEndedCut

end Planar
end Geometry
end Tile
