/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.RealPlane.AppendixB
import Tile.Geometry.RealPlane.PrintedCurves
import Mathlib.Data.List.Nodup

/-!
# Appendix B closure for integral Definition 12 witnesses

Compiled 2026-11-10 (stage realplane, mw17-sync-check): 52 theorems, axioms
propext, Classical.choice, Quot.sound. The converse uses the existing pointToReal coordinate scale.
The finite-path consistency theorems recover the reference cut, the oriented common steps,
and the departing affine piece from their stated curve and path inputs.
Printed.E is used with its actual normalized clock. Printed.EUnit supplies
the unit-per-edge clock used in MRW20 Section 2.5.2.

No existing declaration is changed.
-/

namespace Tile.Geometry.RealPlane

open Set Planar
open Planar.TwoEndedCut.RealBridge

noncomputable section

/-! ## Integral Definition 12 witnesses -/

theorem appendixB_intCast_ne_half (z : ℤ) :
    (z : ℝ) ≠ 1 / 2 := by
  intro hz
  have hreal : (2 : ℝ) * (z : ℝ) = 1 := by
    rw [hz]
    norm_num
  have hint : (2 : ℤ) * z = 1 := by
    exact_mod_cast hreal
  omega

/-- An allowed half-step cannot connect two vertices of this integer grid. -/
theorem appendixBShortStep_pointToReal_iff
    {p q : Planar.Point} :
    AppendixBShortStep (pointToReal p) (pointToReal q) ↔
      Planar.UnitStep p q := by
  constructor
  · rintro ⟨ℓ, hℓ, hdir⟩
    rcases hℓ with rfl | rfl
    · rcases hdir with h | h | h | h
      all_goals
        have hx := congrArg Prod.fst h
        have hy := congrArg Prod.snd h
        simp only [pointToReal] at hx hy
      · exact Or.inl
          ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩
      · exact Or.inr (Or.inl
          ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩)
      · exact Or.inr (Or.inr (Or.inl
          ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩))
      · exact Or.inr (Or.inr (Or.inr
          ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩))
    · rcases hdir with h | h | h | h
      all_goals
        have hx := congrArg Prod.fst h
        have hy := congrArg Prod.snd h
        simp only [pointToReal] at hx hy
      · exact False.elim
          ((appendixB_intCast_ne_half (q.1 - p.1))
            (by push_cast; linarith))
      · exact False.elim
          ((appendixB_intCast_ne_half (p.1 - q.1))
            (by push_cast; linarith))
      · exact False.elim
          ((appendixB_intCast_ne_half (q.2 - p.2))
            (by push_cast; linarith))
      · exact False.elim
          ((appendixB_intCast_ne_half (p.2 - q.2))
            (by push_cast; linarith))
  · exact appendixBShortStep_of_unitStep

/-- Normalized Definition 12 data with integer vertices. -/
structure IntegralAlmostVerticalPresentation (c : ℝ → Plane) where
  reparam : ℝ ≃o ℝ
  m : ℕ
  vertex : ℕ → Planar.Point
  step : ∀ i < m, Planar.UnitStep (vertex i) (vertex (i + 1))
  south : ∀ t : ℝ, t ≤ 0 →
    c (reparam t) =
      ((pointToReal (vertex 0)).1, (pointToReal (vertex 0)).2 + t)
  piece : ∀ i < m, ∀ t : ℝ, (i : ℝ) ≤ t → t ≤ (i : ℝ) + 1 →
    c (reparam t) =
      AffineMap.lineMap
        (pointToReal (vertex i)) (pointToReal (vertex (i + 1)))
        (t - (i : ℝ))
  north : ∀ t : ℝ, (m : ℝ) ≤ t →
    c (reparam t) =
      ((pointToReal (vertex m)).1,
        (pointToReal (vertex m)).2 + (t - (m : ℝ)))

/-- Integrality is imposed on the vertices of one normalized Definition 12
witness, without assuming a cut or a carrier representation. -/
def HasIntegralDefinition12Witness (c : ℝ → Plane) : Prop :=
  ∃ e : ℝ ≃o ℝ, ∃ m : ℕ, ∃ v : ℕ → Plane,
    (∀ i < m, AppendixBShortStep (v i) (v (i + 1))) ∧
    (∀ t : ℝ, t ≤ 0 →
      c (e t) = ((v 0).1, (v 0).2 + t)) ∧
    (∀ i < m, ∀ t : ℝ, (i : ℝ) ≤ t → t ≤ (i : ℝ) + 1 →
      c (e t) =
        AffineMap.lineMap (v i) (v (i + 1)) (t - (i : ℝ))) ∧
    (∀ t : ℝ, (m : ℝ) ≤ t →
      c (e t) = ((v m).1, (v m).2 + (t - (m : ℝ)))) ∧
    (∀ i ≤ m, ∃ p : Planar.Point, v i = pointToReal p)

theorem integralPresentation_of_definition12_witness
    {c : ℝ → Plane}
    (e : ℝ ≃o ℝ) (m : ℕ) (v : ℕ → Plane)
    (hstep : ∀ i < m, AppendixBShortStep (v i) (v (i + 1)))
    (hsouth : ∀ t : ℝ, t ≤ 0 →
      c (e t) = ((v 0).1, (v 0).2 + t))
    (hpiece : ∀ i < m, ∀ t : ℝ, (i : ℝ) ≤ t → t ≤ (i : ℝ) + 1 →
      c (e t) =
        AffineMap.lineMap (v i) (v (i + 1)) (t - (i : ℝ)))
    (hnorth : ∀ t : ℝ, (m : ℝ) ≤ t →
      c (e t) = ((v m).1, (v m).2 + (t - (m : ℝ))))
    (hgrid : ∀ i ≤ m, ∃ p : Planar.Point, v i = pointToReal p) :
    Nonempty (IntegralAlmostVerticalPresentation c) := by
  let p : ℕ → Planar.Point := fun i => floorCell (v i)
  have hp : ∀ i ≤ m, pointToReal (p i) = v i := by
    intro i hi
    obtain ⟨q, hq⟩ := hgrid i hi
    change pointToReal (floorCell (v i)) = v i
    rw [hq, floorCell_pointToReal]
  refine ⟨{
    reparam := e
    m := m
    vertex := p
    step := ?_
    south := ?_
    piece := ?_
    north := ?_
  }⟩
  · intro i hi
    apply appendixBShortStep_pointToReal_iff.mp
    rw [hp i hi.le, hp (i + 1) (by omega)]
    exact hstep i hi
  · intro t ht
    rw [hp 0 (Nat.zero_le m)]
    exact hsouth t ht
  · intro i hi t hlo hhi
    rw [hp i hi.le, hp (i + 1) (by omega)]
    exact hpiece i hi t hlo hhi
  · intro t ht
    rw [hp m le_rfl]
    exact hnorth t ht

def appendixBGridPosition (p : Planar.Point) : Position 2 :=
  ![p.1, p.2]

@[simp]
theorem ofPosition_appendixBGridPosition (p : Planar.Point) :
    Planar.Point.ofPosition (appendixBGridPosition p) = p := by
  rcases p with ⟨a, b⟩
  rfl

namespace IntegralAlmostVerticalPresentation

variable {c : ℝ → Plane} (D : IntegralAlmostVerticalPresentation c)

theorem at_vertex (i : ℕ) (hi : i ≤ D.m) :
    c (D.reparam (i : ℝ)) = pointToReal (D.vertex i) := by
  rcases lt_or_eq_of_le hi with hlt | rfl
  · simpa only [sub_self, AffineMap.lineMap_apply_zero] using
      D.piece i hlt (i : ℝ) le_rfl (by linarith)
  · simpa [pointToReal] using D.north (D.m : ℝ) le_rfl

theorem vertex_inj (hinj : Function.Injective c)
    (i : ℕ) (hi : i ≤ D.m) (j : ℕ) (hj : j ≤ D.m)
    (hij : D.vertex i = D.vertex j) :
    i = j := by
  have hcurve :
      c (D.reparam (i : ℝ)) = c (D.reparam (j : ℝ)) :=
    (D.at_vertex i hi).trans
      ((congrArg pointToReal hij).trans (D.at_vertex j hj).symm)
  have htime : (i : ℝ) = (j : ℝ) :=
    D.reparam.injective (hinj hcurve)
  exact_mod_cast htime

/-- All normalized vertices, including both endpoints. -/
def core (hinj : Function.Injective c) : Planar.MicroPath where
  vertices :=
    (List.range (D.m + 1)).map
      (fun i => appendixBGridPosition (D.vertex i))
  ne_nil := by simp
  chain := by
    rw [List.isChain_map, List.isChain_range_succ]
    intro i hi
    apply Planar.unitStep_ofPosition_iff.mp
    simpa only [ofPosition_appendixBGridPosition] using D.step i hi
  nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj hij
    have hi' : i ≤ D.m := Nat.le_of_lt_succ (List.mem_range.mp hi)
    have hj' : j ≤ D.m := Nat.le_of_lt_succ (List.mem_range.mp hj)
    apply D.vertex_inj hinj i hi' j hj'
    simpa only [ofPosition_appendixBGridPosition] using
      congrArg Planar.Point.ofPosition hij

@[simp]
theorem core_len (hinj : Function.Injective c) :
    (D.core hinj).len = D.m := by
  simp [core, Planar.MicroPath.len]

theorem core_pt (hinj : Function.Injective c)
    (i : ℕ) (hi : i ≤ D.m) :
    (D.core hinj).pt i = D.vertex i := by
  have hil : i < (D.core hinj).vertices.length := by
    simpa [core] using Nat.lt_succ_of_le hi
  change Planar.Point.ofPosition ((D.core hinj).vertexAt i) = D.vertex i
  have hv : (D.core hinj).vertexAt i = appendixBGridPosition (D.vertex i) := by
    rw [(D.core hinj).vertexAt_eq hil]
    show ((List.range (D.m + 1)).map (fun i => appendixBGridPosition (D.vertex i)))[i]'(by
      simpa [core] using hil) = _
    rw [List.getElem_map, List.getElem_range]
  rw [hv, ofPosition_appendixBGridPosition]

theorem start_clear (hinj : Function.Injective c)
    (i : ℕ) (hi : i ≤ D.m)
    (hx : (D.vertex i).1 = (D.vertex 0).1) :
    (-1 : ℤ) * ((D.vertex i).2 - (D.vertex 0).2) ≤ 0 := by
  by_contra hbad
  have hy : (D.vertex i).2 < (D.vertex 0).2 := by omega
  have hyR :
      ((D.vertex i).2 : ℝ) < ((D.vertex 0).2 : ℝ) := by
    exact_mod_cast hy
  let t : ℝ := ((D.vertex i).2 : ℝ) - ((D.vertex 0).2 : ℝ)
  have ht : t ≤ 0 := by
    dsimp [t]
    linarith
  have hcurve :
      c (D.reparam t) = c (D.reparam (i : ℝ)) := by
    rw [D.south t ht, D.at_vertex i hi]
    apply Prod.ext
    · change ((D.vertex 0).1 : ℝ) = ((D.vertex i).1 : ℝ)
      exact_mod_cast hx.symm
    · change ((D.vertex 0).2 : ℝ) + t = ((D.vertex i).2 : ℝ)
      dsimp [t]
      ring
  have htime : t = (i : ℝ) :=
    D.reparam.injective (hinj hcurve)
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  dsimp [t] at htime
  linarith

theorem end_clear (hinj : Function.Injective c)
    (i : ℕ) (hi : i ≤ D.m)
    (hx : (D.vertex i).1 = (D.vertex D.m).1) :
    (1 : ℤ) * ((D.vertex i).2 - (D.vertex D.m).2) ≤ 0 := by
  by_contra hbad
  have hy : (D.vertex D.m).2 < (D.vertex i).2 := by omega
  have hyR :
      ((D.vertex D.m).2 : ℝ) < ((D.vertex i).2 : ℝ) := by
    exact_mod_cast hy
  let t : ℝ :=
    (D.m : ℝ) + (((D.vertex i).2 : ℝ) - ((D.vertex D.m).2 : ℝ))
  have ht : (D.m : ℝ) ≤ t := by
    dsimp [t]
    linarith
  have hcurve :
      c (D.reparam t) = c (D.reparam (i : ℝ)) := by
    rw [D.north t ht, D.at_vertex i hi]
    apply Prod.ext
    · change ((D.vertex D.m).1 : ℝ) = ((D.vertex i).1 : ℝ)
      exact_mod_cast hx.symm
    · change
        ((D.vertex D.m).2 : ℝ) + (t - (D.m : ℝ)) =
          ((D.vertex i).2 : ℝ)
      dsimp [t]
      ring
  have htime : t = (i : ℝ) :=
    D.reparam.injective (hinj hcurve)
  have hiR : (i : ℝ) ≤ (D.m : ℝ) := by
    exact_mod_cast hi
  dsimp [t] at htime
  linarith

/-- The upward cut; the singleton-core case is included. -/
def toCut (hinj : Function.Injective c) : Planar.TwoEndedCut where
  core := D.core hinj
  d0 := .negative
  d1 := .positive
  start_clear := by
    intro i hi hx
    have hi' : i ≤ D.m := by
      simpa only [D.core_len hinj] using hi
    have hiEq := D.core_pt hinj i hi'
    have hzero := D.core_pt hinj 0 (Nat.zero_le D.m)
    have hx' : (D.vertex i).1 = (D.vertex 0).1 := by
      simpa only [hiEq, hzero] using hx
    simpa only [AxisSign.coefficient, hiEq, hzero] using
      D.start_clear hinj i hi' hx'
  end_clear := by
    intro i hi hx
    have hi' : i ≤ D.m := by
      simpa only [D.core_len hinj] using hi
    have hiEq := D.core_pt hinj i hi'
    have hlast :
        (D.core hinj).pt (D.core hinj).len = D.vertex D.m := by
      rw [D.core_len hinj]
      exact D.core_pt hinj D.m le_rfl
    have hx' : (D.vertex i).1 = (D.vertex D.m).1 := by
      simpa only [hiEq, hlast] using hx
    simpa only [AxisSign.coefficient, hiEq, hlast] using
      D.end_clear hinj i hi' hx'
  nondegenerate := by
    intro _ h
    cases h

@[simp]
theorem toCut_d0 (hinj : Function.Injective c) :
    (D.toCut hinj).d0 = .negative := rfl

@[simp]
theorem toCut_d1 (hinj : Function.Injective c) :
    (D.toCut hinj).d1 = .positive := rfl

/-- The original increasing normalization gives equality at every real time. -/
theorem realization (hinj : Function.Injective c) (t : ℝ) :
    c (D.reparam t) = gridInterpolation (D.toCut hinj).cutPt t := by
  let κ := D.toCut hinj
  change c (D.reparam t) = gridInterpolation κ.cutPt t
  have hm : κ.m = D.m := D.core_len hinj
  have hpt : ∀ i, i ≤ D.m → κ.core.pt i = D.vertex i :=
    D.core_pt hinj
  have hd0 : κ.d0 = .negative := rfl
  have hd1 : κ.d1 = .positive := rfl
  have hX0 : κ.X0 = (D.vertex 0).1 :=
    congrArg Prod.fst (hpt 0 (Nat.zero_le D.m))
  have hy0 : κ.y0 = (D.vertex 0).2 :=
    congrArg Prod.snd (hpt 0 (Nat.zero_le D.m))
  have hX1 : κ.X1 = (D.vertex D.m).1 := by
    change (κ.core.pt κ.m).1 = (D.vertex D.m).1
    rw [hm, hpt D.m le_rfl]
  have hy1 : κ.y1 = (D.vertex D.m).2 := by
    change (κ.core.pt κ.m).2 = (D.vertex D.m).2
    rw [hm, hpt D.m le_rfl]
  by_cases ht0 : t ≤ 0
  · rw [D.south t ht0, gridInterpolation_cutPt_nonpos κ t ht0,
      hX0, hy0, hd0]
    simp [pointToReal, AxisSign.coefficient]
  · by_cases htm : (D.m : ℝ) ≤ t
    · have htκ : (κ.m : ℝ) ≤ t := by
        simpa only [hm] using htm
      rw [D.north t htm, gridInterpolation_cutPt_ge κ t htκ,
        hX1, hy1, hd1, hm]
      simp [pointToReal, AxisSign.coefficient]
    · have htpos : 0 ≤ t := le_of_lt (lt_of_not_ge ht0)
      have hf0 : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr htpos
      have hfm : ⌊t⌋ < (D.m : ℤ) := by
        exact_mod_cast
          ((Int.floor_le t).trans_lt (lt_of_not_ge htm))
      let i : ℕ := ⌊t⌋.toNat
      have hi : i < D.m := by
        dsimp [i]
        omega
      have hfi : (i : ℤ) = ⌊t⌋ := Int.toNat_of_nonneg hf0
      have hfr : (i : ℝ) = (⌊t⌋ : ℝ) := by
        exact_mod_cast hfi
      have hlo : (i : ℝ) ≤ t := by
        rw [hfr]
        exact Int.floor_le t
      have hhi : t ≤ (i : ℝ) + 1 := by
        rw [hfr]
        exact (Int.lt_floor_add_one t).le
      have hc0 : κ.cutPt (i : ℤ) = D.vertex i := by
        rw [κ.cutPt_nat (by simpa only [hm] using hi.le)]
        exact hpt i hi.le
      have hc1 : κ.cutPt ((i : ℤ) + 1) = D.vertex (i + 1) := by
        rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by omega]
        exact (κ.cutPt_nat (by rw [hm]; omega)).trans
          (hpt (i + 1) (by omega))
      have hgi :=
        gridInterpolation_eq_piece κ.cutPt (i : ℤ) (t := t)
          (by exact_mod_cast hlo) (by exact_mod_cast hhi)
      rw [hc0, hc1] at hgi
      rw [D.piece i hi t hlo hhi]
      simpa using hgi.symm

theorem range_eq (hinj : Function.Injective c) :
    Set.range c = realCarrier (D.toCut hinj) := by
  calc
    Set.range c =
        Set.range (gridInterpolation (D.toCut hinj).cutPt) := by
      ext x
      constructor
      · rintro ⟨s, rfl⟩
        refine ⟨D.reparam.symm s, ?_⟩
        simpa using (D.realization hinj (D.reparam.symm s)).symm
      · rintro ⟨t, rfl⟩
        exact ⟨D.reparam t, D.realization hinj t⟩
    _ = realCarrier (D.toCut hinj) :=
      appendixB_range_gridInterpolation (D.toCut hinj)

include D in
theorem exists_cut (hinj : Function.Injective c) :
    ∃ κ : Planar.TwoEndedCut, ∃ e : ℝ ≃o ℝ,
      κ.d0 = .negative ∧ κ.d1 = .positive ∧
      (∀ t : ℝ, c (e t) = gridInterpolation κ.cutPt t) ∧
      Set.range c = realCarrier κ :=
  ⟨D.toCut hinj, D.reparam, rfl, rfl,
    D.realization hinj, D.range_eq hinj⟩

end IntegralAlmostVerticalPresentation

theorem simpleInfiniteAlmostVertical_integral_converse
    (c : ℝ → Plane)
    (hc : SimpleInfiniteAlmostVertical c)
    (hgrid : HasIntegralDefinition12Witness c) :
    ∃ κ : Planar.TwoEndedCut, ∃ e : ℝ ≃o ℝ,
      κ.d0 = .negative ∧ κ.d1 = .positive ∧
      (∀ t : ℝ, c (e t) = gridInterpolation κ.cutPt t) ∧
      Set.range c = realCarrier κ := by
  obtain ⟨e, m, v, hstep, hsouth, hpiece, hnorth, hvertices⟩ := hgrid
  obtain ⟨D⟩ :=
    integralPresentation_of_definition12_witness
      e m v hstep hsouth hpiece hnorth hvertices
  exact D.exists_cut hc.2.1

/-! ## Counterexample to the unrestricted converse at this fixed scale -/

def appendixBHalfColumn (t : ℝ) : Plane := (1 / 2, t)

theorem appendixBHalfColumn_is_definition12 :
    SimpleInfiniteAlmostVertical appendixBHalfColumn := by
  refine ⟨continuous_const.prodMk continuous_id, ?_,
    OrderIso.refl ℝ, 0,
    (fun _ : ℕ => ((1 / 2, 0) : Plane)),
    ?_, ?_, ?_, ?_⟩
  · intro s t h
    exact congrArg Prod.snd h
  · intro i hi
    omega
  · intro t ht
    simp [appendixBHalfColumn]
  · intro i hi
    omega
  · intro t ht
    simp [appendixBHalfColumn]

theorem appendixBHalfColumn_not_cutCarrier :
    ¬ ∃ κ : Planar.TwoEndedCut,
      Set.range appendixBHalfColumn = realCarrier κ := by
  rintro ⟨κ, hrange⟩
  have hp : realPoint (κ.cutPt 0) ∈ realCarrier κ :=
    (realPoint_mem_realCarrier_iff κ (κ.cutPt 0)).mpr ⟨0, rfl⟩
  rw [← hrange] at hp
  obtain ⟨t, ht⟩ := hp
  have hx : (1 / 2 : ℝ) = ((κ.cutPt 0).1 : ℝ) := by
    simpa [appendixBHalfColumn, realPoint, pointToReal] using
      congrArg Prod.fst ht
  exact (appendixB_intCast_ne_half (κ.cutPt 0).1) hx.symm

namespace Printed

/-- Equality of the existing total functions, including their extrapolation. -/
theorem E_eq_printedConcat_total
    (a : Position 2) (rest : List (Position 2))
    (hne : rest ≠ []) :
    E a rest = printedConcat rest.length (edgePieces a rest) := by
  funext s
  have hk : 0 < rest.length := List.length_pos_of_ne_nil hne
  by_cases hs1 : s = 1
  · subst s
    rw [E_at_one, printedConcat_at_one hk]
    have hidx : (lastIndex rest.length hk).val + 1 = rest.length := by
      simp [lastIndex]
      omega
    simp only [edgePieces, lineSegment_eq_lineMap,
      AffineMap.lineMap_apply_one]
    rw [hidx]
  · rw [E, dif_neg hne, dif_neg hs1]
    dsimp only
    exact (printedConcat_eq_selected hk (edgePieces a rest) s).symm

theorem E_eq_firstPiece
    (a : Position 2) (rest : List (Position 2))
    (hne : rest ≠ []) {s : ℝ} (hs : s ≤ 0) :
    E a rest s =
      edgePieces a rest ⟨0, List.length_pos_of_ne_nil hne⟩
        (s * (rest.length : ℝ)) := by
  have hk : 0 < rest.length := List.length_pos_of_ne_nil hne
  have hidx :
      printedIndex rest.length hk s = (⟨0, hk⟩ : Fin rest.length) := by
    apply Fin.ext
    change min ⌊s * (rest.length : ℝ)⌋₊ (rest.length - 1) = 0
    rw [Nat.floor_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg hs (Nat.cast_nonneg _))]
    simp
  rw [E_eq_printedConcat_total a rest hne,
    printedConcat_eq_selected hk (edgePieces a rest) s, hidx]
  simp [localParameter]

theorem E_eq_lastPiece
    (a : Position 2) (rest : List (Position 2))
    (hne : rest ≠ []) {s : ℝ} (hs : 1 ≤ s) :
    E a rest s =
      edgePieces a rest
        (lastIndex rest.length (List.length_pos_of_ne_nil hne))
        (localParameter rest.length
          (lastIndex rest.length (List.length_pos_of_ne_nil hne)) s) := by
  have hk : 0 < rest.length := List.length_pos_of_ne_nil hne
  have hfloor : rest.length ≤ ⌊s * (rest.length : ℝ)⌋₊ :=
    Nat.le_floor (by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg rest.length))
  have hidx :
      printedIndex rest.length hk s = lastIndex rest.length hk := by
    apply Fin.ext
    change min ⌊s * (rest.length : ℝ)⌋₊ (rest.length - 1) =
      rest.length - 1
    apply Nat.min_eq_right
    omega
  rw [E_eq_printedConcat_total a rest hne,
    printedConcat_eq_selected hk (edgePieces a rest) s, hidx]

/-- The existing total E is continuous, not merely continuous on [0,1]. -/
theorem E_continuous
    (a : Position 2) (rest : List (Position 2)) :
    Continuous (E a rest) := by
  by_cases hne : rest = []
  · subst rest
    rw [E_singleton]
    exact continuous_const
  · have hk : 0 < rest.length := List.length_pos_of_ne_nil hne
    have hleft : ContinuousOn (E a rest) (Set.Iic (0 : ℝ)) := by
      have hcont :
          Continuous (fun s : ℝ =>
            edgePieces a rest ⟨0, hk⟩ (s * (rest.length : ℝ))) := by
        unfold edgePieces lineSegment
        fun_prop
      exact hcont.continuousOn.congr
        (fun s hs => E_eq_firstPiece a rest hne hs)
    have hmiddle :
        ContinuousOn (E a rest) (Set.Icc (0 : ℝ) 1) :=
      E_isCurve a rest
    have hright : ContinuousOn (E a rest) (Set.Ici (1 : ℝ)) := by
      have hcont :
          Continuous (fun s : ℝ =>
            edgePieces a rest (lastIndex rest.length hk)
              (localParameter rest.length (lastIndex rest.length hk) s)) := by
        unfold edgePieces lineSegment localParameter
        fun_prop
      exact hcont.continuousOn.congr
        (fun s hs => E_eq_lastPiece a rest hne hs)
    have hcover :
        (Set.Iic (0 : ℝ) ∪ Set.Icc (0 : ℝ) 1) ∪ Set.Ici (1 : ℝ) =
          Set.univ := by
      ext s
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici,
        Set.mem_univ, iff_true]
      rcases le_total s 0 with hs | hs
      · exact Or.inl (Or.inl hs)
      · rcases le_total s 1 with hs1 | hs1
        · exact Or.inl (Or.inr ⟨hs, hs1⟩)
        · exact Or.inr hs1
    have hcont :=
      ContinuousOn.union_of_isClosed
        (hleft.union_of_isClosed hmiddle isClosed_Iic isClosed_Icc)
        hright (isClosed_Iic.union isClosed_Icc) isClosed_Ici
    rw [hcover] at hcont
    exact continuousOn_univ.mp hcont

/-- Exact affine pieces with both endpoints included. -/
theorem E_eq_on_piece
    (a : Position 2) (rest : List (Position 2))
    (i : Fin rest.length) {t : ℝ}
    (ht : t ∈ pieceInterval rest.length i) :
    E a rest t =
      AffineMap.lineMap
        (toReal (vertexAt a rest i.val))
        (toReal (vertexAt a rest (i.val + 1)))
        (t * (rest.length : ℝ) - (i.val : ℝ)) := by
  have hk : 0 < rest.length :=
    lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hne : rest ≠ [] := by
    intro h
    simpa [h] using hk
  have hmatch : EndpointMatched (edgePieces a rest) := by
    intro j hj
    simp [edgePieces, lineSegment]
  rw [E_eq_printedConcat_total a rest hne]
  simpa only [edgePieces, lineSegment_eq_lineMap, localParameter] using
    printedConcat_eq_on_Icc hk (edgePieces a rest) hmatch i ht

theorem E_at_cutTime
    (a : Position 2) (rest : List (Position 2))
    (i : Fin rest.length) :
    E a rest (cutTime rest.length i.val) =
      toReal (vertexAt a rest i.val) := by
  have hk : 0 < rest.length :=
    lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hkR : (0 : ℝ) < (rest.length : ℝ) := by exact_mod_cast hk
  have hk0 : (rest.length : ℝ) ≠ 0 := ne_of_gt hkR
  have ht : cutTime rest.length i.val ∈ pieceInterval rest.length i := by
    constructor
    · exact le_rfl
    · change (i.val : ℝ) / (rest.length : ℝ) ≤
        ((i.val + 1 : ℕ) : ℝ) / (rest.length : ℝ)
      apply (div_le_div_iff_of_pos_right hkR).2
      exact_mod_cast Nat.le_succ i.val
  rw [E_eq_on_piece a rest i ht]
  have hlocal :
      cutTime rest.length i.val * (rest.length : ℝ) - (i.val : ℝ) = 0 := by
    unfold cutTime
    rw [div_mul_cancel₀ _ hk0]
    ring
  rw [hlocal, AffineMap.lineMap_apply_zero]

theorem E_vertexTime
    (a : Position 2) (rest : List (Position 2))
    {i : ℕ} (hi : i ≤ rest.length) :
    E a rest ((i : ℝ) / (rest.length : ℝ)) =
      toReal (vertexAt a rest i) := by
  rcases lt_or_eq_of_le hi with hlt | heq
  · simpa only [cutTime] using
      E_at_cutTime a rest (⟨i, hlt⟩ : Fin rest.length)
  · subst i
    by_cases hne : rest = []
    · subst rest
      simp [E, vertexAt]
    · have hk : 0 < rest.length := List.length_pos_of_ne_nil hne
      have hkR : (0 : ℝ) < (rest.length : ℝ) := by exact_mod_cast hk
      rw [div_self (ne_of_gt hkR), E_at_one]

/-- Definition 14 for actual E, with epsilon = 1/(2*rest.length). -/
theorem E_turnsFromInto_of_germ
    (a : Position 2) (rest : List (Position 2))
    (i : Fin rest.length)
    {c : ℝ → Plane} {A : Set Plane} {w : ℝ}
    (hcontact : c w = toReal (vertexAt a rest i.val))
    (hshore : ∀ r : ℝ, 0 < r → r < 1 →
      AffineMap.lineMap
        (toReal (vertexAt a rest i.val))
        (toReal (vertexAt a rest (i.val + 1))) r ∈ A)
    (hA : A ⊆ (Set.range c)ᶜ) :
    TurnsFromInto c (E a rest) A
      ((i.val : ℝ) / (rest.length : ℝ)) w := by
  have hk : 0 < rest.length :=
    lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hkR : (0 : ℝ) < (rest.length : ℝ) := by exact_mod_cast hk
  have hk0 : (rest.length : ℝ) ≠ 0 := ne_of_gt hkR
  let z : ℝ := (i.val : ℝ) / (rest.length : ℝ)
  let ε : ℝ := 1 / (2 * (rest.length : ℝ))
  have hε : 0 < ε := by
    dsimp [ε]
    exact div_pos (by norm_num) (mul_pos (by norm_num) hkR)
  have hzmul : z * (rest.length : ℝ) = (i.val : ℝ) := by
    dsimp [z]
    exact div_mul_cancel₀ _ hk0
  have hεmul : ε * (rest.length : ℝ) = (1 / 2 : ℝ) := by
    dsimp [ε]
    field_simp [hk0] <;> ring
  have hpiece : ∀ t : ℝ, z ≤ t → t ≤ z + ε →
      t ∈ pieceInterval rest.length i := by
    intro t hlo hhi
    constructor
    · exact hlo
    · change t ≤ ((i.val + 1 : ℕ) : ℝ) / (rest.length : ℝ)
      apply (le_div_iff₀ hkR).2
      have hmul := mul_le_mul_of_nonneg_right hhi hkR.le
      norm_num only [Nat.cast_add, Nat.cast_one]
      nlinarith [hzmul, hεmul, hmul]
  have hz :
      E a rest z = toReal (vertexAt a rest i.val) :=
    E_vertexTime a rest i.isLt.le
  change TurnsFromInto c (E a rest) A z w
  refine ⟨E_continuous a rest, hz.trans hcontact.symm,
    ε, hε, ?_, ?_⟩
  · rw [E_eq_on_piece a rest i
      (hpiece (z + ε) (by linarith) le_rfl)]
    have hmid :
        (z + ε) * (rest.length : ℝ) - (i.val : ℝ) =
          (1 / 2 : ℝ) := by
      nlinarith [hzmul, hεmul]
    rw [hmid]
    exact hshore (1 / 2) (by norm_num) (by norm_num)
  · intro t ht
    rw [E_eq_on_piece a rest i (hpiece t ht.1.le ht.2.le)]
    have hlo := mul_lt_mul_of_pos_right ht.1 hkR
    have hhi := mul_lt_mul_of_pos_right ht.2 hkR
    apply hA
    apply hshore
    · nlinarith [hzmul, hlo]
    · nlinarith [hzmul, hεmul, hhi]

/-- MRW20's unit-per-edge clock, using the existing normalized E. -/
def EUnit (a : Position 2) (rest : List (Position 2)) : ℝ → Plane :=
  fun t => E a rest (t / (rest.length : ℝ))

theorem EUnit_continuous
    (a : Position 2) (rest : List (Position 2)) :
    Continuous (EUnit a rest) := by
  unfold EUnit
  exact (E_continuous a rest).comp (by fun_prop)

theorem EUnit_eq_on_piece
    (a : Position 2) (rest : List (Position 2))
    (i : Fin rest.length) {t : ℝ}
    (ht : t ∈ Set.Icc (i.val : ℝ) ((i.val : ℝ) + 1)) :
    EUnit a rest t =
      AffineMap.lineMap
        (toReal (vertexAt a rest i.val))
        (toReal (vertexAt a rest (i.val + 1)))
        (t - (i.val : ℝ)) := by
  have hk : 0 < rest.length :=
    lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hkR : (0 : ℝ) < (rest.length : ℝ) := by exact_mod_cast hk
  have hk0 : (rest.length : ℝ) ≠ 0 := ne_of_gt hkR
  have hscaled :
      t / (rest.length : ℝ) ∈ pieceInterval rest.length i := by
    constructor
    · change (i.val : ℝ) / (rest.length : ℝ) ≤
        t / (rest.length : ℝ)
      exact (div_le_div_iff_of_pos_right hkR).2 ht.1
    · change t / (rest.length : ℝ) ≤
        ((i.val + 1 : ℕ) : ℝ) / (rest.length : ℝ)
      apply (div_le_div_iff_of_pos_right hkR).2
      simpa only [Nat.cast_add, Nat.cast_one] using ht.2
  change E a rest (t / (rest.length : ℝ)) = _
  rw [E_eq_on_piece a rest i hscaled, div_mul_cancel₀ _ hk0]

/-- The explicit normalized witness stays strictly inside the finite domain. -/
theorem turnTime_mem_unit
    {k : ℕ} (i : Fin k) :
    0 ≤ (i.val : ℝ) / (k : ℝ) ∧
      (i.val : ℝ) / (k : ℝ) + 1 / (2 * (k : ℝ)) < 1 := by
  have hk : 0 < k :=
    lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkR
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hkR.le
  · have hmid :
        (i.val : ℝ) / (k : ℝ) + 1 / (2 * (k : ℝ)) =
          ((i.val : ℝ) + 1 / 2) / (k : ℝ) := by
      field_simp [hk0] <;> ring
    rw [hmid]
    apply (div_lt_iff₀ hkR).2
    have hiR : (i.val : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt i.isLt)
    linarith

theorem EUnit_turnsFromInto_of_germ
    (a : Position 2) (rest : List (Position 2))
    (i : Fin rest.length)
    {c : ℝ → Plane} {A : Set Plane} {w : ℝ}
    (hcontact : c w = toReal (vertexAt a rest i.val))
    (hshore : ∀ r : ℝ, 0 < r → r < 1 →
      AffineMap.lineMap
        (toReal (vertexAt a rest i.val))
        (toReal (vertexAt a rest (i.val + 1))) r ∈ A)
    (hA : A ⊆ (Set.range c)ᶜ) :
    TurnsFromInto c (EUnit a rest) A (i.val : ℝ) w := by
  exact turnsFromInto_of_openUnitPiece
    (EUnit_continuous a rest) hcontact
    (fun t ht => EUnit_eq_on_piece a rest i ht)
    hshore hA

end Printed

/-! ## Oriented finite-path containment recovers cut steps -/

/-- The finite image is contained with its traversal order preserved.
Only the interval [0,1] of the normalized finite curve is used. -/
def OrientedCurveContains (c d : ℝ → Plane) : Prop :=
  ∃ φ : ℝ → ℝ,
    StrictMonoOn φ (Set.Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, c (φ t) = d t

theorem orientedCurveContains_image_subset
    {c d : ℝ → Plane} (h : OrientedCurveContains c d) :
    d '' Set.Icc (0 : ℝ) 1 ⊆ Set.range c := by
  rcases h with ⟨φ, _, hφ⟩
  rintro x ⟨t, ht, rfl⟩
  exact ⟨φ t, hφ t ht⟩

theorem range_eq_realCarrier_of_grid_realization
    (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (e : ℝ ≃o ℝ)
    (hrealize : ∀ t : ℝ, c (e t) = gridInterpolation κ.cutPt t) :
    Set.range c = realCarrier κ := by
  calc
    Set.range c = Set.range (gridInterpolation κ.cutPt) := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨e.symm t, ?_⟩
        simpa using (hrealize (e.symm t)).symm
      · rintro ⟨t, rfl⟩
        exact ⟨e t, hrealize t⟩
    _ = realCarrier κ := appendixB_range_gridInterpolation κ

theorem injective_of_grid_realization
    (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (e : ℝ ≃o ℝ)
    (hrealize : ∀ t : ℝ, c (e t) = gridInterpolation κ.cutPt t) :
    Function.Injective c := by
  have hγ : Function.Injective (gridInterpolation κ.cutPt) :=
    gridInterpolation_injective κ.cutPt
      κ.cutPt_unitStep κ.cutPt_injective
  intro s t h
  apply e.symm.injective
  apply hγ
  calc
    gridInterpolation κ.cutPt (e.symm s) = c s := by
      simpa using (hrealize (e.symm s)).symm
    _ = c t := h
    _ = gridInterpolation κ.cutPt (e.symm t) := by
      simpa using hrealize (e.symm t)

theorem isCutStep_of_oriented_real_edge
    (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (e : ℝ ≃o ℝ)
    (hrealize : ∀ t : ℝ, c (e t) = gridInterpolation κ.cutPt t)
    {p q : Planar.Point} (hpq : Planar.UnitStep p q)
    {s t : ℝ} (hst : s < t)
    (hp : c s = pointToReal p) (hq : c t = pointToReal q)
    (hmid :
      AffineMap.lineMap (pointToReal p) (pointToReal q)
          (1 / 2 : ℝ) ∈ Set.range c) :
    κ.IsCutStep p q := by
  have hrange :=
    range_eq_realCarrier_of_grid_realization κ c e hrealize
  have hc := injective_of_grid_realization κ c e hrealize
  obtain ⟨E, hE⟩ := Planar.UnitEdge.exists_traverses hpq
  have hcut : κ.isCutEdge E := by
    by_contra hnc
    have hoff :=
      appendixB_noncut_unitEdge_interior_off
        κ E hnc (1 / 2 : ℝ) (by norm_num) (by norm_num)
    apply hoff
    have hm := hmid
    rw [hrange] at hm
    rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hm
    · rw [appendixB_lineMap_swap] at hm
      simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hm
  obtain ⟨k, hk⟩ := hcut
  have hpairs :
      (κ.cutPt k = p ∧ κ.cutPt (k + 1) = q) ∨
        (κ.cutPt k = q ∧ κ.cutPt (k + 1) = p) := by
    rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hk
    · rcases hk with h | h
      · exact Or.inr h
      · exact Or.inl h
  rcases hpairs with ⟨hkp, hkq⟩ | ⟨hkq, hkp⟩
  · exact ⟨k, hkp, hkq⟩
  · have heq : c (e (k : ℝ)) = pointToReal q := by
      rw [hrealize (k : ℝ)]
      simp only [gridInterpolation, Int.floor_intCast, sub_self,
        AffineMap.lineMap_apply_zero, hkq]
    have hep : c (e ((k + 1 : ℤ) : ℝ)) = pointToReal p := by
      rw [hrealize ((k + 1 : ℤ) : ℝ)]
      simp only [gridInterpolation, Int.floor_intCast, sub_self,
        AffineMap.lineMap_apply_zero, hkp]
    have hs : s = e ((k + 1 : ℤ) : ℝ) :=
      hc (hp.trans hep.symm)
    have ht : t = e (k : ℝ) :=
      hc (hq.trans heq.symm)
    have hforward : e (k : ℝ) < e ((k + 1 : ℤ) : ℝ) := by
      apply e.strictMono
      exact_mod_cast (show k < k + 1 by omega)
    rw [hs, ht] at hst
    exact (lt_asymm hforward hst).elim

theorem vertexAt_adjacent_of_chain
    (a : Position 2) (rest : List (Position 2))
    (hchain : (a :: rest).IsChain Adjacent)
    {i : ℕ} (hi : i < rest.length) :
    Adjacent (vertexAt a rest i) (vertexAt a rest (i + 1)) := by
  induction rest generalizing a i with
  | nil =>
      simp at hi
  | cons b rest ih =>
      have hc := List.isChain_cons_cons.mp hchain
      cases i with
      | zero =>
          simpa only [vertexAt_zero, vertexAt_succ] using hc.1
      | succ i =>
          have hi' : i < rest.length := by
            simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi
          simpa only [vertexAt_succ, Nat.succ_eq_add_one] using
            ih b hc.2 hi'

theorem normalized_vertexTime_mem
    {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    (i : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact
    ⟨div_nonneg (Nat.cast_nonneg _) hnR.le,
      (div_le_one hnR).2 (by exact_mod_cast hi)⟩

theorem simplePolyline_isCutStep_of_orientedContains
    (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (e : ℝ ≃o ℝ)
    (hrealize : ∀ t : ℝ, c (e t) = gridInterpolation κ.cutPt t)
    (P : SimpleLatticePolyline)
    (hcontains :
      OrientedCurveContains c (Printed.E P.first P.rest))
    {i : ℕ} (hi : i < P.rest.length) :
    κ.IsCutStep
      (Planar.Point.ofPosition (vertexAt P.first P.rest i))
      (Planar.Point.ofPosition (vertexAt P.first P.rest (i + 1))) := by
  have himage := orientedCurveContains_image_subset hcontains
  rcases hcontains with ⟨φ, hmono, hφ⟩
  have hn : 0 < P.rest.length :=
    List.length_pos_of_ne_nil P.hasEdge
  have hnR : (0 : ℝ) < (P.rest.length : ℝ) := by
    exact_mod_cast hn
  have hs01 := normalized_vertexTime_mem hn hi.le
  have ht01 := normalized_vertexTime_mem hn (Nat.succ_le_of_lt hi)
  have htimes :
      (i : ℝ) / (P.rest.length : ℝ) <
        ((i + 1 : ℕ) : ℝ) / (P.rest.length : ℝ) := by
    apply div_lt_div_of_pos_right _ hnR
    exact_mod_cast (Nat.lt_succ_self i)
  have hp :
      c (φ ((i : ℝ) / (P.rest.length : ℝ))) =
        pointToReal
          (Planar.Point.ofPosition (vertexAt P.first P.rest i)) := by
    calc
      c (φ ((i : ℝ) / (P.rest.length : ℝ))) =
          Printed.E P.first P.rest
            ((i : ℝ) / (P.rest.length : ℝ)) := hφ _ hs01
      _ = toReal (vertexAt P.first P.rest i) :=
        Printed.E_vertexTime P.first P.rest hi.le
      _ = pointToReal
          (Planar.Point.ofPosition (vertexAt P.first P.rest i)) :=
        (pointToReal_ofPosition _).symm
  have hq :
      c (φ (((i + 1 : ℕ) : ℝ) / (P.rest.length : ℝ))) =
        pointToReal
          (Planar.Point.ofPosition
            (vertexAt P.first P.rest (i + 1))) := by
    calc
      c (φ (((i + 1 : ℕ) : ℝ) / (P.rest.length : ℝ))) =
          Printed.E P.first P.rest
            (((i + 1 : ℕ) : ℝ) / (P.rest.length : ℝ)) := hφ _ ht01
      _ = toReal (vertexAt P.first P.rest (i + 1)) :=
        Printed.E_vertexTime P.first P.rest (Nat.succ_le_of_lt hi)
      _ = pointToReal
          (Planar.Point.ofPosition
            (vertexAt P.first P.rest (i + 1))) :=
        (pointToReal_ofPosition _).symm
  have hmidCarrier :
      AffineMap.lineMap
          (toReal (vertexAt P.first P.rest i))
          (toReal (vertexAt P.first P.rest (i + 1)))
          (1 / 2 : ℝ) ∈
        polyCarrier (toReal P.first) (P.rest.map toReal) := by
    apply edgeSegment_subset_polyCarrier (toReal P.first)
      (rest := P.rest.map toReal) (i := i)
      (by simpa only [List.length_map] using hi)
    rw [edgeSegment, Printed.vertexAt_map, Printed.vertexAt_map,
      segment_eq_image_lineMap]
    exact ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, rfl⟩
  have hmid :
      AffineMap.lineMap
          (pointToReal
            (Planar.Point.ofPosition (vertexAt P.first P.rest i)))
          (pointToReal
            (Planar.Point.ofPosition (vertexAt P.first P.rest (i + 1))))
          (1 / 2 : ℝ) ∈ Set.range c := by
    apply himage
    rw [Printed.E_image, range_canonicalEmbedding]
    simpa only [pointToReal_ofPosition] using hmidCarrier
  exact isCutStep_of_oriented_real_edge κ c e hrealize
    (Planar.unitStep_ofPosition_iff.mpr
      (vertexAt_adjacent_of_chain P.first P.rest P.chain hi))
    (hmono hs01 ht01 htimes) hp hq hmid

/-! ## Finite-path turns, expressed at the existing geometry layer -/

def FinitePathTurnsRight
    (P Q : SimpleLatticePolyline) : Prop :=
  ∃ i : ℕ,
    0 < i ∧ i < P.rest.length ∧ i < Q.rest.length ∧
      (∀ j ≤ i,
        vertexAt Q.first Q.rest j = vertexAt P.first P.rest j) ∧
      ∃ (hux : Adjacent
          (vertexAt P.first P.rest (i - 1))
          (vertexAt P.first P.rest i))
        (hxy : Adjacent
          (vertexAt P.first P.rest i)
          (vertexAt P.first P.rest (i + 1)))
        (hxq : Adjacent
          (vertexAt P.first P.rest i)
          (vertexAt Q.first Q.rest (i + 1))),
        Planar.outgoingTurnOrder .positive hux hxy hxq

def FinitePathTurnsLeft
    (P Q : SimpleLatticePolyline) : Prop :=
  ∃ i : ℕ,
    0 < i ∧ i < P.rest.length ∧ i < Q.rest.length ∧
      (∀ j ≤ i,
        vertexAt Q.first Q.rest j = vertexAt P.first P.rest j) ∧
      ∃ (hux : Adjacent
          (vertexAt P.first P.rest (i - 1))
          (vertexAt P.first P.rest i))
        (hxy : Adjacent
          (vertexAt P.first P.rest i)
          (vertexAt P.first P.rest (i + 1)))
        (hxq : Adjacent
          (vertexAt P.first P.rest i)
          (vertexAt Q.first Q.rest (i + 1))),
        Planar.outgoingTurnOrder .positive hux hxq hxy

/-- Containment supplies the cut steps, carrier, contact, and affine departure.
Both the normalized E clock and MRW20's unit-per-edge clock are concluded. -/
theorem finitePath_right_turn_consistency
    (κ : Planar.TwoEndedCut)
    (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive)
    (c : ℝ → Plane) (e : ℝ ≃o ℝ)
    (hrealize : ∀ t : ℝ, c (e t) = gridInterpolation κ.cutPt t)
    (P Q : SimpleLatticePolyline)
    (hcontains :
      OrientedCurveContains c (Printed.E P.first P.rest))
    (hturn : FinitePathTurnsRight P Q)
    (xR : ℝ) (hR : ∀ t : ℝ, (c t).1 < xR) :
    ∃ i : ℕ,
      0 < i ∧ i < P.rest.length ∧ i < Q.rest.length ∧
        ∃ w : ℝ,
          CurveTurnsRight c (Printed.E Q.first Q.rest) xR
            ((i : ℝ) / (Q.rest.length : ℝ)) w ∧
          CurveTurnsRight c (Printed.EUnit Q.first Q.rest) xR
            (i : ℝ) w := by
  rcases hturn with
    ⟨i, hi0, hiP, hiQ, hprefix, hux, hxy, hxq, horder⟩
  have hprev : i - 1 < P.rest.length := by omega
  have h1 :
      κ.IsCutStep
        (Planar.Point.ofPosition (vertexAt P.first P.rest (i - 1)))
        (Planar.Point.ofPosition (vertexAt P.first P.rest i)) := by
    simpa only [show i - 1 + 1 = i by omega] using
      simplePolyline_isCutStep_of_orientedContains
        κ c e hrealize P hcontains hprev
  have h2 :=
    simplePolyline_isCutStep_of_orientedContains
      κ c e hrealize P hcontains hiP
  have hrange :=
    range_eq_realCarrier_of_grid_realization κ c e hrealize
  have haR : EastReference κ (xR, 0) :=
    eastReference_of_curve_bound κ c hrange xR hR
  have hpoint :
      pointToReal
          (Planar.Point.ofPosition (vertexAt P.first P.rest i)) ∈
        realCarrier κ :=
    (realPoint_mem_realCarrier_iff κ _).mpr
      (κ.onCut_of_step_right h1)
  have hcontactExists :
      toReal (vertexAt Q.first Q.rest i) ∈ Set.range c := by
    rw [hrange, hprefix i le_rfl]
    simpa only [pointToReal_ofPosition] using hpoint
  obtain ⟨w, hw⟩ := hcontactExists
  have hgerm :
      ∀ r : ℝ, 0 < r → r < 1 →
        AffineMap.lineMap
            (toReal (vertexAt Q.first Q.rest i))
            (toReal (vertexAt Q.first Q.rest (i + 1))) r ∈
          RealStrictRight κ := by
    intro r hr hr1
    simpa only [pointToReal_ofPosition, hprefix i le_rfl] using
      appendixB_outgoingTurnOrder_right_germ
        κ hux hxy hxq h1 h2 horder r hr hr1
  have hA : RealStrictRight κ ⊆ (Set.range c)ᶜ := by
    intro x hx
    rcases hx with ⟨hoff, _⟩
    rw [hrange]
    exact hoff
  refine ⟨i, hi0, hiP, hiQ, w, ?_, ?_⟩
  · apply
      (curveTurnsRight_iff_real κ c (Printed.E Q.first Q.rest)
        hrange hd0 hd1 xR
        ((i : ℝ) / (Q.rest.length : ℝ)) w haR).mpr
    exact Printed.E_turnsFromInto_of_germ Q.first Q.rest
      ⟨i, hiQ⟩ hw hgerm hA
  · apply
      (curveTurnsRight_iff_real κ c (Printed.EUnit Q.first Q.rest)
        hrange hd0 hd1 xR (i : ℝ) w haR).mpr
    exact Printed.EUnit_turnsFromInto_of_germ Q.first Q.rest
      ⟨i, hiQ⟩ hw hgerm hA

/-- Containment supplies the cut steps, carrier, contact, and affine departure.
Both the normalized E clock and MRW20's unit-per-edge clock are concluded. -/
theorem finitePath_left_turn_consistency
    (κ : Planar.TwoEndedCut)
    (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive)
    (c : ℝ → Plane) (e : ℝ ≃o ℝ)
    (hrealize : ∀ t : ℝ, c (e t) = gridInterpolation κ.cutPt t)
    (P Q : SimpleLatticePolyline)
    (hcontains :
      OrientedCurveContains c (Printed.E P.first P.rest))
    (hturn : FinitePathTurnsLeft P Q)
    (xL : ℝ) (hL : ∀ t : ℝ, xL < (c t).1) :
    ∃ i : ℕ,
      0 < i ∧ i < P.rest.length ∧ i < Q.rest.length ∧
        ∃ w : ℝ,
          CurveTurnsLeft c (Printed.E Q.first Q.rest) xL
            ((i : ℝ) / (Q.rest.length : ℝ)) w ∧
          CurveTurnsLeft c (Printed.EUnit Q.first Q.rest) xL
            (i : ℝ) w := by
  rcases hturn with
    ⟨i, hi0, hiP, hiQ, hprefix, hux, hxy, hxq, horder⟩
  have hprev : i - 1 < P.rest.length := by omega
  have h1 :
      κ.IsCutStep
        (Planar.Point.ofPosition (vertexAt P.first P.rest (i - 1)))
        (Planar.Point.ofPosition (vertexAt P.first P.rest i)) := by
    simpa only [show i - 1 + 1 = i by omega] using
      simplePolyline_isCutStep_of_orientedContains
        κ c e hrealize P hcontains hprev
  have h2 :=
    simplePolyline_isCutStep_of_orientedContains
      κ c e hrealize P hcontains hiP
  have hrange :=
    range_eq_realCarrier_of_grid_realization κ c e hrealize
  have haL : WestReference κ (xL, 0) :=
    westReference_of_curve_bound κ c hrange xL hL
  have hpoint :
      pointToReal
          (Planar.Point.ofPosition (vertexAt P.first P.rest i)) ∈
        realCarrier κ :=
    (realPoint_mem_realCarrier_iff κ _).mpr
      (κ.onCut_of_step_right h1)
  have hcontactExists :
      toReal (vertexAt Q.first Q.rest i) ∈ Set.range c := by
    rw [hrange, hprefix i le_rfl]
    simpa only [pointToReal_ofPosition] using hpoint
  obtain ⟨w, hw⟩ := hcontactExists
  have hgerm :
      ∀ r : ℝ, 0 < r → r < 1 →
        AffineMap.lineMap
            (toReal (vertexAt Q.first Q.rest i))
            (toReal (vertexAt Q.first Q.rest (i + 1))) r ∈
          RealStrictLeft κ := by
    intro r hr hr1
    simpa only [pointToReal_ofPosition, hprefix i le_rfl] using
      appendixB_outgoingTurnOrder_left_germ
        κ hux hxy hxq h1 h2 horder r hr hr1
  have hA : RealStrictLeft κ ⊆ (Set.range c)ᶜ := by
    intro x hx
    rcases hx with ⟨hoff, _⟩
    rw [hrange]
    exact hoff
  refine ⟨i, hi0, hiP, hiQ, w, ?_, ?_⟩
  · apply
      (curveTurnsLeft_iff_real κ c (Printed.E Q.first Q.rest)
        hrange hd0 hd1 xL
        ((i : ℝ) / (Q.rest.length : ℝ)) w haL).mpr
    exact Printed.E_turnsFromInto_of_germ Q.first Q.rest
      ⟨i, hiQ⟩ hw hgerm hA
  · apply
      (curveTurnsLeft_iff_real κ c (Printed.EUnit Q.first Q.rest)
        hrange hd0 hd1 xL (i : ℝ) w haL).mpr
    exact Printed.EUnit_turnsFromInto_of_germ Q.first Q.rest
      ⟨i, hiQ⟩ hw hgerm hA

/-! ## Definition 14 consistency from the abstract grid-qualified input -/

/-- Caller-facing right-turn consistency. No cut, carrier equality, local
cut steps, contact parameter, or affine-departure hypothesis is an input. -/
theorem definition14_right_of_finitePath
    (c : ℝ → Plane)
    (hc : SimpleInfiniteAlmostVertical c)
    (hgrid : HasIntegralDefinition12Witness c)
    (P Q : SimpleLatticePolyline)
    (hcontains :
      OrientedCurveContains c (Printed.E P.first P.rest))
    (hturn : FinitePathTurnsRight P Q)
    (xR : ℝ) (hR : ∀ t : ℝ, (c t).1 < xR) :
    ∃ i : ℕ,
      0 < i ∧ i < P.rest.length ∧ i < Q.rest.length ∧
        ∃ w : ℝ,
          CurveTurnsRight c (Printed.E Q.first Q.rest) xR
            ((i : ℝ) / (Q.rest.length : ℝ)) w ∧
          CurveTurnsRight c (Printed.EUnit Q.first Q.rest) xR
            (i : ℝ) w := by
  obtain ⟨κ, e, hd0, hd1, hrealize, _hrange⟩ :=
    simpleInfiniteAlmostVertical_integral_converse c hc hgrid
  exact finitePath_right_turn_consistency
    κ hd0 hd1 c e hrealize P Q hcontains hturn xR hR

/-- The corresponding left-turn assertion, with both printed clocks. -/
theorem definition14_left_of_finitePath
    (c : ℝ → Plane)
    (hc : SimpleInfiniteAlmostVertical c)
    (hgrid : HasIntegralDefinition12Witness c)
    (P Q : SimpleLatticePolyline)
    (hcontains :
      OrientedCurveContains c (Printed.E P.first P.rest))
    (hturn : FinitePathTurnsLeft P Q)
    (xL : ℝ) (hL : ∀ t : ℝ, xL < (c t).1) :
    ∃ i : ℕ,
      0 < i ∧ i < P.rest.length ∧ i < Q.rest.length ∧
        ∃ w : ℝ,
          CurveTurnsLeft c (Printed.E Q.first Q.rest) xL
            ((i : ℝ) / (Q.rest.length : ℝ)) w ∧
          CurveTurnsLeft c (Printed.EUnit Q.first Q.rest) xL
            (i : ℝ) w := by
  obtain ⟨κ, e, hd0, hd1, hrealize, _hrange⟩ :=
    simpleInfiniteAlmostVertical_integral_converse c hc hgrid
  exact finitePath_left_turn_consistency
    κ hd0 hd1 c e hrealize P Q hcontains hturn xL hL

end

end Tile.Geometry.RealPlane
