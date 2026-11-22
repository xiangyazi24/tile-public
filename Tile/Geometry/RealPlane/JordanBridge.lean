/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.RealPlane.Jordan
import Tile.Geometry.RealPlane.PolyPath
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Jordan bridge for the product real plane

Compiled by the controller (lean/mrw20-real, 35 theorems, standard axioms); draft Pro the source
analysis, fixes: namespace alias, Homeomorph.image_symm, ContinuousLinearMap.lipschitz, two
bounded-image rewrites.

The project's geometric real plane is `Plane = ℝ × ℝ`, with the product/sup norm.  The
vendored Schoenflies development uses
`Schoenflies.Plane = EuclideanSpace ℝ (Fin 2)`, with the Euclidean norm.  The two carriers
are continuously linearly equivalent.  The bridge transports the exact vendored loop
predicate and all clauses of `Schoenflies.IsSeparating` back to `ℝ × ℝ`.
-/

namespace Tile
namespace Geometry
namespace RealPlane

open Function Set Topology unitInterval



/-! ## The canonical pair/Euclidean equivalence -/

/-- The canonical continuous linear equivalence

`(x,y) ↦ !₂[x,y]`.

It first identifies the pair with `Fin 2 → ℝ`, then equips that function with the `L²`
norm used by `EuclideanSpace`. -/
noncomputable def toJordanLinear : Plane ≃L[ℝ] Schoenflies.Plane :=
  (ContinuousLinearEquiv.piFinTwo ℝ (fun _ : Fin 2 => ℝ)).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm

/-- The homeomorphism underlying `toJordanLinear`. -/
noncomputable def toJordan : Plane ≃ₜ Schoenflies.Plane :=
  toJordanLinear.toHomeomorph

@[simp]
theorem toJordan_apply_zero (p : Plane) : toJordan p 0 = p.1 := by
  rcases p with ⟨x, y⟩
  simp [toJordan, toJordanLinear]

@[simp]
theorem toJordan_apply_one (p : Plane) : toJordan p 1 = p.2 := by
  rcases p with ⟨x, y⟩
  simp [toJordan, toJordanLinear]

@[simp]
theorem toJordan_pair (x y : ℝ) :
    toJordan (x, y) = Schoenflies.Plane.mk x y := by
  ext i
  fin_cases i <;> simp [toJordan, toJordanLinear, Schoenflies.Plane.mk]

@[simp]
theorem toJordan_symm_apply (q : Schoenflies.Plane) :
    toJordan.symm q = (q 0, q 1) := by
  simp [toJordan, toJordanLinear]

@[simp]
theorem toJordan_symm_mk (x y : ℝ) :
    toJordan.symm (Schoenflies.Plane.mk x y) = (x, y) := by
  simp [Schoenflies.Plane.mk]

@[simp]
theorem preimage_image_toJordan (s : Set Plane) :
    toJordan ⁻¹' (toJordan '' s) = s :=
  toJordan.preimage_image s

@[simp]
theorem image_preimage_toJordan (s : Set Schoenflies.Plane) :
    toJordan '' (toJordan ⁻¹' s) = s :=
  toJordan.image_preimage s

@[simp]
theorem symm_image_image_toJordan (s : Set Plane) :
    toJordan.symm '' (toJordan '' s) = s := by
  calc
    toJordan.symm '' (toJordan '' s) =
        toJordan ⁻¹' (toJordan '' s) := by rw [toJordan.image_symm]
    _ = s := preimage_image_toJordan s

@[simp]
theorem image_symm_image_toJordan (s : Set Schoenflies.Plane) :
    toJordan '' (toJordan.symm '' s) = s := by
  calc
    toJordan '' (toJordan.symm '' s) =
        toJordan '' (toJordan ⁻¹' s) := by rw [toJordan.image_symm]
    _ = s := image_preimage_toJordan s

/-- One half of norm equivalence. -/
theorem norm_toJordan_le (p : Plane) :
    ‖toJordan p‖ ≤
      ‖(toJordanLinear : Plane →L[ℝ] Schoenflies.Plane)‖ * ‖p‖ := by
  simpa [toJordan] using
    ContinuousLinearMap.le_opNorm
      (toJordanLinear : Plane →L[ℝ] Schoenflies.Plane) p

/-- The inverse half of norm equivalence. -/
theorem norm_le_toJordan (p : Plane) :
    ‖p‖ ≤
      ‖(toJordanLinear.symm : Schoenflies.Plane →L[ℝ] Plane)‖ * ‖toJordan p‖ := by
  have h := ContinuousLinearMap.le_opNorm
    (toJordanLinear.symm : Schoenflies.Plane →L[ℝ] Plane) (toJordan p)
  simpa [toJordan] using h

/-- A bounded set has bounded image under the bridge. -/
theorem isBounded_image_toJordan {s : Set Plane}
    (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (toJordan '' s) := by
  simpa [toJordan] using
    (ContinuousLinearMap.lipschitz
      (toJordanLinear : Plane →L[ℝ] Schoenflies.Plane)).isBounded_image hs

/-- A bounded set has bounded image under the inverse bridge. -/
theorem isBounded_image_toJordan_symm {s : Set Schoenflies.Plane}
    (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (toJordan.symm '' s) := by
  simpa [toJordan] using
    (ContinuousLinearMap.lipschitz
      (toJordanLinear.symm : Schoenflies.Plane →L[ℝ] Plane)).isBounded_image hs

/-- Boundedness is preserved and reflected by `toJordan`. -/
theorem isBounded_image_toJordan_iff (s : Set Plane) :
    Bornology.IsBounded (toJordan '' s) ↔ Bornology.IsBounded s := by
  constructor
  · intro hs
    have h := isBounded_image_toJordan_symm hs
    rwa [symm_image_image_toJordan] at h
  · exact isBounded_image_toJordan

/-- Boundedness is preserved and reflected by the inverse map. -/
theorem isBounded_image_toJordan_symm_iff (s : Set Schoenflies.Plane) :
    Bornology.IsBounded (toJordan.symm '' s) ↔ Bornology.IsBounded s := by
  constructor
  · intro hs
    have h := isBounded_image_toJordan hs
    rwa [image_symm_image_toJordan] at h
  · exact isBounded_image_toJordan_symm

/-- Preimages under the bridge preserve and reflect boundedness. -/
theorem isBounded_preimage_toJordan_iff (s : Set Schoenflies.Plane) :
    Bornology.IsBounded (toJordan ⁻¹' s) ↔ Bornology.IsBounded s := by
  simpa only [toJordan.image_symm] using
    isBounded_image_toJordan_symm_iff s

/-! ## Exact transport of the vendored loop predicate -/

/-- Exact transport of `Schoenflies.IsLoop`.

There is deliberately no condition on `f t` for `t < 0` or `1 < t`: the vendored predicate
only asks for continuity on `I = [0,1]`, equality of the endpoint values, and injectivity on
`Ico 0 1 = [0,1)`. -/
theorem isLoop_toJordan_iff (f : ℝ → Plane) :
    Schoenflies.IsLoop (toJordan ∘ f) ↔
      ContinuousOn f I ∧ f 0 = f 1 ∧ InjOn f (Ico 0 1) := by
  constructor
  · intro h
    refine ⟨(toJordan.comp_continuousOn_iff f I).mp h.continuousOn,
      toJordan.injective h.closes, ?_⟩
    intro x hx y hy hxy
    exact h.injOn hx hy (congrArg toJordan hxy)
  · rintro ⟨hcont, hclose, hinj⟩
    refine
      { continuousOn := (toJordan.comp_continuousOn_iff f I).mpr hcont
        closes := congrArg toJordan hclose
        injOn := ?_ }
    intro x hx y hy hxy
    exact hinj hx hy (toJordan.injective hxy)

/-! ## MRW20 Theorem 2.2 on `ℝ × ℝ` -/

/-- **MRW20 Theorem 2.2 / the Jordan curve theorem on the project plane.**

A continuous closed curve that is injective on `[0,1)` separates its image complement into
exactly two connected open components.  `U` is bounded, `V` is unbounded, and the image of
the curve is the frontier of both.  The final clause says that every connected component of
the complement is exactly one of these two sets.

This is the repaired reading used by `Tile.MRW20.RealPlane.Jordan`: it does not select the
paper's potentially-on-curve reference points. -/
theorem jordan_curve_theorem_plane
    (f : ℝ → Plane)
    (hf :
      ContinuousOn f I ∧
      f 0 = f 1 ∧
      InjOn f (Ico 0 1)) :
    ∃ U V : Set Plane,
      (f '' I)ᶜ = U ∪ V ∧
      Disjoint U V ∧
      IsOpen U ∧
      IsOpen V ∧
      IsConnected U ∧
      IsConnected V ∧
      Bornology.IsBounded U ∧
      ¬ Bornology.IsBounded V ∧
      frontier U = f '' I ∧
      frontier V = f '' I ∧
      ∀ x ∈ (f '' I)ᶜ,
        connectedComponentIn (f '' I)ᶜ x = U ∨
          connectedComponentIn (f '' I)ᶜ x = V := by
  let C : Set Plane := f '' I
  change ∃ U V : Set Plane,
    Cᶜ = U ∪ V ∧
    Disjoint U V ∧
    IsOpen U ∧
    IsOpen V ∧
    IsConnected U ∧
    IsConnected V ∧
    Bornology.IsBounded U ∧
    ¬ Bornology.IsBounded V ∧
    frontier U = C ∧
    frontier V = C ∧
    ∀ x ∈ Cᶜ,
      connectedComponentIn Cᶜ x = U ∨
        connectedComponentIn Cᶜ x = V

  let J : Set Schoenflies.Plane := toJordan '' C

  have hJ : Schoenflies.IsJordanCurve J := by
    refine ⟨toJordan ∘ f, (isLoop_toJordan_iff f).2 hf, ?_⟩
    calc
      (toJordan ∘ f) '' I = toJordan '' (f '' I) :=
        (Set.image_image toJordan f I).symm
      _ = J := by rfl

  have hsep : Schoenflies.IsSeparating J :=
    Tile.MRW20.RealPlane.theorem_2_2 hJ

  let U : Set Plane := toJordan ⁻¹' Schoenflies.inside J
  let V : Set Plane := toJordan ⁻¹' Schoenflies.outside J

  have hmem (x : Plane) : x ∈ Cᶜ ↔ toJordan x ∈ Jᶜ := by
    simp only [Set.mem_compl_iff, J]
    constructor
    · intro hx himage
      rcases himage with ⟨z, hz, hzx⟩
      have hzx' : z = x := toJordan.injective hzx
      exact hx (hzx' ▸ hz)
    · intro hx hxc
      exact hx ⟨x, hxc, rfl⟩

  have himage_compl : toJordan '' Cᶜ = Jᶜ := by
    calc
      toJordan '' Cᶜ = (toJordan '' C)ᶜ := toJordan.image_compl C
      _ = Jᶜ := by rfl

  have hcompl : Cᶜ = U ∪ V := by
    ext x
    rw [hmem x]
    change toJordan x ∈ Jᶜ ↔
      toJordan x ∈ Schoenflies.inside J ∨ toJordan x ∈ Schoenflies.outside J
    have h := Set.ext_iff.mp (Schoenflies.inside_union_outside J) (toJordan x)
    simpa only [Set.mem_union] using h.symm

  have hdisjoint : Disjoint U V := by
    rw [Set.disjoint_left]
    intro x hxU hxV
    change toJordan x ∈ Schoenflies.inside J at hxU
    change toJordan x ∈ Schoenflies.outside J at hxV
    exact
      (Set.disjoint_left.1 (Schoenflies.disjoint_inside_outside (C := J))) hxU hxV

  have hopenU : IsOpen U := by
    change IsOpen (toJordan ⁻¹' Schoenflies.inside J)
    exact hsep.isOpen_inside.preimage toJordan.continuous

  have hopenV : IsOpen V := by
    change IsOpen (toJordan ⁻¹' Schoenflies.outside J)
    exact hsep.isOpen_outside.preimage toJordan.continuous

  have hconnectedU : IsConnected U := by
    change IsConnected (toJordan ⁻¹' Schoenflies.inside J)
    exact (toJordan.isConnected_preimage (s := Schoenflies.inside J)).2
      hsep.isConnected_inside

  have hconnectedV : IsConnected V := by
    change IsConnected (toJordan ⁻¹' Schoenflies.outside J)
    exact (toJordan.isConnected_preimage (s := Schoenflies.outside J)).2
      hsep.isConnected_outside

  have hboundedU : Bornology.IsBounded U := by
    change Bornology.IsBounded (toJordan ⁻¹' Schoenflies.inside J)
    exact (isBounded_preimage_toJordan_iff (Schoenflies.inside J)).2
      hsep.isBounded_inside

  have hunboundedV : ¬ Bornology.IsBounded V := by
    intro hV
    apply hsep.not_isBounded_outside
    exact (isBounded_preimage_toJordan_iff (Schoenflies.outside J)).1 hV

  have hfrontierU : frontier U = C := by
    calc
      frontier U = toJordan ⁻¹' frontier (Schoenflies.inside J) := by
        symm
        simpa [U] using toJordan.preimage_frontier (Schoenflies.inside J)
      _ = toJordan ⁻¹' J := by rw [hsep.frontier_inside]
      _ = C := by simpa [J] using preimage_image_toJordan C

  have hfrontierV : frontier V = C := by
    calc
      frontier V = toJordan ⁻¹' frontier (Schoenflies.outside J) := by
        symm
        simpa [V] using toJordan.preimage_frontier (Schoenflies.outside J)
      _ = toJordan ⁻¹' J := by rw [hsep.frontier_outside]
      _ = C := by simpa [J] using preimage_image_toJordan C

  have hcomponent : ∀ x ∈ Cᶜ,
      connectedComponentIn Cᶜ x = U ∨
        connectedComponentIn Cᶜ x = V := by
    intro x hx
    have hxJ : toJordan x ∈ Jᶜ := (hmem x).1 hx
    have hxJ' : toJordan x ∉ J := hxJ

    have hcomponent_image :
        toJordan '' connectedComponentIn Cᶜ x =
          connectedComponentIn Jᶜ (toJordan x) := by
      have h := toJordan.image_connectedComponentIn hx
      rw [himage_compl] at h
      exact h

    have hcomponent_preimage :
        connectedComponentIn Cᶜ x =
          toJordan ⁻¹' connectedComponentIn Jᶜ (toJordan x) := by
      calc
        connectedComponentIn Cᶜ x =
            toJordan ⁻¹' (toJordan '' connectedComponentIn Cᶜ x) := by
          symm
          exact preimage_image_toJordan _
        _ = toJordan ⁻¹' connectedComponentIn Jᶜ (toJordan x) := by
          rw [hcomponent_image]

    have hregion := hsep.isRegionOf_connectedComponentIn hxJ'
    unfold Schoenflies.IsRegionOf at hregion
    rcases hregion with hinside | houtside
    · left
      calc
        connectedComponentIn Cᶜ x =
            toJordan ⁻¹' connectedComponentIn Jᶜ (toJordan x) :=
          hcomponent_preimage
        _ = toJordan ⁻¹' Schoenflies.inside J := by rw [hinside]
        _ = U := rfl
    · right
      calc
        connectedComponentIn Cᶜ x =
            toJordan ⁻¹' connectedComponentIn Jᶜ (toJordan x) :=
          hcomponent_preimage
        _ = toJordan ⁻¹' Schoenflies.outside J := by rw [houtside]
        _ = V := rfl

  exact ⟨U, V, hcompl, hdisjoint, hopenU, hopenV,
    hconnectedU, hconnectedV, hboundedU, hunboundedV,
    hfrontierU, hfrontierV, hcomponent⟩

/-! ## A four-segment unit-square example -/

/-- The affine normalization `[-1,1]² → [0,1]²`. -/
noncomputable def normalizeSquare : Plane ≃ₜ Plane where
  toFun p := ((p.1 + 1) / 2, (p.2 + 1) / 2)
  invFun p := (2 * p.1 - 1, 2 * p.2 - 1)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv p := by ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem normalizeSquare_apply (p : Plane) :
    normalizeSquare p = ((p.1 + 1) / 2, (p.2 + 1) / 2) := rfl

@[simp]
theorem normalizeSquare_symm_apply (p : Plane) :
    normalizeSquare.symm p = (2 * p.1 - 1, 2 * p.2 - 1) := rfl

/-- Send the vendored model square `[-1,1]²` to the ordinary unit square in the pair plane. -/
noncomputable def modelToUnit : Schoenflies.Plane ≃ₜ Plane :=
  toJordan.symm.trans normalizeSquare

@[simp]
theorem modelToUnit_apply_fst (q : Schoenflies.Plane) :
    (modelToUnit q).1 = (q 0 + 1) / 2 := by
  simp [modelToUnit]

@[simp]
theorem modelToUnit_apply_snd (q : Schoenflies.Plane) :
    (modelToUnit q).2 = (q 1 + 1) / 2 := by
  simp [modelToUnit]

/-- The affine image of the vendored closed model square. -/
noncomputable def unitSquare : Set Plane :=
  modelToUnit '' Schoenflies.Plane.closedSquare 0 1

/-- Membership in `unitSquare` is exactly coordinatewise membership in `[0,1]`. -/
theorem mem_unitSquare_iff (p : Plane) :
    p ∈ unitSquare ↔ p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hsup := Schoenflies.mem_closedSquare_zero_one.mp hq
    have hzero : |q 0| ≤ 1 :=
      (Schoenflies.Plane.abs_zero_le_supNorm q).trans hsup
    have hone : |q 1| ≤ 1 :=
      (Schoenflies.Plane.abs_one_le_supNorm q).trans hsup
    have hzero' : -1 ≤ q 0 ∧ q 0 ≤ 1 := (abs_le).mp hzero
    have hone' : -1 ≤ q 1 ∧ q 1 ≤ 1 := (abs_le).mp hone
    constructor
    · change 0 ≤ (modelToUnit q).1 ∧ (modelToUnit q).1 ≤ 1
      rw [modelToUnit_apply_fst]
      constructor <;> linarith
    · change 0 ≤ (modelToUnit q).2 ∧ (modelToUnit q).2 ≤ 1
      rw [modelToUnit_apply_snd]
      constructor <;> linarith
  · rintro ⟨hpzero, hpone⟩
    change 0 ≤ p.1 ∧ p.1 ≤ 1 at hpzero
    change 0 ≤ p.2 ∧ p.2 ≤ 1 at hpone
    let q : Schoenflies.Plane := toJordan (normalizeSquare.symm p)
    refine ⟨q, ?_, ?_⟩
    · apply Schoenflies.mem_closedSquare_zero_one.mpr
      unfold Schoenflies.Plane.supNorm
      apply max_le
      · have hqzero : q 0 = 2 * p.1 - 1 := by simp [q]
        rw [hqzero, abs_le]
        constructor <;> linarith
      · have hqone : q 1 = 2 * p.2 - 1 := by simp [q]
        rw [hqone, abs_le]
        constructor <;> linarith
    · simp [q, modelToUnit]

/-- The affine image really is the product interval `[0,1] × [0,1]`. -/
theorem unitSquare_eq_prod :
    unitSquare = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  ext p
  simpa only [Set.mem_prod] using mem_unitSquare_iff p

/-- The boundary of the ordinary unit square. -/
noncomputable def unitSquareBoundary : Set Plane :=
  frontier unitSquare

/-- The vendored model curve maps exactly to the unit-square boundary. -/
theorem modelCurve_image_eq_unitSquareBoundary :
    modelToUnit '' Schoenflies.modelCurve = unitSquareBoundary := by
  unfold unitSquareBoundary unitSquare
  rw [Schoenflies.modelCurve_eq_frontier]
  exact modelToUnit.image_frontier _

/-- A named parametrization of the vendored four-segment model square. -/
noncomputable def modelSquareLoop : ℝ → Schoenflies.Plane :=
  Classical.choose Schoenflies.isJordanCurve_modelCurve

/-- The chosen model-square parametrization is a loop. -/
theorem modelSquareLoop_isLoop : Schoenflies.IsLoop modelSquareLoop :=
  (Classical.choose_spec Schoenflies.isJordanCurve_modelCurve).1

/-- Its image on `[0,1]` is the four-sided model curve. -/
theorem modelSquareLoop_image :
    modelSquareLoop '' I = Schoenflies.modelCurve :=
  (Classical.choose_spec Schoenflies.isJordanCurve_modelCurve).2

/-- The corresponding traversal of the ordinary unit-square boundary. -/
noncomputable def unitSquareLoop : ℝ → Plane :=
  modelToUnit ∘ modelSquareLoop

/-- The unit-square traversal satisfies exactly the hypotheses of
`jordan_curve_theorem_plane`.  Its values outside `[0,1]` remain irrelevant. -/
theorem unitSquareLoop_hypothesis :
    ContinuousOn unitSquareLoop I ∧
      unitSquareLoop 0 = unitSquareLoop 1 ∧
      InjOn unitSquareLoop (Ico 0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · change ContinuousOn (modelToUnit ∘ modelSquareLoop) I
    exact (modelToUnit.comp_continuousOn_iff modelSquareLoop I).2
      modelSquareLoop_isLoop.continuousOn
  · change modelToUnit (modelSquareLoop 0) = modelToUnit (modelSquareLoop 1)
    exact congrArg modelToUnit modelSquareLoop_isLoop.closes
  · intro s hs t ht hst
    apply modelSquareLoop_isLoop.injOn hs ht
    apply modelToUnit.injective
    exact hst

/-- The chosen traversal has exactly the unit-square boundary as its image. -/
theorem unitSquareLoop_image :
    unitSquareLoop '' I = unitSquareBoundary := by
  calc
    unitSquareLoop '' I = modelToUnit '' (modelSquareLoop '' I) := by
      simpa [unitSquareLoop] using
        (Set.image_image modelToUnit modelSquareLoop I).symm
    _ = modelToUnit '' Schoenflies.modelCurve := by rw [modelSquareLoop_image]
    _ = unitSquareBoundary := modelCurve_image_eq_unitSquareBoundary

/-- Direct verification that the transported unit-square traversal is a vendored loop. -/
theorem unitSquareLoop_toJordan_isLoop :
    Schoenflies.IsLoop (toJordan ∘ unitSquareLoop) :=
  (isLoop_toJordan_iff unitSquareLoop).2 unitSquareLoop_hypothesis

/-- Non-vacuity: Theorem 2.2 applied to the four-segment unit-square boundary. -/
theorem unitSquare_jordan_curve_theorem :
    ∃ U V : Set Plane,
      unitSquareBoundaryᶜ = U ∪ V ∧
      Disjoint U V ∧
      IsOpen U ∧
      IsOpen V ∧
      IsConnected U ∧
      IsConnected V ∧
      Bornology.IsBounded U ∧
      ¬ Bornology.IsBounded V ∧
      frontier U = unitSquareBoundary ∧
      frontier V = unitSquareBoundary ∧
      ∀ x ∈ unitSquareBoundaryᶜ,
        connectedComponentIn unitSquareBoundaryᶜ x = U ∨
          connectedComponentIn unitSquareBoundaryᶜ x = V := by
  have h := jordan_curve_theorem_plane unitSquareLoop unitSquareLoop_hypothesis
  rw [unitSquareLoop_image] at h
  exact h

end RealPlane
end Geometry
end Tile
