/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.PrefixGeometry
public import Mathlib.Data.List.Chain

@[expose] public section


/-! Unit adjacency for symbolic source polylines. Integer segment lengths
are unrestricted; source control flags do not enter this layer. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.PrefixAdjacency
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Delay.PrefixGeometry

/-- Two source points differ by exactly one unit on exactly one axis. -/
def Adjacent (a b : Pt) : Prop :=
  (a.2 = b.2 ∧ (a.1+1 = b.1 ∨ b.1+1 = a.1)) ∨
  (a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ (a.2.1+1 = b.2.1 ∨ b.2.1+1 = a.2.1)) ∨
  (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ (a.2.2+1 = b.2.2 ∨ b.2.2+1 = a.2.2))

/-- Successive values of an indexed unit walk form a chain, including its
zeroth point. This is independent of how long the interpolation runs. -/
theorem indexed_chain (f : Nat → Pt) (n : Nat)
    (hstep : ∀ i, i < n → Adjacent (f i) (f (i+1))) :
    List.IsChain Adjacent (f 0 :: (List.range n).map (fun i => f (i+1))) := by
  have h : List.IsChain Adjacent ((List.range (n+1)).map f) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact hstep i (by omega)
  simpa only [List.range_succ_eq_map, List.map_cons, List.map_map,
    Function.comp_def, Nat.succ_eq_add_one] using h

theorem x_chain (a : Pt) (e : Int) (he : e = 1 ∨ e = -1) (n : Nat) :
    List.IsChain Adjacent
      (a :: (List.range n).map (fun i => (a.1+e*((i+1 : Nat):Int),a.2.1,a.2.2))) := by
  have h := indexed_chain (fun i => (a.1+e*(i:Int),a.2.1,a.2.2)) n (by
    intro i hi
    rcases he with rfl | rfl <;> simp [Adjacent] <;> omega)
  simpa using h

theorem y_chain (a : Pt) (e : Int) (he : e = 1 ∨ e = -1) (n : Nat) :
    List.IsChain Adjacent
      (a :: (List.range n).map (fun i => (a.1,a.2.1+e*((i+1 : Nat):Int),a.2.2))) := by
  have h := indexed_chain (fun i => (a.1,a.2.1+e*(i:Int),a.2.2)) n (by
    intro i hi
    rcases he with rfl | rfl <;> simp [Adjacent] <;> omega)
  simpa using h

theorem z_chain (a : Pt) (e : Int) (he : e = 1 ∨ e = -1) (n : Nat) :
    List.IsChain Adjacent
      (a :: (List.range n).map (fun i => (a.1,a.2.1,a.2.2+e*((i+1 : Nat):Int)))) := by
  have h := indexed_chain (fun i => (a.1,a.2.1,a.2.2+e*(i:Int))) n (by
    intro i hi
    rcases he with rfl | rfl <;> simp [Adjacent] <;> omega)
  simpa using h

/-- Every source axis interpolation is a unit walk from its source. -/
theorem axisSegment_chain (a b : Pt) : List.IsChain Adjacent (a :: axisSegment a b) := by
  simp only [axisSegment]
  split
  · exact x_chain a _ (by split_ifs <;> simp) _
  · split
    · exact y_chain a _ (by split_ifs <;> simp) _
    · exact z_chain a _ (by split_ifs <;> simp) _

/-- A finite indexed line ends at its final index. -/
theorem indexed_last (f : Nat → Pt) (n : Nat) :
    (f 0 :: (List.range n).map (fun i => f (i+1))).getLast? = some (f n) := by
  have h : f 0 :: (List.range n).map (fun i => f (i+1)) =
      (List.range (n+1)).map f := by
    simp [List.range_succ_eq_map, List.map_map, Function.comp_def]
  rw [h]
  simp [List.getLast?_map, List.getLast?_range]

/-- Signed interpolation traverses the entire endpoint difference. -/
theorem step_endpoint (a b : Int) :
    a + (if 0 < b-a then 1 else -1) * ((b-a).natAbs : Int) = b := by
  by_cases hp : 0 < b-a
  · rw [if_pos hp, one_mul, Int.natAbs_of_nonneg (by omega)]
    omega
  · rw [if_neg hp, neg_one_mul, ← Int.natAbs_neg,
      Int.natAbs_of_nonneg (by omega)]
    omega

/-- Source corners are aligned when at least two coordinates agree. -/
def Aligned (a b : Pt) : Prop :=
  (a.1 = b.1 ∧ a.2.1 = b.2.1) ∨
  (a.1 = b.1 ∧ a.2.2 = b.2.2) ∨
  (a.2.1 = b.2.1 ∧ a.2.2 = b.2.2)

/-- Unlike arbitrary corner pairs, aligned corners interpolate to their
stated destination; this is the seam condition for polyline composition. -/
theorem axisSegment_last (a b : Pt) (ha : Aligned a b) :
    (a :: axisSegment a b).getLast? = some b := by
  simp only [axisSegment, bne_iff_ne]
  split
  next hx =>
    have hy : a.2.1 = b.2.1 := by unfold Aligned at ha; omega
    have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
    have h := indexed_last
      (fun i => (a.1+(if 0 < b.1-a.1 then 1 else -1)*(i:Int),a.2.1,a.2.2))
      (b.1-a.1).natAbs
    simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
    rw [step_endpoint] at h
    have hrest : a.2 = b.2 := Prod.ext hy hz
    simpa only [hrest, Prod.eta] using h
  next hx =>
    split
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
      have h := indexed_last
        (fun i => (a.1,a.2.1+(if 0 < b.2.1-a.2.1 then 1 else -1)*(i:Int),a.2.2))
        (b.2.1-a.2.1).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hz, Prod.eta] using h
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hy0 : a.2.1 = b.2.1 := by omega
      have h := indexed_last
        (fun i => (a.1,a.2.1,a.2.2+(if 0 < b.2.2-a.2.2 then 1 else -1)*(i:Int)))
        (b.2.2-a.2.2).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hy0, Prod.eta] using h

private theorem polyline_cons_head (a : Pt) (xs : List Pt) :
    polyline (a :: xs) = a :: (polyline (a :: xs)).tail := by
  cases xs <;> simp [polyline, List.cons_append]

/-- Alignment at source corners makes the concatenation of their axis
interpolations a unit walk. Shared segment endpoints are included only once. -/
theorem polyline_chain (xs : List Pt) (h : List.IsChain Aligned xs) :
    List.IsChain Adjacent (polyline xs) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => exact .singleton a
    | cons b rest =>
      obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp h
      obtain ⟨pre, hp⟩ := List.getLast?_eq_some_iff.mp (axisSegment_last a b hab)
      change List.IsChain Adjacent ((a :: axisSegment a b) ++ (polyline (b :: rest)).drop 1)
      rw [hp, List.append_assoc, List.singleton_append, List.drop_one]
      apply List.isChain_split.mpr
      constructor
      · rw [← hp]
        exact axisSegment_chain a b
      · rw [← polyline_cons_head]
        exact ih hr

private theorem head_tail_last (b : Pt) (xs : List Pt) (h : xs.head? = some b) :
    ((xs.drop 1).getLast?).or (some b) = xs.getLast? := by
  cases xs with
  | nil => simp at h
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst a
    cases rest <;> rfl

/-- Aligned interpolation preserves the last source corner. -/
theorem polyline_last (xs : List Pt) (h : List.IsChain Aligned xs) :
    (polyline xs).getLast? = xs.getLast? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp h
      change ((a :: axisSegment a b) ++ (polyline (b :: rest)).drop 1).getLast? = _
      rw [List.getLast?_append, axisSegment_last a b hab,
        head_tail_last b (polyline (b :: rest)) (by cases rest <;> rfl)]
      simpa only [List.getLast?_cons_cons] using ih hr

/-- A nonfinal excursion's symbolic corners are aligned, including the
optional first-pass detour. No held-bit cases are needed. -/
theorem continuing_aligned (v : Int) (bit first : Bool) :
    List.IsChain Aligned (Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31
        0 v bit first false) := by
  by_cases hf : first = true
  · simp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners, hf,
      List.isChain_cons_cons, Aligned]
  · simp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners, hf,
      List.isChain_cons_cons, Aligned]

/-- The nonfinal excursion joins the common reset tail at its height-one
endpoint; dropping the shared endpoint preserves unit adjacency. -/
theorem continuing_chain (v : Int) (bit first : Bool) :
    List.IsChain Adjacent
      (polyline (Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0 v bit
          first false) ++
       (Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints 31 0 true).drop 1) := by
  have he := polyline_chain _ (continuing_aligned v bit first)
  have ht : List.IsChain Adjacent (Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints
      31 0 true) := by
    apply polyline_chain
    simp [List.isChain_cons_cons, Aligned]
  apply he.append (ht.drop 1)
  have hl := polyline_last _ (continuing_aligned v bit first)
  have hc : (Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0 v bit
      first false).getLast? =
      some (31,2,1) := by
    by_cases hf : first = true <;>
      simp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners, hf]
  rw [hc] at hl
  rw [hl]
  intro x hx y hy
  have hx' : (31,2,1) = x := by simpa using hx
  have hy' : (31,2,2) = y := by
    simpa [Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints, polyline, axisSegment,
        List.range_succ_eq_map] using hy
  subst x; subst y
  norm_num [Adjacent]

/-- The source final excursion has aligned corners at every symbolic
deposit height. No phase or height is specialized. -/
theorem final_excursion_chain (v : Int) :
    List.IsChain Adjacent
      (polyline (Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0 v true
          false true)) := by
  apply polyline_chain
  simp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
      List.isChain_cons_cons, Aligned]

/-- A unit coordinate edge has the expected physical neighbor and the
opposite receiving face. This connects symbolic walks to route checking. -/
theorem adjacent_geometry (a b : Pt) (h : Adjacent a b) :
    Tile.ATAM.nbr (Tile.Construction.Passes.Delay.StageGeometry.pointPosition a) (toward a b) =
      Tile.Construction.Passes.Delay.StageGeometry.pointPosition b ∧
    toward b a = (toward a b).opposite := by
  rcases a with ⟨ax,ay,az⟩
  rcases b with ⟨bx,byy,bz⟩
  simp only [Adjacent, Prod.mk.injEq] at h
  rcases h with ⟨⟨hy,hz⟩,hx | hx⟩ | ⟨hx,hz,hy | hy⟩ | ⟨hx,hy,hz | hz⟩
  all_goals subst_vars
  all_goals simp only [toward]
  all_goals split_ifs <;> try omega
  all_goals constructor
  all_goals first
  | (ext i
     fin_cases i <;>
       simp (disch := omega) [toward, Tile.Construction.Passes.Delay.StageGeometry.pointPosition,
         Tile.Checker.TreeStock.pos, Tile.ATAM.nbr,
         Tile.Geometry.Position.translate, Tile.Geometry.Direction.step,
         Tile.Checker.TreeStock.xp, Tile.Checker.TreeStock.xm,
         Tile.Checker.TreeStock.yp, Tile.Checker.TreeStock.ym,
         Tile.Checker.TreeStock.zp, Tile.Checker.TreeStock.zm,
         Tile.Geometry.AxisSign.coefficient] <;> omega)
  | (simp (disch := omega) [toward, Tile.Geometry.Direction.opposite,
       Tile.Checker.TreeStock.xp, Tile.Checker.TreeStock.xm,
       Tile.Checker.TreeStock.yp, Tile.Checker.TreeStock.ym,
       Tile.Checker.TreeStock.zp, Tile.Checker.TreeStock.zm,
       Tile.Geometry.AxisSign.opposite])

/-- Every reachable key selects a unit-adjacent prefix. The final-key
invariant removes the only potentially diagonal source corner pair. -/
theorem prefixPoints_chain (s : Tile.Construction.Passes.Delay.Control.DState) :
    List.IsChain Adjacent
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0
          (Tile.Construction.Passes.Delay.Control.keyOf s)) := by
  cases hk : Tile.Construction.Passes.Delay.Control.keyOf s with
  | dormant => exact .nil
  | idle ph =>
    apply polyline_chain
    simp [List.isChain_cons_cons, Aligned]
  | deposit ph bit first final =>
    have hc := Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions s ph bit first
        final hk
    by_cases hf : final = true
    · obtain ⟨hb,hfirst⟩ := hc.2.2.2 hf
      subst final; subst bit; subst first
      simpa only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints, ↓reduceIte,
        Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints,
            polyline_cleanCorners] using
          final_excursion_chain
              (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph)
    · have hf' : final = false := Bool.eq_false_iff.mpr hf
      subst final
      simpa only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints,
          Bool.false_eq_true, ↓reduceIte,
        Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints,
            polyline_cleanCorners] using
          continuing_chain (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph)
              bit first

#print axioms axisSegment_chain
#print axioms axisSegment_last
#print axioms polyline_chain
#print axioms final_excursion_chain
#print axioms adjacent_geometry
#print axioms continuing_chain
#print axioms prefixPoints_chain
end Tile.Construction.Passes.Delay.PrefixAdjacency
