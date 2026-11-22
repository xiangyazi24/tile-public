/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.PrefixIndexed

@[expose] public section


/-! The continuing serial prefix returns to the reset tail. Its two
successors and the blocked cap remain disjoint from that source path. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.ContinuingGeometry
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.PrefixGeometry Tile.Construction.Passes.Delay.PrefixAdjacency

/-- The continuing excursion's low-x column is only its y=2 launch and return. -/
theorem excursion_avoids (v : Int) (bit first : Bool) (z : Int) :
    (31,8,z) ∉ polyline (excursionCorners 31 0 v bit first false) := by
  have hb : 0 ≤ (if bit then (0:Int) else 1) ∧ (if bit then (0:Int) else 1) ≤ 1 := by
    split_ifs <;> norm_num
  cases first <;> dsimp [excursionCorners] <;>
    generalize he : (if bit then (0:Int) else 1) = b at hb ⊢
  all_goals
    simp only [polyline,List.cons_append,List.drop_succ_cons,List.drop_zero,List.append_nil]
    simp only [List.mem_cons,List.mem_append,not_or]
    repeat' constructor
    all_goals intro hm
    all_goals first
    | (solve | norm_num at hm)
    | (have hc := axisSegment_mem _ _ _ hm
       clear hm
       norm_num at hc <;> (try split_ifs at hc) <;>
         simp only [InSegment,Prod.ext_iff] at hc <;> norm_num at * <;> omega)

/-- Neither fork, lower start, nor cap belongs to the source serial prefix. -/
theorem prefix_avoids (s : DState) (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) =
    true)
    (z : Int) : (31,8,z) ∉ prefixPoints 31 0 (keyOf s) := by
  cases hk : keyOf s with
  | dormant => simp [prefixPoints]
  | idle ph =>
    simp only [prefixPoints]
    simp [tailPoints,polyline,axisSegment,List.range_succ_eq_map]
  | deposit ph bit first final =>
    have hf : final = false := by
        cases final <;> simp_all [Tile.Construction.Passes.Delay.West.continuing]
    subst final
    simp only [prefixPoints,Bool.false_eq_true,↓reduceIte,List.mem_append,not_or]
    constructor
    · simpa [excursionPoints,polyline_cleanCorners] using excursion_avoids (depositOffset ph) bit
        first z
    · simp [tailPoints,polyline,axisSegment,List.range_succ_eq_map]

/-- Every continuing prefix ends at the east neighbor of the reset fork. -/
theorem prefix_last (s : DState) (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) =
    true) :
    (prefixPoints 31 0 (keyOf s)).getLast? = some (32,8,5) := by
  have ht : ((tailPoints 31 0 true).drop 1).getLast? = some (32,8,5) := by decide
  cases hk : keyOf s with
  | dormant => simp [hk,Tile.Construction.Passes.Delay.West.continuing,DKey.live] at hs
  | idle ph => simp [prefixPoints,tailPoints,polyline,axisSegment,List.range_succ_eq_map]
  | deposit ph bit first final =>
    have hf : final = false := by
        cases final <;> simp_all [Tile.Construction.Passes.Delay.West.continuing]
    subst final
    simp only [prefixPoints,Bool.false_eq_true,↓reduceIte,List.getLast?_append]
    rw [ht]
    rfl

#print axioms excursion_avoids
#print axioms prefix_avoids
#print axioms prefix_last
end Tile.Construction.Passes.Delay.ContinuingGeometry
