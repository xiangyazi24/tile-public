/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.StageNear

@[expose] public section


/-! Consecutive-prefix separation uses the source output schedule and
parametric path heights. No key catalogue or coordinate-pair table appears. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.StagePrefixNear
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StageGeometry
open Tile.Construction.Passes.Delay.StageNear

private theorem idle_prefix_lower (ph : Nat) :
    ∀ q ∈ prefixGeom (.idle ph), 2 ≤ q 1 := by
  intro q hq
  simp only [prefixGeom,Tile.Construction.Passes.Delay.West.continuing,↓reduceIte] at hq
  rcases List.mem_append.mp hq with hs | hf
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
    exact (tailPoints_y false _ (List.getElem_mem i.isLt)).1
  · simp only [List.mem_singleton] at hf
    subst q
    decide

/-- Every continuing prefix is below y=19, including the first cap. -/
theorem continuing_prefix_upper (s : DState) :
    ∀ q ∈ prefixGeom (keyOf s), q 1 ≤ 18 :=
  prefix_upper s 18 (by omega) (fun ph bit first hk => by
    have h := keyOf_deposit_conditions s ph bit first false hk
    omega)

/-- Before another output phase, the prior continuing prefix is below y=9.
The small phase theorem bounds its excursion; idle tails already end at 8. -/
theorem prefix_before_output_upper (s t : DState) (ph : Nat) (bit first final : Bool)
    (ht : keyOf t = .deposit ph bit first final)
    (hphase : (keyOf t).phase = ((keyOf s).phase + 1) % 32) :
    ∀ q ∈ prefixGeom (keyOf s), q 1 ≤ 8 := by
  apply prefix_upper s 8 (by omega)
  intro a b f hs
  obtain ⟨ha,hoa⟩ := keyOf_deposit_phase s a b f false hs
  obtain ⟨hb,hob⟩ := keyOf_deposit_phase t ph bit first final ht
  have he : ph = (a + 1) % 32 := by simpa [ht,hs,DKey.phase] using hphase
  have hon : outputPhase ⟨(a + 1) % 32,Nat.mod_lt _ (by omega)⟩ = true := by
    subst ph
    exact hob
  have h := consecutive_output_offset ⟨a,ha⟩ hoa hon
  change depositOffset a ≤ 2 at h
  omega

/-- Consecutive source keys have disjoint continuing prefixes, and the same
argument separates the prior prefix from a final gate route. The later
prefix has no first-pass cap, as supplied by the stage's pass index. -/
theorem consecutive_prefix_apart (s t : DState)
    (hnfirst : (keyOf t).first = false)
    (hphase : (keyOf t).phase = ((keyOf s).phase + 1) % 32) :
    NearApart (prefixGeom (keyOf s))
      (prefixGeom (keyOf t) ++ zGeom (keyOf t)) 0 (-1) := by
  intro q hq r hr heq
  have hy := congrFun heq 1
  simp [Position.translate_apply,pos] at hy
  cases ht : keyOf t with
  | dormant => simp [ht,prefixGeom,zGeom,DKey.final,Tile.Construction.Passes.Delay.West.continuing]
                  at hr
  | idle ph =>
    have hr' : r ∈ prefixGeom (.idle ph) := by
      simpa [ht,zGeom,DKey.final] using hr
    have hlo := idle_prefix_lower ph r hr'
    have hhi := continuing_prefix_upper s q hq
    omega
  | deposit ph bit first final =>
    have hhi := prefix_before_output_upper s t ph bit first final ht hphase q hq
    have hlo : -1 ≤ r 1 := by
      rcases List.mem_append.mp hr with hp | hz
      · have h := prefix_bound t r hp
        simpa [hnfirst] using h.2.2.1
      · exact (gate_bound t r hz).2.2.1
    omega

#print axioms continuing_prefix_upper
#print axioms prefix_before_output_upper
#print axioms consecutive_prefix_apart
end Tile.Construction.Passes.Delay.StagePrefixNear
