/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.StationExclusion

@[expose] public section


/-! Necessary structural serial-face helper restored from RouteValidity at
19f4bd6f42889e1150bd60098411837dc4e1e998, without its counted-address support. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.StructuralRouteDomain
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation

/-- A serial face uses its incoming label, a bounded internal edge, or final port. -/
theorem serial_property_bounded (P : Label → Prop)
    (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : Label) (edge : Nat → Label) (last : Option (Direction 3 × Label))
    (hi : P incoming) (he : ∀ n, n + 1 < xs.length → P (edge n))
    (hl : ∀ d g, last = some (d,g) → P g)
    (i : Fin xs.length) (d : Direction 3) (g : Label)
    (hf : serialTile xs producer incoming edge last i d = some g) : P g := by
  by_cases hin : d = Tile.Construction.Passes.Fan.StructuralGuide.toward (point xs i)
      (prior xs producer i)
  · simp only [serialTile,hin,if_true] at hf
    by_cases hz : i.val = 0
    · simp only [hz,if_true,Option.some.injEq] at hf
      exact hf ▸ hi
    · simp only [hz,if_false,Option.some.injEq] at hf
      rw [← hf]
      apply he
      have := i.isLt
      omega
  · simp only [serialTile,hin,if_false] at hf
    by_cases hn : i.val + 1 < xs.length
    · simp only [dif_pos hn] at hf
      split_ifs at hf
      cases hf
      exact he i.val hn
    · simp only [dif_neg hn] at hf
      cases hlast : last with
      | none => simp [hlast] at hf
      | some dl =>
        rcases dl with ⟨e,a⟩
        simp only [hlast] at hf
        split_ifs at hf
        cases hf
        exact hl e g hlast

end Tile.Construction.Passes.Delay.StructuralRouteDomain


/-! The unused excursion constructor contributes no operational face. This
source classification is the coverage premise for the six spelling classes. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.FaceSupport
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.StructuralRouteRoles
open Tile.Construction.Passes.Delay.StructuralRouteDomain

/-- Actual source labels use precisely the six implemented constructor classes. -/
def Implemented : Label → Prop
  | .excursion .. => False
  | _ => True

private theorem prefixFinal_implemented (μ : Mode) (p : Parity) (k : DKey)
    (d : Direction 3) (g : Label) (h : prefixFinal μ p k = some (d,g)) : Implemented g := by
  cases k with
  | idle phase => cases h; trivial
  | deposit phase bit first final => cases final <;> cases h <;> trivial
  | dormant => cases h

/-- Each route role is built only from implemented constructors. Geometry and
control validity are irrelevant to this all-face constructor invariant. -/
theorem role_implemented (μ : Mode) (p : Parity) (k : DKey)
    (r : Role k) (d : Direction 3) (g : Label) (hf : roleTile μ p k r d = some g) :
    Implemented g := by
  cases r with
  | «prefix» i =>
      simp only [roleTile,prefixTile] at hf
      apply serial_property_bounded Implemented _ _ _ _ _ ?_ ?_ ?_ i d _ hf
      · trivial
      · intro n hn; cases k <;> trivial
      · exact prefixFinal_implemented μ p k
  | tailFork hc =>
      simp only [roleTile,tailForkTile] at hf
      split_ifs at hf <;> cases hf <;> trivial
  | lowerFirst hc i =>
      simp only [roleTile,lowerTile] at hf
      apply serial_property_bounded Implemented _ _ _ _ _ ?_ ?_ ?_ i d _ hf
      · trivial
      · intro n hn; trivial
      · intro e a h; cases h; trivial
  | lowerMiddle hc i =>
      simp only [roleTile,lowerTile] at hf
      apply serial_property_bounded Implemented _ _ _ _ _ ?_ ?_ ?_ i d _ hf
      · trivial
      · intro n hn; trivial
      · intro e a h; cases h; trivial
  | west hc i =>
      simp only [roleTile,Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile] at hf
      cases h : Tile.Construction.Passes.Delay.West.westTile μ p k i d <;>
        simp only [h,Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at hf
      subst g; trivial
  | middleFork hc =>
      simp only [roleTile,middleForkTile] at hf
      split_ifs at hf <;> cases hf <;> trivial
  | head hc i =>
      simp only [roleTile,headTile] at hf
      apply serial_property_bounded Implemented _ _ _ _ _ ?_ ?_ ?_ i d _ hf
      · trivial
      · intro n hn; trivial
      · intro e a h; cases h; trivial

/-- Every actual operational tile face belongs to an implemented label class. -/
theorem source_implemented (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock) (d : Direction 3)
    (g : Label) (hf : t d = some g) : Implemented g := by
  rcases (Tile.Construction.Passes.Delay.Inventory.mem_delayFamily_stock_iff t).mp ht with hs | hr
  · cases g <;> try trivial
    rename_i μ p k port
    exact False.elim (Tile.Construction.Passes.Delay.StationExclusion.stationFamily_noForbidden d
      (.excursion μ p k port) t hs hf)
  · obtain ⟨⟨⟨μ,p,s⟩,r⟩,heq⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    change roleTile μ p (keyOf s.val) r = t at heq
    rw [← heq] at hf
    exact role_implemented μ p (keyOf s.val) r d g hf

#print axioms source_implemented
#print axioms role_implemented
end Tile.Construction.Passes.Delay.FaceSupport
