/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.PaintLiftStation

@[expose] public section


/-!
# G10 paint, LIFT keyed route: the sheared source route forms a bond chain

The keyed return route of a LIFT pass (`Tile.Construction.Passes.Lift.Lft1Route.routePieceN p k n`,
sheared) is the good route `Tile.Construction.Passes.Lift.Lift1RouteJ.good_routeM` of the route
reference system `routeSys`, over any number of stations.  Pushed through a spelling
of the local route labels it is a `BondChain`:

* `route_chain_gen g n`: for **any** spelling `g : LR → String` the spelled
  local route `routeM (relabel g) n` (the sheared blocks at their `32 i`
  shifts, then the LU stand-in) is a chain.  The LIFT_1 route is the case
  `g = spellR p k` (`routeM_spellR`, from
  `Tile.Construction.Passes.Lift.Lift1RouteJ.routeM_source`); the copy passes LIFT_2/3 are another
  spelling of the same local route.
* `route_head`, `route_head_face`: the sheared source route starts at the
  tail's first cell `(32 n - 1, 2, 0)` and receives the reset label on `-y`.
* `station_route_bond`: the station → route seam.  The final station's exit
  stand-in (`Tile.Construction.Passes.Lift.PaintLiftStation.stations_chain`) is replaced by the
  actual route head: same cell, and the reset label agrees because the last
  successor state is productive with key `k`
  (`Tile.Construction.Passes.Lift.Lift1J.final_reset_spell`).
* `route_end_bond`, `lu_spelled`: the route's last move bonds to the next
  pass's LU stand-in, whose only label is the launch `nextLaunch p k` on `-z`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lft1Control (State step initial)
open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves finalRouteKey)
open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN resetStart nextLaunch)
open Tile.Construction.Passes.Out.BtermLiftJ (P)
open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove relabel_relabel tx t0Tile
    spellG
  final_reset_spell)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR MoveR spellWR baseR spellR spellGR tagR
    routeSys
  luTileR luE eT eLo eW eH headE allE routeM routeM_source good_routeM recvR_next recvR_blank
  mvS sh32 segG headM annotateR_mvS routeR txR TR LoR WR HR eT_ne mem_eT_head BR)
open Tile.Construction.Passes.Lift.PaintChain

noncomputable section

/-! ## 1. The spelled local route is a chain, for every spelling -/

/-- Forget the context tags of a route label. -/
def untag (g : LR → String) : GR → String := fun x => g x.2.2

theorem untag_tagR (g : LR → String) (p : Parity) (k : RouteKey) :
    untag g ∘ tagR p k = g := rfl

/-- Relabelling a route list is relabelling its tile map. -/
theorem routeM_map {L' : Type} [DecidableEq L'] (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (g : L' → String) (n : ℕ) :
    (routeM M n).map (relabelMove g) = routeM (fun t => relabel g (M t)) n := by
  simp only [routeM, segG, headM, List.map_append, List.map_map, List.map_flatMap]
  rfl

/-- The reference route of context `(p, k)` is a good route of `routeSys`. -/
theorem good_routeRef (p : Parity) (k : RouteKey) (n : ℕ) (hn : 1 ≤ n) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute routeSys (BR n)
        (P ((31, 1, 0) + sh32 ((n : ℤ) - 1)))
      (routeM (relabel (tagR p k)) n) :=
  good_routeM routeSys (relabel (tagR p k))
    (fun en _ m hm _ hlab => recvR_next p k en m hm hlab)
    (fun en _ e _ hb => recvR_blank _ _ (by simp [relabel, hb])) n hn

/-- **The spelled local route, with its LU stand-in, is a chain** for every
spelling `g` of the local route labels. -/
theorem route_chain_gen (g : LR → String) (n : ℕ) (hn : 1 ≤ n) :
    BondChain (routeM (relabel g) n) := by
  have h := goodRoute_bondChain routeSys (MoveMap.relabel (untag g)) _ _
    (good_routeRef .even .D n hn)
  have hmap : (routeM (relabel (tagR .even .D)) n).map
      (MoveMap.relabel (G := routeSys.glue) (untag g)).apply =
      (routeM (relabel (tagR .even .D)) n).map (relabelMove (untag g)) := rfl
  rw [hmap, routeM_map] at h
  have hg : (fun t => relabel (untag g) (relabel (tagR .even .D) t)) = relabel g := by
    funext t
    rw [relabel_relabel]
    rfl
  rw [hg] at h
  exact h

/-- A zero `x`-shift is the identity on local moves. -/
theorem txR_zero (m : MoveR) : txR (32 * (0 : ℤ)) m = m := by
  obtain ⟨q, t⟩ := m
  simp only [txR, mul_zero, add_zero]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The spelled local route is the spelled sheared blocks, then the LU stand-in. -/
theorem routeM_relabel (g : LR → String) (n : ℕ) :
    routeM (relabel g) n =
      (routeR n).map (relabelMove g) ++ [(P (-1, 18, 8), relabel g luTileR)] := by
  have hrm : ∀ (L : List MoveR), (L.map fun m => (m.1, relabel g m.2)) = L.map (relabelMove g) :=
    fun L => rfl
  have hT : eT.map (mvS (relabel g) (sh32 ((n : ℤ) - 1))) =
      (TR.map (txR (32 * (n : ℤ) - 32))).map (relabelMove g) := by
    rw [show (32 * (n : ℤ) - 32) = 32 * ((n : ℤ) - 1) by ring,
      show eT = Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (31, 1, 0) TR from rfl,
          annotateR_mvS, hrm]
  have hS : segG eLo eW (relabel g) n n =
      ((List.range n).reverse.flatMap fun i =>
        (LoR (decide (i + 1 = n)) ++ WR).map (txR (32 * (i : ℤ)))).map (relabelMove g) := by
    rw [List.map_flatMap]
    simp only [segG]
    congr 1
    funext i
    rw [List.map_append, List.map_append,
      show eLo (decide (i + 1 = n)) = Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (31, 8, 5)
          (LoR (decide (i + 1 = n)))
        from rfl,
      show eW = Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (30, 8, 5) WR from rfl,
          annotateR_mvS, annotateR_mvS,
      hrm, hrm, List.map_append]
  have hH : headM (relabel g) =
      HR.map (relabelMove g) ++ [(P (-1, 18, 8), relabel g luTileR)] := by
    simp only [headM, List.map_append, List.map_cons, List.map_nil]
    rw [show eH = Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (-1, 8, 5) HR from rfl,
        annotateR_mvS, hrm,
      List.map_congr_left (fun m _ => txR_zero m), List.map_id']
    rfl
  rw [routeM, hT, hS, hH, routeR, List.map_append, List.map_append]
  simp only [List.append_assoc]

/-! ## 2. The LIFT_1 route -/

/-- The source route with the LIFT_1 spelling is the spelled local route. -/
theorem routeM_spellR (p : Parity) (k : RouteKey) (n : ℕ) (hn : 1 ≤ n) :
    routeM (relabel (spellR p k)) n =
      shearMoves (routePieceN p k n) ++ [(P (-1, 18, 8), relabel (spellR p k) luTileR)] := by
  have hrel : (fun t => relabel spellGR (relabel (tagR p k) t)) = relabel (spellR p k) := by
    funext t
    rw [relabel_relabel]
    rfl
  have hs := routeM_source p k n hn
  rw [hrel] at hs
  exact hs

/-- **The sheared LIFT_1 keyed route, then LIFT_2's LU stand-in, is a chain.** -/
theorem route_chain (p : Parity) (k : RouteKey) (n : ℕ) (hn : 1 ≤ n) :
    BondChain (shearMoves (routePieceN p k n) ++
      [(P (-1, 18, 8), relabel (spellR p k) luTileR)]) := by
  rw [← routeM_spellR p k n hn]
  exact route_chain_gen (spellR p k) n hn

/-- The first move of the spelled local route: the tail's first entry at the
last station's frame. -/
theorem routeM_head {L' : Type} [DecidableEq L'] (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (n : ℕ) :
    (routeM M n).head? = some (mvS M (sh32 ((n : ℤ) - 1)) (headE eT)) := by
  cases h : eT with
  | nil => exact absurd h eT_ne
  | cons x xs => simp [routeM, h, headE]

/-- The sheared source route starts at the tail's first cell `(32 n - 1, 2, 0)`. -/
theorem route_head (p : Parity) (k : RouteKey) (n : ℕ) (hn : 1 ≤ n) :
    (shearMoves (routePieceN p k n)).head? =
      some (mvS (relabel (spellR p k)) (sh32 ((n : ℤ) - 1)) (headE eT)) := by
  have hh := routeM_head (relabel (spellR p k)) n
  rw [routeM_spellR p k n hn, List.head?_append] at hh
  cases hx : (shearMoves (routePieceN p k n)).head? with
  | none =>
      rw [hx] at hh
      simp only [Option.none_or, List.head?_cons, Option.some.injEq] at hh
      have hc := congrArg (fun m : SMove => m.1 1) hh
      simp [mvS, mem_eT_head, sh32, P] at hc
  | some m =>
      rw [hx] at hh
      simpa using hh

/-- The route head receives the reset label on `-y`. -/
theorem route_head_face (p : Parity) (k : RouteKey) :
    relabel (spellR p k) (headE eT).t ym = some (resetStart p k) := by
  have h : (headE eT).t ym = some LR.resetStart := by decide
  simp only [relabel, h, Option.map_some]
  rfl

/-- The route stand-in of a productive final state, spelled: the reset label on
`-y` only. -/
theorem t0_spelled (p : Parity) (q : State) :
    relabel spellG (t0Tile p q) = fun e =>
      if e = ym then some (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q) else
                      none := by
  funext e
  simp only [t0Tile, relabel]
  split_ifs <;> rfl

/-- **The station → route seam**: a move bonding to the final station's route
stand-in bonds to the actual route head, when the final state is productive
with key `k`. -/
theorem station_route_bond (p : Parity) (k : RouteKey) (n : ℕ) (q : State)
    (hk : finalRouteKey q = some k) (a : SMove)
    (hb : Bonds a (tx (32 * ((n : ℤ) - 1)) (P (31, 2, 0), relabel spellG (t0Tile p q)))) :
    Bonds a (mvS (relabel (spellR p k)) (sh32 ((n : ℤ) - 1)) (headE eT)) := by
  refine Bonds.replace_right hb ?_ ?_
  · show P ((headE eT).c + sh32 ((n : ℤ) - 1)) = pos ((P (31, 2, 0)) 0 + 32 * ((n : ℤ) - 1)) _ _
    rw [mem_eT_head]
    funext i
    fin_cases i <;> simp [pos, P, sh32]
  · intro e l hl
    change relabel spellG (t0Tile p q) e = some l at hl
    rw [t0_spelled] at hl
    simp only at hl
    by_cases he : e = ym
    · rw [if_pos he] at hl
      subst he
      rw [Option.some.injEq] at hl
      subst hl
      show relabel (spellR p k) (headE eT).t ym = some _
      rw [route_head_face]
      have hs := final_reset_spell p q k hk
      change Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q = resetStart p k at hs
      rw [hs]
    · rw [if_neg he] at hl
      cases hl

/-- The LU stand-in of the next pass, spelled: the launch on `-z` only. -/
theorem lu_spelled (p : Parity) (k : RouteKey) :
    relabel (spellR p k) luTileR = fun e => if e = zm then some (nextLaunch p k) else none := by
  funext e
  simp only [luTileR, relabel]
  split_ifs <;> rfl

end

end Tile.Construction.Passes.Lift.PaintLiftRoute

#print axioms Tile.Construction.Passes.Lift.PaintLiftRoute.route_chain_gen
#print axioms Tile.Construction.Passes.Lift.PaintLiftRoute.routeM_relabel
#print axioms Tile.Construction.Passes.Lift.PaintLiftRoute.route_chain
#print axioms Tile.Construction.Passes.Lift.PaintLiftRoute.route_head
#print axioms Tile.Construction.Passes.Lift.PaintLiftRoute.station_route_bond
