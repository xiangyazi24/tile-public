/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.PaintLiftStation
public import Tile.Construction.Passes.Lift.PaintLiftRoute

@[expose] public section


/-!
# G10 paint, LIFT_1: the whole sheared source pass is a bond chain

`Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p k bits` is the source LIFT_1 pass over the
word `bits`: the stations read from `initial` at `x = 32 i`, then the keyed route of
key `k`, one shear of the whole sequence.  `Tile.Construction.Passes.Lift.Lift1J.shearedPass_source`
splits it into the driver's station row and the sheared route; with
`Tile.Construction.Passes.Lift.PaintLiftStation.shear_stationRun` the row is `stationsAt p initial 0
bits`.

* `lift1_pass_eq`: the split, in these terms.
* `lift1_pass_chain`: **the pass, then LIFT_2's LU stand-in, is a bond chain**
  whenever the word is productive with key `k` (the last successor state has
  `finalRouteKey = some k`, which is exactly when the source
  `productivePass p k bits` is defined).  Stations by
  `lift1_stations_chain`, route by `route_chain`, seam by
  `station_route_bond`.
* `lift1_pass_head`: the pass starts with the reader LU at `(-1, 1, 1)`,
  whose `-z` face is the `bterm` launch
  (`Tile.Construction.Passes.Lift.PaintLiftStation.out_lift1_bond`).
* `lift1_lift2_bond`: the pass's last move bonds to LIFT_2's actual first LU
  (the copy pass at the opposite parity, mode `k`), through
  `Tile.Construction.Passes.Lift.Lift1J.lift1_launch_eq_lift2_lu`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftPass

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lft1Control (State step initial)
open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves shearedPass stationRun finalRouteKey)
open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN nextLaunch)
open Tile.Construction.Passes.Lift.CopyFamily (identityState)
open Tile.Construction.Passes.Out.BtermLiftJ (P)
open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove tx t0Tile spellG spellG2 tag
  readerTileL liftDriver shearedPass_source)
open Tile.Construction.Passes.Lift.Lift1RouteJ (spellR luTileR eT headE mvS sh32)
open Tile.Construction.Passes.Lift.PaintChain
open Tile.Construction.Passes.Lift.PaintLiftStation
open Tile.Construction.Passes.Lift.PaintLiftRoute

noncomputable section

/-- **The source LIFT_1 pass is the station list, then the sheared route.** -/
theorem lift1_pass_eq (p : Parity) (k : RouteKey) (bits : List Bool) (hb : bits ≠ []) :
    shearedPass p k bits =
      stationsAt p initial 0 bits ++ shearMoves (routePieceN p k bits.length) := by
  rw [shearedPass_source p k bits hb, ← shear_stationRun p bits initial 0]
  congr 2
  refine (Tile.Construction.Passes.Lift.Lift1J.shear_stationRun p bits initial 0 _ hb ?_).symm
  simp

/-- A zero `x`-shift is the identity. -/
theorem tx_zero (m : SMove) : tx (32 * ((0 : ℕ) : ℤ)) m = m := by
  obtain ⟨q, t⟩ := m
  simp only [tx, Nat.cast_zero, mul_zero, add_zero]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The pass starts with the reader LU at `(-1, 1, 1)`. -/
theorem lift1_pass_head (p : Parity) (k : RouteKey) (b : Bool) (w : List Bool) :
    (shearedPass p k (b :: w)).head? =
      some (P (-1, 1, 1), Tile.Construction.Passes.Lift.Lft1Reader.readerTile p initial b .lu) := by
  rw [lift1_pass_eq p k (b :: w) (by simp), List.head?_append, stationsAt_head, tx_zero]
  rfl

/-- **The whole LIFT_1 pass, then LIFT_2's LU stand-in, is a bond chain**, for
every word productive with key `k`. -/
theorem lift1_pass_chain (p : Parity) (k : RouteKey) (bits : List Bool) (hb : bits ≠ [])
    (hk : finalRouteKey (stationRun p initial 0 bits).2 = some k) :
    BondChain (shearedPass p k bits ++ [(P (-1, 18, 8), relabel (spellR p k) luTileR)]) := by
  have hn : 1 ≤ bits.length := List.length_pos_of_ne_nil hb
  have hst := lift1_stations_chain p bits hb (by rw [hk]; rfl)
  rw [lift1_pass_eq p k bits hb, List.append_assoc]
  refine BondChain.append_of_seam _ _ (BondChain.of_append_left _ _ hst)
    (route_chain p k bits.length hn) ?_
  intro a c ha hc
  have hbond := BondChain.last_bonds _ _ a hst ha
  rw [List.head?_append, route_head p k bits.length hn] at hc
  simp only [Option.some_or, Option.some.injEq] at hc
  subst hc
  exact station_route_bond p k bits.length _ hk a hbond

/-- LIFT_2's first LU: the copy pass's reader LU at the opposite parity, mode
`mu = (k = T)`, spelled by the copy spelling. -/
def copyLU (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) (mu : Bool) :
    PhysicalTile 3 String :=
  relabel (spellG2 j mu) (relabel (tag p identityState false) (readerTileL false .lu))

/-- The copy LU receives the LIFT_1 route's launch on `-z`. -/
theorem copyLU_zm (p : Parity) (k : RouteKey) :
    copyLU p.flip 0 (decide (k = .T)) zm = some (nextLaunch p k) := by
  have h := Tile.Construction.Passes.Lift.Lift1J.lift1_launch_eq_lift2_lu p k 0 false
  simp only [liftDriver] at h
  exact h

/-- **The LIFT_1 → LIFT_2 seam**: the last move of the LIFT_1 pass bonds to
LIFT_2's actual first LU at `(-1, 18, 8)`. -/
theorem lift1_lift2_bond (p : Parity) (k : RouteKey) (bits : List Bool) (hb : bits ≠ [])
    (hk : finalRouteKey (stationRun p initial 0 bits).2 = some k) (a : SMove)
    (ha : (shearedPass p k bits).getLast? = some a) :
    Bonds a (P (-1, 18, 8), copyLU p.flip 0 (decide (k = .T))) := by
  have hlast := BondChain.last_bonds _ _ a (lift1_pass_chain p k bits hb hk) ha
  refine Bonds.replace_right hlast rfl ?_
  intro e l hl
  change relabel (spellR p k) luTileR e = some l at hl
  rw [lu_spelled] at hl
  simp only at hl
  by_cases he : e = zm
  · rw [if_pos he] at hl
    subst he
    rw [Option.some.injEq] at hl
    subst hl
    exact copyLU_zm p k
  · rw [if_neg he] at hl
    cases hl

end

end Tile.Construction.Passes.Lift.PaintLiftPass

#print axioms Tile.Construction.Passes.Lift.PaintLiftPass.lift1_pass_eq
#print axioms Tile.Construction.Passes.Lift.PaintLiftPass.lift1_pass_head
#print axioms Tile.Construction.Passes.Lift.PaintLiftPass.lift1_pass_chain
#print axioms Tile.Construction.Passes.Lift.PaintLiftPass.lift1_lift2_bond
