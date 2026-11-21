/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module
public import Tile.Construction.Passes.Lift.Lft1Shear
public import Tile.Construction.Family.SelectKeyedRoute

@[expose] public section


/-!
# Integer cells of the keyed-return and LIFT_1 checks

The integer cells `Pt`, unit steps `dv`/`mv`, their lattice positions `P` and the six
directions `dirs`, split out of `Tile.Construction.Passes.Out.BtermLiftJ` (same namespace and names) so that the
typed LIFT_1 generators (`Tile.Construction.Passes.Lift.Lift1JBase`, `Tile.Construction.Passes.Lift.Lift1RouteJBase`) sit below the FUP checks.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

/-- An integer cell. -/
abbrev Pt := ℤ × ℤ × ℤ

/-- The unit vector of a direction. -/
def dv (d : Direction 3) : Pt :=
  let c : ℤ := match d.sign with | .positive => 1 | .negative => -1
  if d.axis = 0 then (c, 0, 0) else if d.axis = 1 then (0, c, 0) else (0, 0, c)

/-- One step. -/
def mv (c : Pt) (d : Direction 3) : Pt := c + dv d

/-- The lattice position of a cell. -/
def P (c : Pt) : Position 3 := ![c.1, c.2.1, c.2.2]

theorem P_injective : Function.Injective P := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [P] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Neighbours are unit steps. -/
theorem nbr_P (c : Pt) (d : Direction 3) : nbr (P c) d = P (mv c d) := by
  obtain ⟨a, s⟩ := d
  funext i
  simp only [nbr, Position.translate, Direction.step, P, mv, dv]
  fin_cases a <;> cases s <;> fin_cases i <;>
    simp [AxisSign.coefficient, add_comm]
/-- The six directions. -/
def dirs : List (Direction 3) := [xp, xm, yp, ym, zp, zm]

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ
