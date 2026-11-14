/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FrozenFrames
public import Tile.Section4.U4.FamiliesSmall
import all Init.Data.Repr
import all Init.Prelude
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap

@[expose] public section


/-!
Source-shaped BGATE_Fj values.  Unlike the ordinary frozen frame families,
BGATE changes its north SELECT launch BF0 to BF3/BF2/BF1 for frames 1/2/3.
The receiving RET gate port still follows the ordinary physical rotation and
String suffix rule.  This is one parameterized source key, not four literals.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FrozenBgateFrames

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (yp zp)

def bfIndex (j : Fin 4) : Nat := (4 - j.val) % 4

def bfLaunch (j : Fin 4) : String :=
  "c43-r1-BF" ++ toString (bfIndex j) ++
    ":north[north17[base,lo[e,e:kH.sel,3]]]"

/-- Untagged source gate with the launch selected for the target frame. -/
def sourceKey (j : Fin 4) : PhysicalTile 3 String :=
  FamiliesSmall.mk none none none
    (some "c43-r1-RET:ret[D,gate]") none (some (bfLaunch j))

/-- The one physical key of BGATE_Fj. -/
def frameKey (j : Fin 4) : PhysicalTile 3 String :=
  FrozenFrames.tile j (sourceKey j)

/-- The frozen BGATE family value for each target frame. -/
def family (j : Fin 4) : Family String :=
  FrozenFrames.family j (Family.ofList [sourceKey j])

theorem sourceKey_zero : sourceKey (0 : Fin 4) = FamiliesSmall.bgateKey := by
  rfl

theorem sourceKey_input (j : Fin 4) :
    sourceKey j yp = some "c43-r1-RET:ret[D,gate]" := by
  rfl

theorem sourceKey_launch (j : Fin 4) :
    sourceKey j zp = some (bfLaunch j) := by
  rfl

theorem frameKey_input (j : Fin 4) :
    frameKey j ((FrameAction.dirPerm
      (Tile.Section4.Round3.QT.rhoPow j.val)) yp) =
      some (FrozenFrames.label j "c43-r1-RET:ret[D,gate]") := by
  simp [frameKey, FrozenFrames.tile, sourceKey_input]

theorem frameKey_launch (j : Fin 4) :
    frameKey j zp = some (FrozenFrames.label j (bfLaunch j)) := by
  fin_cases j <;> decide +kernel

theorem stock_family (j : Fin 4) :
    (family j).stock = {frameKey j} := by
  rw [family, FrozenFrames.stock_family, Family.stock_ofList]
  simp [frameKey]

theorem stock_card (j : Fin 4) : (family j).stock.card = 1 := by
  rw [stock_family]
  simp

#print axioms sourceKey_zero
#print axioms frameKey_input
#print axioms frameKey_launch
#print axioms stock_family
#print axioms stock_card

end Tile.Section4.U4.FrozenBgateFrames
