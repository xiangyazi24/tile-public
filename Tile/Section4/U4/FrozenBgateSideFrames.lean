/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FrozenBgateFrames

@[expose] public section


/-! The sixteen source-shaped side gates from the v7e repair rule. The total
physical frame selects the old BGATE launch; the outer frame alone tags the
new RET-side input. Only that input face changes. -/

set_option autoImplicit false

namespace Tile.Section4.U4.FrozenBgateSideFrames

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (yp zp)
open Tile.Section4.Round3

def totalFrame (side outer : Fin 4) : Fin 4 :=
  ⟨(side.val + outer.val) % 4, Nat.mod_lt _ (by decide)⟩

def inputDir (side outer : Fin 4) : Direction 3 :=
  (FrameAction.dirPerm (QT.rhoPow (totalFrame side outer).val)) yp

def inputLabel (side outer : Fin 4) : String :=
  FrozenFrames.label outer
    ("c43-r1-ret[D,gate]#side" ++ toString side.val)

/-- Replace exactly the rotated input face of the existing total-frame gate. -/
def key (side outer : Fin 4) : PhysicalTile 3 String :=
  fun d => if d = inputDir side outer then some (inputLabel side outer)
    else FrozenBgateFrames.frameKey (totalFrame side outer) d

def family (side outer : Fin 4) : Family String :=
  Family.ofList [key side outer]

theorem key_input (side outer : Fin 4) :
    key side outer (inputDir side outer) = some (inputLabel side outer) := by
  simp [key]

theorem key_other (side outer : Fin 4) (d : Direction 3)
    (hd : d ≠ inputDir side outer) :
    key side outer d = FrozenBgateFrames.frameKey (totalFrame side outer) d := by
  simp [key,hd]

theorem inputDir_ne_zp (side outer : Fin 4) : inputDir side outer ≠ zp := by
  fin_cases side <;> fin_cases outer <;> decide

theorem key_launch (side outer : Fin 4) :
    key side outer zp = some (FrozenFrames.label
      (totalFrame side outer) (FrozenBgateFrames.bfLaunch (totalFrame side outer))) := by
  rw [key_other side outer zp (Ne.symm (inputDir_ne_zp side outer))]
  exact FrozenBgateFrames.frameKey_launch (totalFrame side outer)

theorem stock_family (side outer : Fin 4) :
    (family side outer).stock = {key side outer} := by
  simp [family,Family.stock_ofList]

theorem stock_card (side outer : Fin 4) :
    (family side outer).stock.card = 1 := by
  rw [stock_family]
  simp

#print axioms key_input
#print axioms key_other
#print axioms key_launch
#print axioms stock_family
#print axioms stock_card

end Tile.Section4.U4.FrozenBgateSideFrames
