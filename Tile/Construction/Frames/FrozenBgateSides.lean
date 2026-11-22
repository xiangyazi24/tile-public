/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Frames.FrozenBgate

@[expose] public section


/-! The sixteen source-shaped side gates from the v7e repair rule. The total
physical frame selects the old BGATE launch; the outer frame alone tags the
new RET-side input. Only that input face changes. -/

set_option autoImplicit false

namespace Tile.Construction.Frames.FrozenBgateSides

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (yp zp)

def totalFrame (side outer : Fin 4) : Fin 4 :=
  ⟨(side.val + outer.val) % 4, Nat.mod_lt _ (by decide)⟩

def inputDir (side outer : Fin 4) : Direction 3 :=
  (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
      (totalFrame side outer).val)) yp

def inputLabel (side outer : Fin 4) : String :=
  Tile.Construction.Frames.Frozen.label outer
    ("c43-r1-ret[D,gate]#side" ++ toString side.val)

/-- Replace exactly the rotated input face of the existing total-frame gate. -/
def key (side outer : Fin 4) : PhysicalTile 3 String :=
  fun d => if d = inputDir side outer then some (inputLabel side outer)
    else Tile.Construction.Frames.FrozenBgate.frameKey (totalFrame side outer) d

def family (side outer : Fin 4) : Tile.Construction.Family.Family String :=
  Tile.Construction.Family.Family.ofList [key side outer]

theorem key_input (side outer : Fin 4) :
    key side outer (inputDir side outer) = some (inputLabel side outer) := by
  simp [key]

theorem key_other (side outer : Fin 4) (d : Direction 3)
    (hd : d ≠ inputDir side outer) :
    key side outer d = Tile.Construction.Frames.FrozenBgate.frameKey (totalFrame side outer) d := by
  simp [key,hd]

theorem inputDir_ne_zp (side outer : Fin 4) : inputDir side outer ≠ zp := by
  fin_cases side <;> fin_cases outer <;> decide

theorem key_launch (side outer : Fin 4) :
    key side outer zp = some (Tile.Construction.Frames.Frozen.label
      (totalFrame side outer) (Tile.Construction.Frames.FrozenBgate.bfLaunch
          (totalFrame side outer))) := by
  rw [key_other side outer zp (Ne.symm (inputDir_ne_zp side outer))]
  exact Tile.Construction.Frames.FrozenBgate.frameKey_launch (totalFrame side outer)

theorem stock_family (side outer : Fin 4) :
    (family side outer).stock = {key side outer} := by
  simp [family,Tile.Construction.Family.Family.stock_ofList]

#print axioms key_input
#print axioms key_other
#print axioms key_launch
#print axioms stock_family

end Tile.Construction.Frames.FrozenBgateSides
