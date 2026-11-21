/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.Inventory

@[expose] public section


/-!
Source-native control and shared boundary labels for the twelve R5 TDN copy
passes.  TDN has one identity-copy state per pass, no D/T mode split, and a
single exceptional final key: pass twelve routes through `Q6SER-land` and
launches the first Q6SER station directly.

This module contains no generated numeric stock and no physical row table.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.Core

abbrev Pass := Fin 12
abbrev Parity := Bool

def parityName (p : Parity) : String := if p then "o" else "e"

def passName (j : Pass) : String :=
  "TDN." ++ toString (j.val + 1)

/-- The source keyed-route name.  Pass twelve deliberately changes family. -/
def keyName (j : Pass) : String :=
  if j.val < 11 then "TDN" ++ toString (j.val + 1) else "Q6SER-land"

def stateName (j : Pass) (p : Parity) : String :=
  parityName p ++ ":k" ++ passName j

def bitName (b : Bool) : String := if b then "1" else "0"

/-- Every TDN pass copies the bit and retains its unique pass state. -/
def copyDelta (j : Pass) (b : Bool) : Bool × Pass := (b, j)

def northBase (raw : String) : String :=
  "c43-r1-north[north17[base," ++ raw ++ "]]"

def lo (j : Pass) (p : Parity) (level : Nat) : String :=
  northBase ("lo[" ++ parityName p ++ "," ++ stateName j p ++ "," ++
    toString level ++ "]")

def guideIn (j : Pass) (p : Parity) : String :=
  "c43-r1-guide-in[" ++ parityName p ++ "," ++ passName j ++ "]"

def guideEdge (j : Pass) (p : Parity) (k : Fin 62) : String :=
  "c43-r1-edge[guide," ++ parityName p ++ "," ++ passName j ++ "," ++
    toString k.val ++ "]"

def guideFork (j : Pass) (p : Parity) : String :=
  "c43-r1-guide-fork[" ++ parityName p ++ "," ++ passName j ++ "]"

def resetStart (j : Pass) (p : Parity) : String :=
  "c43-r1-reset-start[" ++ parityName p ++ "," ++ keyName j ++ "]"

def q6serLaunch (p : Parity) : String :=
  northBase ("lo[" ++ parityName p ++ "," ++
    parityName p ++ ":kQ6SER.HEAD,3]")

/-- The gate launch after pass `j`, including the parity flip. -/
def nextLaunch (j : Pass) (p : Parity) : String :=
  if h : j.val < 11 then lo ⟨j.val + 1, by omega⟩ (!p) 3
  else q6serLaunch (!p)

def shearSpelling (crossed : String) (k : Nat) : String :=
  "c43-r1-shear[tdn," ++ crossed ++ "," ++ toString k ++ "]"

@[simp] theorem copyDelta_bit (j : Pass) (b : Bool) :
    (copyDelta j b).1 = b := rfl

@[simp] theorem copyDelta_state (j : Pass) (b : Bool) :
    (copyDelta j b).2 = j := rfl

@[simp] theorem keyName_last :
    keyName ⟨11, by omega⟩ = "Q6SER-land" := by
  simp [keyName]

theorem nextLaunch_before_last (j : Fin 11) (p : Parity) :
    nextLaunch j.castSucc p = lo j.succ (!p) 3 := by
  have hj : (j.castSucc : Pass).val < 11 := j.isLt
  rw [nextLaunch, dif_pos hj]
  apply congrArg (fun q : Pass => lo q (!p) 3)
  apply Fin.ext
  rfl

theorem nextLaunch_last (p : Parity) :
    nextLaunch ⟨11, by omega⟩ p = q6serLaunch (!p) := by
  simp [nextLaunch]

#print axioms copyDelta_bit
#print axioms copyDelta_state
#print axioms keyName_last
#print axioms nextLaunch_before_last
#print axioms nextLaunch_last

end Tile.Construction.Passes.Tdn.Core
