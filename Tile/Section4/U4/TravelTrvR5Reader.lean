/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.TravelTrvR5Spelling
public import Tile.Section4.U4.DelayStructuralReader

@[expose] public section


/-! The eight source reader roles of a patched R5 TRAVEL station. -/

set_option autoImplicit false

namespace Tile.Section4.U4.TravelTrvR5Reader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.TravelTrvR5Control
open Tile.Section4.U4.TravelTrvR5Spelling

set_option backward.isDefEq.respectTransparency false in
inductive Role where
  | lu | ln | pb | bl | en | branch | branchBack | branchLow
  deriving DecidableEq, Fintype

def branchY (b : Bool) : Int := if b then 2 else 0

def readerPos (b : Bool) : Role → Position 3
  | .lu => pos (-1) 1 1
  | .ln => pos 0 1 1
  | .pb => pos 1 1 1
  | .bl => pos 1 1 0
  | .en => pos 2 1 0
  | .branch => pos 2 (branchY b) 0
  | .branchBack => pos 1 (branchY b) 0
  | .branchLow => pos 1 (if b then 3 else -1) 0

def readerTile (p : Parity) (s : State) (b : Bool) :
    Role → PhysicalTile 3 String
  | .lu => fun e =>
      if e = zm then some (northPortSpell (.lo p s 3))
      else if e = xp then some (northPortSpell (.ln p s 0)) else none
  | .ln => fun e =>
      if e = xm then some (northPortSpell (.ln p s 0))
      else if e = xp then some (northPortSpell (.ln p s 1)) else none
  | .pb => fun e =>
      if e = xm then some (northPortSpell (.ln p s 1))
      else if e = zm then some (northPortSpell (.bi p s)) else none
  | .bl => fun e =>
      if e = zp then some (northPortSpell (.bi p s))
      else if e = xp then some (northPortSpell (.cp p s)) else none
  | .en => fun e =>
      if e = xm then some (northPortSpell (.cp p s))
      else if e = ym then some (northPortSpell (.branch p s false))
      else if e = yp then some (northPortSpell (.branch p s true)) else none
  | .branch => fun e =>
      if e = (if b then ym else yp) then some (northPortSpell (.branch p s b))
      else if e = xm then some (northPortSpell (.q p s b)) else none
  | .branchBack => fun e =>
      if e = xp then some (northPortSpell (.q p s b))
      else if e = (if b then yp else ym) then some (northPortSpell (.d p s b)) else none
  | .branchLow => fun e =>
      if e = (if b then ym else yp) then some (northPortSpell (.d p s b))
      else if e = xm then some (northPortSpell (.sa p s b)) else none

def readerFamily (p : Parity) (s : State) (b : Bool) : Family String where
  Index := Role
  gen := readerTile p s b

def readerPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] : List Role).map
    fun role => (readerPos b role, readerTile p s b role)

theorem lu_to_ln (p : Parity) (s : State) (b : Bool) :
    readerTile p s b .lu xp = readerTile p s b .ln xm := by
  simp [readerTile, xp, xm, zm]

theorem en_to_branch (p : Parity) (s : State) (b : Bool) :
    readerTile p s b .en (if b then yp else ym) =
      readerTile p s b .branch (if b then ym else yp) := by
  cases b <;> simp [readerTile, xp, xm, ym, yp]

theorem branch_to_back (p : Parity) (s : State) (b : Bool) :
    readerTile p s b .branch xm = readerTile p s b .branchBack xp := by
  cases b <;> simp [readerTile, xp, xm, ym, yp]

theorem reader_exit (p : Parity) (s : State) (b : Bool) :
    readerTile p s b .branchLow xm = some (northPortSpell (.sa p s b)) := by
  cases b <;> simp [readerTile, xp, xm, ym, yp]

#print axioms lu_to_ln

end Tile.Section4.U4.TravelTrvR5Reader
