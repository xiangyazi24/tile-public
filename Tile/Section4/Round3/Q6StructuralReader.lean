/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralTransition
public import Tile.Section4.U4.Inventory
public import Tile.Checker.TreeStock

@[expose] public section


/-!
# Source-native Q6SER reader piece

`c43_r1_r2_seam.private_native` starts each bit station with the eight
`north.pitch17_path` reader cells. The source Q6 tail wraps every native
glue twice with `downlabel`, then restores the LU's incoming `zm` face.
The even initial station replaces that face by the private entry route.
This module renders only those eight cells; the store, return, guide, and
fork are separate parts of the same source station.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.Round3.Q6StructuralState
open Tile.Section4.Round3.Q6StructuralTransition

abbrev Parity := Bool  -- true is source `o`, false is source `e`

structure Transition where
  parity : Parity
  current : State
  readBit : Bool
  writtenBit : Bool
  next : State
  deriving DecidableEq

def transition (p : Parity) (s : State) (b : Bool) : Transition :=
  ⟨p, s, b, (step s b).1, (step s b).2⟩

inductive StoreEdge where
  | saSa2 | saSb | sbSc
  deriving DecidableEq

inductive GuidePort where
  | entrance
  | edge (i : Fin 62)
  | fork
  deriving DecidableEq

inductive ResetKey where
  | complete
  | dormant (s : State)
  deriving DecidableEq

inductive NorthPort where
  | lo (p : Parity) (s : State) (level : Nat)
  | ln (p : Parity) (s : State) (edge : Fin 2)
  | bi (p : Parity) (s : State)
  | cp (p : Parity) (s : State)
  | branch (p : Parity) (s : State) (bit : Bool)
  | q (p : Parity) (s : State) (bit : Bool)
  | d (p : Parity) (s : State) (bit : Bool)
  | sa (p : Parity) (s : State) (bit : Bool)
  | store (tr : Transition) (edge : StoreEdge)
  | northPath (tr : Transition) (edge : Nat)
  | evenJog (tr : Transition) (edge : Fin 2)
  | evenDrop (tr : Transition) (edge : Fin 2)
  | oddRepair (tr : Transition) (edge : Nat)
  | returnPath (tr : Transition) (edge : Nat)
  | bridge (tr : Transition) (number : Fin 2) (outgoing : Bool)
  deriving DecidableEq

/-- `downDown` applies to the whole nonblank north label in a tail station;
it does not add an occurrence number or rename a blank face. -/
inductive Label where
  | north (port : NorthPort)
  | downDown (label : Label)
  | entryRoute
  | guide (p : Parity) (next : State) (port : GuidePort)
  | resetStart (p : Parity) (key : ResetKey)
  | doubleIn (p : Parity) (s : State) (b : Bool)
  | doubleOut (p : Parity) (s : State) (b : Bool)
  | doubleEdge (p : Parity) (s : State) (b : Bool) (i : Fin 29)
  | markIn (p : Parity) (next : State)
  | markEdge (p : Parity) (next : State) (i : Nat)
  | backwriteIn
  | backwriteEdge (i : Fin 533)
  | backwriteResume
  deriving DecidableEq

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

/-- Raw R1 reader faces before Q6 tail or entry patches. -/
def rawTile (p : Parity) (s : State) (b : Bool) : Role → PhysicalTile 3 Label
  | .lu => fun e =>
      if e = zm then some (.north (.lo p s 3))
      else if e = xp then some (.north (.ln p s 0)) else none
  | .ln => fun e =>
      if e = xm then some (.north (.ln p s 0))
      else if e = xp then some (.north (.ln p s 1)) else none
  | .pb => fun e =>
      if e = xm then some (.north (.ln p s 1))
      else if e = zm then some (.north (.bi p s)) else none
  | .bl => fun e =>
      if e = zp then some (.north (.bi p s))
      else if e = xp then some (.north (.cp p s)) else none
  | .en => fun e =>
      if e = xm then some (.north (.cp p s))
      else if e = ym then some (.north (.branch p s false))
      else if e = yp then some (.north (.branch p s true)) else none
  | .branch => fun e =>
      if e = (if b then ym else yp) then some (.north (.branch p s b))
      else if e = xm then some (.north (.q p s b)) else none
  | .branchBack => fun e =>
      if e = xp then some (.north (.q p s b))
      else if e = (if b then yp else ym) then some (.north (.d p s b)) else none
  | .branchLow => fun e =>
      if e = (if b then ym else yp) then some (.north (.d p s b))
      else if e = xm then some (.north (.sa p s b)) else none

def readerTile (p : Parity) (s : State) (b : Bool) (role : Role) :
    PhysicalTile 3 Label := fun e =>
  if !p && s == .head && role == .lu && e = zm then none
  else if !p && s == .head && role == .lu && e = xm then some .entryRoute
  else if hasTail s && !(role == .lu && e = zm) then
    (rawTile p s b role e).map .downDown
  else rawTile p s b role e

def readerPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] : List Role).map
    fun role => (readerPos b role, readerTile p s b role)

def readerFamily (p : Parity) (s : State) (b : Bool) : Family Label where
  Index := Role
  gen := readerTile p s b

theorem lu_to_ln (p : Parity) (s : State) (b : Bool) :
    readerTile p s b .lu xp = readerTile p s b .ln xm := by
  simp [readerTile, rawTile, hasTail, xp, xm, zm]

theorem even_initial_entry (b : Bool) :
    readerTile false .head b .lu xm = some .entryRoute := by
  simp [readerTile, xm, zm]

theorem odd_initial_input (b : Bool) :
    readerTile true .head b .lu zm = some (.north (.lo true .head 3)) := by
  simp [readerTile, rawTile, hasTail, zm, xp]

end Tile.Section4.Round3.Q6StructuralReader

#check Tile.Section4.Round3.Q6StructuralReader.lu_to_ln
#print axioms Tile.Section4.Round3.Q6StructuralReader.lu_to_ln
#check Tile.Section4.Round3.Q6StructuralReader.even_initial_entry
#print axioms Tile.Section4.Round3.Q6StructuralReader.even_initial_entry
