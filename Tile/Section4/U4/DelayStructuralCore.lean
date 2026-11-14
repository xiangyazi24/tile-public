/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralWestSpelling
public import Tile.Section4.U4.DelayStructuralWestReceivers

@[expose] public section


/-!
Semantic DELAY glue identities.  Driver state and transition data come from
the existing `DelayGenerated.Driver`; physical positions and repeated pass
numbers are absent from these keys.  The constructors distinguish source
families of wires but do not tag a tile occurrence.  Shared LO, reset and
launch ports use the same identity at every source role that emits them.

This is the local typed alphabet for the operational DELAY family.  The
sixteen demo seed-only types form a separate fixture in the local program.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralCore

open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralWest

structure Transition where
  parity : Parity
  current : DState
  readBit : Bool
  writtenBit : Bool
  next : DState
  deriving DecidableEq

inductive StoreEdge where
  | saSa2 | saSb | sbSc
  deriving DecidableEq

/-- The north17 base port spelling before the `~mode` suffix. Reader labels
use the smaller state/bit keys; store and return labels use the full edge. -/
inductive NorthPort where
  | lo (parity : Parity) (state : DState) (level : Nat)
  | ln (parity : Parity) (state : DState) (edge : Fin 2)
  | bi (parity : Parity) (state : DState)
  | cp (parity : Parity) (state : DState)
  | branch (parity : Parity) (state : DState) (bit : Bool)
  | q (parity : Parity) (state : DState) (bit : Bool)
  | d (parity : Parity) (state : DState) (bit : Bool)
  | sa (parity : Parity) (state : DState) (readBit : Bool)
  | store (transition : Transition) (edge : StoreEdge)
  | northPath (transition : Transition) (edge : Nat)
  | evenJog (transition : Transition) (edge : Fin 2)
  | evenDrop (transition : Transition) (edge : Fin 2)
  | oddRepair (transition : Transition) (edge : Nat)
  | returnPath (transition : Transition) (edge : Nat)
  | bridge (transition : Transition) (number : Fin 2) (outgoing : Bool)
  deriving DecidableEq

inductive GuidePort where
  | entrance | edge (i : Fin 62) | fork
  deriving DecidableEq

inductive ExcursionPort where
  | entrance | edge (i : Nat) | exit
  deriving DecidableEq

/-- The generated `DKey.dormant` collapses several distinct source dead
reset wires.  A station fork retains its target state for those wires;
live return routes continue to use the canonical reset key. -/
inductive ResetToken where
  | live (key : DKey)
  | dormant (state : DState)
  deriving DecidableEq

def resetToken (s : DState) : ResetToken :=
  match keyOf s with
  | .dormant => .dormant s
  | key => .live key

/-- Local source serial wires.  A reset key and mode are attached at the
outer `Label.route` constructor, so translated copies reuse these keys. -/
inductive RoutePort where
  | tailEdge (i : Nat)
  | tailFork
  | lowerStart (first : Bool)
  | upperStart
  | lowerEdge (first : Bool) (i : Nat)
  | headEdge (i : Nat)
  | excursionEdge (i : Nat)
  deriving DecidableEq

inductive Label where
  | north (mode : Mode) (port : NorthPort)
  | guide (mode : Mode) (parity : Parity) (next : DState) (port : GuidePort)
  | excursion (mode : Mode) (parity : Parity) (key : DKey)
      (port : ExcursionPort)
  | resetStart (mode : Mode) (parity : Parity) (key : ResetToken)
  | west (port : WestLabel)
  | route (mode : Mode) (parity : Parity) (key : DKey) (port : RoutePort)
  | gate (mode : Mode) (launchParity : Parity)
  deriving DecidableEq

end Tile.Section4.U4.DelayStructuralCore
