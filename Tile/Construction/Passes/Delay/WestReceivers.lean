/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.WestSpelling

@[expose] public section


/-!
The DELAY west chain has one receiver for each entrance or internal edge
within its own keyed family.  The proof decodes the source edge number;
it never searches the generated DELAY stock or distinguishes duplicate
station occurrences.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.WestReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.West

def incomingCode : WestPort → Nat
  | .entrance => 0
  | .edge i => i.val + 1
  | .arrive => 30

theorem incomingCode_incoming (i : Fin 30) :
    incomingCode (incoming i) = i.val := by
  by_cases hi : i.val = 0
  · simp [incoming, incomingCode, hi]
  · simp [incoming, incomingCode, hi]
    omega

theorem incoming_injective : Function.Injective incoming := by
  intro i j h
  apply Fin.ext
  have hc := congrArg incomingCode h
  simpa only [incomingCode_incoming] using hc

end Tile.Construction.Passes.Delay.WestReceivers
