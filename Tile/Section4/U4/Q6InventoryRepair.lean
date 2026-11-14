/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Inventory
public import Tile.Section4.U4.FrozenFrames
public import Tile.Checker.TreeStock

@[expose] public section


/-!
Source-role pruning shared by Q6E and Z10B.  The legacy PROBE6 terminal
bridge and untagged race fork occur in both source stocks.  The v7g repair
removes those bridge roles and retags only the terminal fork's race-facing
`yp` port.  Q6E additionally removes the old seal head; its replacement is
owned by `FamilyOriginE.sealFamily`.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.Q6InventoryRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)

def hasPrefix (p : GluePort String) (pref : String) : Bool :=
  match p with
  | none => false
  | some s => s.startsWith pref

def isTerminalReset (p : GluePort String) : Bool :=
  match p with
  | none => false
  | some s => s.startsWith "c43-r1-reset-start[" && s.endsWith ",terminal]"

def isEvenStitchPort (p : GluePort String) : Bool :=
  hasPrefix p "c43-r1-Q6SER-working-reset-even[" ||
  hasPrefix p "c43-r1-Q6RET-even[" ||
  hasPrefix p "c43-r1-Q6SER-direct-return-even["

/-- The three source namespaces of the 297-key even reset/return splice.
The source-pin audit confirms they select all 297 additions and no direct-even
row before the splice. -/
def evenStitch (t : PhysicalTile 3 String) : Bool :=
  isEvenStitchPort (t xm) || isEvenStitchPort (t xp) ||
  isEvenStitchPort (t ym) || isEvenStitchPort (t yp) ||
  isEvenStitchPort (t zm) || isEvenStitchPort (t zp)

/-- Exactly the old three-role, two-parity terminal bridge is selected by its
private edge namespace.  The source role audit checks this predicate on both
source pins before using it in the family restriction. -/
def legacyBridge (t : PhysicalTile 3 String) : Bool :=
  hasPrefix (t xm) "c43-r1-edge[bridge," ||
  hasPrefix (t xp) "c43-r1-edge[bridge," ||
  hasPrefix (t ym) "c43-r1-edge[bridge," ||
  hasPrefix (t yp) "c43-r1-edge[bridge," ||
  hasPrefix (t zm) "c43-r1-edge[bridge," ||
  hasPrefix (t zp) "c43-r1-edge[bridge,"

/-- The untagged PROBE6 decision fork at the race handoff. -/
def terminalFork (t : PhysicalTile 3 String) : Bool :=
  hasPrefix (t xm) "c43-r1-guide-fork[" && isTerminalReset (t yp)

/-- The old, untransported even seal head, replaced by origin-e transport. -/
def oldEvenSeal (t : PhysicalTile 3 String) : Bool :=
  t ym == some "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,head,5]]"

/-- The v7g race side-zero tag changes only the fork's outward `yp` face. -/
def sideZeroFork (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  fun d => if d = yp then (t yp).map (· ++ "#side0") else t d

/-- A small semantic fork family; duplicate source indices quotient by their
six physical faces through `Family.stock`. -/
def forkReplacement (F : Family String) : Family String :=
  (F.restrict fun i => terminalFork (F.gen i) = true).map sideZeroFork

end Tile.Section4.U4.Q6InventoryRepair
