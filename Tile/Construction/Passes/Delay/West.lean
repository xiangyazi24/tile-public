/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.Inventory
public import Tile.Construction.Passes.Delay.Control
public import Tile.Checker.TreeStock
public import Mathlib.Tactic

@[expose] public section


/-!
The thirty westbound tiles in each continuing DELAY return segment.

Source: `c43_r1_restart_concrete.py:128-145,218-230` and
`design-round3/TRAVEL/geo.py:120,153-169`. The lower path supplies the
entrance at `(30,8,5)`, the thirty west tiles occupy `(29-k,8,5)`, and the
middle fork receives the exit at `(-1,8,5)`. These boundary tiles are not
members of this family. The same key and port are reused at every station;
station occurrence is a position offset, not a glue component.

This typed family is a new source construction. No equality with the old
sorted-row stock IDs or whole DELAY stock is asserted here.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.West

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control

/-- The two shared boundary wires and the twenty-nine internal edges. -/
inductive WestPort where
  | entrance
  | edge (k : Fin 29)
  | arrive
  deriving DecidableEq

/-- Physical label identity: mode, parity and reset key, but no station number. -/
structure WestLabel where
  mode : Mode
  parity : Parity
  key : DKey
  port : WestPort
  deriving DecidableEq

def incoming (i : Fin 30) : WestPort :=
  if i.val = 0 then .entrance else .edge ⟨i.val - 1, by omega⟩

def outgoing (i : Fin 30) : WestPort :=
  if h : i.val + 1 < 30 then .edge ⟨i.val, by omega⟩ else .arrive

def label (μ : Mode) (p : Parity) (k : DKey) (g : WestPort) : WestLabel :=
  ⟨μ, p, k, g⟩

def continuing : DKey → Bool
  | .idle _ => true
  | .deposit _ _ _ false => true
  | _ => false

/-- A west tile's `xp` receives from its east neighbor and its `xm` emits
to the west neighbor. All other faces are blank. -/
def westTile (μ : Mode) (p : Parity) (k : DKey) (i : Fin 30) :
    PhysicalTile 3 WestLabel := fun e =>
  if e = xp then some (label μ p k (incoming i))
  else if e = xm then some (label μ p k (outgoing i))
  else none

theorem west_faces (μ : Mode) (p : Parity) (k : DKey) (i : Fin 30) :
    westTile μ p k i xp = some (label μ p k (incoming i)) ∧
    westTile μ p k i xm = some (label μ p k (outgoing i)) := by
  constructor <;> simp [westTile, xp, xm]

theorem west_edge_matches (μ : Mode) (p : Parity) (k : DKey)
    (i : Fin 30) (hi : i.val + 1 < 30) :
    westTile μ p k i xm =
      westTile μ p k ⟨i.val + 1, hi⟩ xp := by
  rw [(west_faces μ p k i).2, (west_faces μ p k ⟨i.val + 1, hi⟩).1]
  simp [incoming, outgoing, hi]

theorem west_last_out (μ : Mode) (p : Parity) (k : DKey) :
    westTile μ p k ⟨29, by omega⟩ xm = some (label μ p k .arrive) := by
  simpa [outgoing] using (west_faces μ p k ⟨29, by omega⟩).2

end Tile.Construction.Passes.Delay.West
