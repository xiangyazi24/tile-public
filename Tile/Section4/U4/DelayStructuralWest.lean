/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Inventory
public import Tile.Section4.U4.DelayStructuralControl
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

namespace Tile.Section4.U4.DelayStructuralWest

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.DelayStructuralControl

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

def baseTile (i : Fin 30) : PhysicalTile 3 WestPort := fun e =>
  if e = xp then some (incoming i)
  else if e = xm then some (outgoing i)
  else none

def baseFamily : Family WestPort where
  Index := Fin 30
  fintype := inferInstance
  gen := baseTile

abbrev Params := Mode × Parity × DState

abbrev WestIndex :=
  {v : Params // continuing (keyOf v.2.2) = true} × Fin 30

opaque westIndexFintype : Fintype WestIndex := inferInstance

/-- The finite reachable-key stock constructor. The final and dormant
states are filtered by the same source control predicate; equal keys from
distinct states collapse in `Family.stock`. The index is semantic control
data, not an occurrence or a numeric generated-stock row. -/
def allWestFamily : Family WestLabel :=
  { Index := WestIndex
    fintype := westIndexFintype
    gen := fun x => westTile x.1.val.1 x.1.val.2.1
      (keyOf x.1.val.2.2) x.2 }

/-- This is the tile template used by a structural return-segment route. -/
def westPiece (μ : Mode) (p : Parity) (k : DKey) :
    List (Position 3 × PhysicalTile 3 WestLabel) :=
  (List.finRange 30).map fun i => (pos (29 - (i.val : Int)) 8 5, westTile μ p k i)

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

theorem west_first_in (μ : Mode) (p : Parity) (k : DKey) :
    westTile μ p k ⟨0, by omega⟩ xp = some (label μ p k .entrance) := by
  simpa [incoming] using (west_faces μ p k ⟨0, by omega⟩).1

theorem west_last_out (μ : Mode) (p : Parity) (k : DKey) :
    westTile μ p k ⟨29, by omega⟩ xm = some (label μ p k .arrive) := by
  simpa [outgoing] using (west_faces μ p k ⟨29, by omega⟩).2

/-- A finite reachable key is selected from an actual driver state. This
avoids treating `DKey.live`, true for every non-dormant Nat phase, as finite. -/
def westFamily (μ : Mode) (p : Parity) (k : DKey) : Family WestLabel where
  Index := Fin 30
  fintype := inferInstance
  gen := westTile μ p k

/-- The actual tile at each reachable continuing west position occurs in
the receiving face fibre of the source-native family. This is the local
receiver fact used by the structural return-segment template. -/
theorem west_receiver (μ : Mode) (p : Parity) (s : DState) (i : Fin 30)
    (hs : continuing (keyOf s) = true) :
    westTile μ p (keyOf s) i ∈
      (westFamily μ p (keyOf s)).fibre xp
        (some (label μ p (keyOf s) (incoming i))) := by
  refine (Family.mem_fibre (F := westFamily μ p (keyOf s)) (e := xp)
    (p := some (label μ p (keyOf s) (incoming i)))).2 ?_
  constructor
  · have hmem := Family.gen_mem_stock (westFamily μ p (keyOf s)) i
    simpa [westFamily] using hmem
  · exact (west_faces μ p (keyOf s) i).1

/-- The receiver of the edge exposed by tile `i` is the tile at `i+1` in
the source route piece. Repeated stations use the same label and tile type;
their geometry is supplied by offsets of `westPiece`. -/
theorem west_next_receiver (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 30) (hi : i.val + 1 < 30)
    (hs : continuing (keyOf s) = true) :
    westTile μ p (keyOf s) ⟨i.val + 1, hi⟩ ∈
      (westFamily μ p (keyOf s)).fibre xp (westTile μ p (keyOf s) i xm) := by
  rw [west_edge_matches μ p (keyOf s) i hi]
  exact west_receiver μ p s ⟨i.val + 1, hi⟩ hs

end Tile.Section4.U4.DelayStructuralWest
