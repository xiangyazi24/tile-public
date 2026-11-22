/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.OddElbowSemantic

@[expose] public section


/-!
# All-face source provenance for the actual odd SELECT elbow

The first-store rewrite is inverted as a source Slot, rather than only on
its downward face. Every unchanged slot keeps its actual original row;
the other alternatives are the three constructors at the actual first
matching store triple. No semantic role is invented for an arbitrary
numeric Kind, and no orientation conclusion is assumed.
-/
set_option autoImplicit false

namespace Tile.Construction.Select.OddElbowSource

open Tile.ATAM Tile.Geometry
open Tile.Construction.Select.Select
open Tile.Construction.Select.Decoder Tile.Construction.Select.OddElbowSemantic

attribute [local irreducible] Data.stock Data.rows

def saSlot (a : Slot) : Slot := (a.1, Tile.Construction.Passes.Cbp.Elbow.saKind a.2.1, a.2.2)
def elbowSlot (a b : Slot) : Slot :=
  (a.1 + pos 0 0 1, Tile.Construction.Passes.Cbp.Elbow.elbowKind a.2.1 b.2.1, b.2.2)
def sbSlot (b c : Slot) : Slot := (c.1, Tile.Construction.Passes.Cbp.Elbow.sbKind b.2.1 c.2.1,
    c.2.2)

end Tile.Construction.Select.OddElbowSource
