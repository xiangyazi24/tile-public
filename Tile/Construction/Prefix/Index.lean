/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.Inventory

@[expose] public section


/-!
# Physical-key quotient for Q6SER source roles

The source constructors may emit the same six-face tile from several semantic
roles. `Index` identifies those occurrences at the physical boundary. This is
the reusable quotient mechanism; a Q6SER recipe still has to supply its actual
station, return, seal, probe, and support constructors. No generated row number
or whole-stock certificate enters this module.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

/-- An explicit finite source-role generator, before six-face deduplication. -/
structure Recipe (Label : Type) where
  RawIndex : Type
  [finite : Fintype RawIndex]
  faces : RawIndex → PhysicalTile 3 Label

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

/-- Physical equality, rather than source occurrence, is the tile identity. -/
def stock : Finset (PhysicalTile 3 Label) := Finset.univ.image R.faces

/-- Canonical physical indices are exactly the generated six-face keys. -/
abbrev Index := {t : PhysicalTile 3 Label // t ∈ R.stock}

instance : Fintype R.Index := Finset.fintypeCoeSort R.stock

def gen (i : R.Index) : PhysicalTile 3 Label := i.1

def family : Tile.Construction.Family.Family Label where
  Index := R.Index
  gen := R.gen

@[simp] theorem family_stock : R.family.stock = R.stock :=
    Tile.Construction.Family.Family.stock_ofFinset R.stock

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

theorem gen_surjective (i : R.Index) : ∃ r : R.RawIndex, R.faces r = R.gen i :=
  R.mem_stock_iff.mp i.2

end Recipe

end Tile.Construction.Prefix.Index
