/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Inventory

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

namespace Tile.Section4.Round3.Q6StructuralIndex

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Section4.U4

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

def family : Family Label where
  Index := R.Index
  gen := R.gen

@[simp] theorem family_stock : R.family.stock = R.stock := Family.stock_ofFinset R.stock

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

theorem gen_surjective (i : R.Index) : ∃ r : R.RawIndex, R.faces r = R.gen i :=
  R.mem_stock_iff.mp i.2

/-- A positive bond from a local-stock producer is exactly a generated role
with the matching opposite face. The same theorem applies to shared six-face
aliases because it asks for existence of a source role, not uniqueness. -/
theorem mem_receivers_iff (S : System 3 Label) (hstock : S.tileSet = R.stock)
    (hpos : ∀ l, 0 < S.glue.strength l)
    (u t : PhysicalTile 3 Label) (e : Direction 3) (l : Label)
    (hu : u e = some l) :
    t ∈ incomingTiles S u e ↔
      ∃ r : R.RawIndex, R.faces r = t ∧ t e.opposite = some l := by
  rw [mem_incomingTiles, hstock, hu]
  constructor
  · rintro ⟨ht, hb⟩
    obtain ⟨r, hr⟩ := R.mem_stock_iff.mp ht
    refine ⟨r, hr, ?_⟩
    have hb' : 0 < S.glue.bond (t e.opposite) (some l) := hb
    obtain ⟨g, hg, hgl, -⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hb'
    rw [hg, Option.some.inj hgl]
  · rintro ⟨r, hr, he⟩
    refine ⟨R.mem_stock_iff.mpr ⟨r, hr⟩, ?_⟩
    show 0 < S.glue.bond (t e.opposite) (some l)
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr ⟨l, he, rfl, hpos l⟩

end Recipe

end Tile.Section4.Round3.Q6StructuralIndex

#check Tile.Section4.Round3.Q6StructuralIndex.Recipe.mem_receivers_iff
#print axioms Tile.Section4.Round3.Q6StructuralIndex.Recipe.mem_receivers_iff
