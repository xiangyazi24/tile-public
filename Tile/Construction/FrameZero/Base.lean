/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.FrameZero.Seed
public import Tile.Construction.FrameZero.DropFamily
public import Tile.Construction.FrameZero.Core

@[expose] public section


/-! Source-primary Z10B before framing. The seed block contains the restricted
support, word controllers and two singleton roots. The DROP block contains
the public and private source writers. The core contains odd stations, working
reset, periodic return, seal and the two repaired PROBE components. Their
physical union is right-associated as seed ∪ (DROP ∪ core); component overlap
is permitted. The catalog owns framing. No frozen-stock equality or stock
cardinality is asserted here. -/
set_option autoImplicit false
namespace Tile.Construction.FrameZero.Z10BStructural
open Tile.Checker.FiniteSingletonTrace

/-- The complete source-role union before any installed frame is applied. -/
def base : Tile.Construction.Family.Family String :=
  Tile.Construction.FrameZero.Seed.family.union
    (Tile.Construction.FrameZero.Drop.family.union Tile.Construction.FrameZero.Core.coreFamily)

/-- Physical stock of the source union, with the same right association as
the family constructor. This exposes component provenance to the catalog. -/
theorem base_stock : base.stock =
    Tile.Construction.FrameZero.Seed.family.stock ∪
      (Tile.Construction.FrameZero.Drop.family.stock ∪
          Tile.Construction.FrameZero.Core.coreFamily.stock) := by
  simp only [base, Tile.Construction.Family.Family.stock_union]

/-- A source-base tile comes from the seed, one of the DROP writers, or the
six-component core. This membership interface does not require disjointness. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ base.stock ↔
      t ∈ Tile.Construction.FrameZero.Seed.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Drop.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Core.coreFamily.stock := by
  simp only [base_stock, Finset.mem_union]

#print axioms base_stock
#print axioms mem_base_stock
end Tile.Construction.FrameZero.Z10BStructural
