/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Z10BStructuralProbeSemantics
public import Tile.Section4.Round3.Q6StructuralOddFamily
public import Tile.Section4.Round3.Q6StructuralWorkingReset
public import Tile.Section4.Round3.Q6StructuralReturn
public import Tile.Section4.Round3.Q6StructuralSealLN

@[expose] public section


/-! Six source components of frame-zero Z10B, with the PROBE repair already
applied. Seed support and both DROP7 writers remain separate summands of the
complete source base. No frozen-stock correspondence or cardinality is asserted. -/
set_option autoImplicit false
namespace Tile.Section4.U4.Z10BStructuralCore
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3

/-- The existing odd-station, reset, return, seal and repaired PROBE components. -/
def coreFamily : Family String :=
  Q6StructuralOddFamily.stringFamily.union
    (Q6StructuralWorkingReset.family.union
      (Q6StructuralReturn.family.union
        (Q6StructuralSealLN.family.union
          (Z10BStructuralProbe.stationFamily.union Z10BStructuralProbe.resetFamily))))

/-- Physical union of the six source stocks, retaining their source order. -/
theorem core_stock : coreFamily.stock =
    Q6StructuralOddFamily.stringFamily.stock ∪
      (Q6StructuralWorkingReset.family.stock ∪
        (Q6StructuralReturn.family.stock ∪
          (Q6StructuralSealLN.family.stock ∪
            (Z10BStructuralProbe.stationFamily.stock ∪
              Z10BStructuralProbe.resetFamily.stock)))) := by
  simp only [coreFamily, Family.stock_union]

/-- Every core tile has provenance in one of the six source components. -/
theorem mem_core_stock (t : PhysicalTile 3 String) :
    t ∈ coreFamily.stock ↔
      t ∈ Q6StructuralOddFamily.stringFamily.stock ∨
      t ∈ Q6StructuralWorkingReset.family.stock ∨
      t ∈ Q6StructuralReturn.family.stock ∨
      t ∈ Q6StructuralSealLN.family.stock ∨
      t ∈ Z10BStructuralProbe.stationFamily.stock ∨
      t ∈ Z10BStructuralProbe.resetFamily.stock := by
  simp only [core_stock, Finset.mem_union]

#print axioms core_stock
#print axioms mem_core_stock
end Tile.Section4.U4.Z10BStructuralCore
