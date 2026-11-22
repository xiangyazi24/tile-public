/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.FrameZero.ProbeSemantics
public import Tile.Construction.Prefix.OddFamily
public import Tile.Construction.Prefix.WorkingReset
public import Tile.Construction.Prefix.Return
public import Tile.Construction.Prefix.SealLN

@[expose] public section


/-! Six source components of frame-zero Z10B, with the PROBE repair already
applied. Seed support and both DROP7 writers remain separate summands of the
complete source base. No frozen-stock correspondence or cardinality is asserted. -/
set_option autoImplicit false
namespace Tile.Construction.FrameZero.Core
open Tile.Checker.FiniteSingletonTrace

/-- The existing odd-station, reset, return, seal and repaired PROBE components. -/
def coreFamily : Tile.Construction.Family.Family String :=
  Tile.Construction.Prefix.OddFamily.stringFamily.union
    (Tile.Construction.Prefix.WorkingReset.family.union
      (Tile.Construction.Prefix.Return.family.union
        (Tile.Construction.Prefix.SealLN.family.union
          (Tile.Construction.FrameZero.Probe.stationFamily.union
              Tile.Construction.FrameZero.Probe.resetFamily))))

/-- Physical union of the six source stocks, retaining their source order. -/
theorem core_stock : coreFamily.stock =
    Tile.Construction.Prefix.OddFamily.stringFamily.stock ∪
      (Tile.Construction.Prefix.WorkingReset.family.stock ∪
        (Tile.Construction.Prefix.Return.family.stock ∪
          (Tile.Construction.Prefix.SealLN.family.stock ∪
            (Tile.Construction.FrameZero.Probe.stationFamily.stock ∪
              Tile.Construction.FrameZero.Probe.resetFamily.stock)))) := by
  simp only [coreFamily, Tile.Construction.Family.Family.stock_union]

/-- Every core tile has provenance in one of the six source components. -/
theorem mem_core_stock (t : PhysicalTile 3 String) :
    t ∈ coreFamily.stock ↔
      t ∈ Tile.Construction.Prefix.OddFamily.stringFamily.stock ∨
      t ∈ Tile.Construction.Prefix.WorkingReset.family.stock ∨
      t ∈ Tile.Construction.Prefix.Return.family.stock ∨
      t ∈ Tile.Construction.Prefix.SealLN.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock := by
  simp only [core_stock, Finset.mem_union]

#print axioms core_stock
#print axioms mem_core_stock
end Tile.Construction.FrameZero.Core
