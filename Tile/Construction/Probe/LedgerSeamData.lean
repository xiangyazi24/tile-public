/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.ProbeCut
public import Tile.Construction.Probe.Word
public import Tile.Construction.Probe.RowFrame
public import Tile.Construction.Chain.TemplateBoxes
public import Tile.Construction.Probe.GuideProducer

@[expose] public section


/-!
# Finite chain seam facts and the missing-length regression

The terminal chain piece writes the last probe station's cap when the probe
word length is `m + 2`. Without that coupling, the same chain cell can lie on
a probe station's route. The finite membership and coordinate facts below
record the `n = m = 1`, `ds = [true]` example; the negative control built on them
(`Tile.Construction.Probe.LedgerChainSeparation.missing_coupling_not_disjoint`) refutes disjointness of the
actual chain write set and first-cut vacancy set. It does not construct an initial assembly.
Here `n` is a chain index, not the final R5 target parameter. The 565-bit diagnostic fixture is also
distinct from the formal R5 target-one instance (`L=2785`, `h=5273`,
`wh=13`, hence value-field length 13 and seal parameter 95).
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.LedgerSeamData

open Tile.Geometry Tile.Checker.TreeStock
open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Passes.Driver (Driver)
open Tile.Construction.Chain.Chain
open Tile.Construction.Chain.ProbeCut
open Tile.Construction.Probe.Probe
open Tile.Construction.Probe.Word
open Tile.Construction.Probe.RowFrame
open Tile.Construction.Passes.Declared (mem_listUnion)
open Tile.Checker.FiniteSingletonTrace (translateMove)

/-- The terminal chain piece writes the cap cell in its own column frame: it is a turning point
of the TC template. -/
theorem tc_cap_mem : ((31, 18, -13) : Cell) ∈ cellsK .TC :=
  Tile.Construction.Chain.TemplateBoxes.turn_mem_cellsK (by simp [chainTurns])

/-- Under the length coupling, the terminal piece at column `n + 1` writes
exactly the final station's occupied exit guard. The tail `w` has `m + 1`
bits, so the complete row has `m + 2` stations. -/
theorem tc_cap_eq_probe_final_guard (n m : ℕ) (w : List Bool)
    (hlen : w.length = m + 1) :
    cp ((n : ℤ) + 1) (31, 18, -13) =
      Position.translate (probe0Offset n m w) (pos 31 1 1) := by
  funext i
  fin_cases i <;>
    simp [cp, cellPos, addCell, col, probe0Offset, hlen,
      Position.translate_apply, pos, Nat.cast_add, Nat.cast_one] <;> ring

end Tile.Construction.Probe.LedgerSeamData

#print axioms Tile.Construction.Probe.LedgerSeamData.tc_cap_mem
#print axioms Tile.Construction.Probe.LedgerSeamData.tc_cap_eq_probe_final_guard
