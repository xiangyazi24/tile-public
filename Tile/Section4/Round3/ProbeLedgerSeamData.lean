/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverChainProbeCut
public import Tile.Section4.Round3.ProbeWord
public import Tile.Section4.Round3.ProbeRowFrame

@[expose] public section


/-!
# Finite chain seam facts and the missing-length regression

The terminal chain piece writes the last probe station's cap when the probe
word length is `m + 2`. Without that coupling, the same chain cell can lie on
a probe station's route. The finite membership and coordinate facts below
record the `n = m = 1`, `ds = [true]` example. The final negative control
refutes disjointness of the actual chain write set and first-cut vacancy
set. It does not construct an initial assembly. Here `n` is a chain index,
not the final R5 target parameter. The 565-bit diagnostic fixture is also
distinct from the formal R5 target-one instance (`L=2785`, `h=5273`,
`wh=13`, hence value-field length 13 and seal parameter 95).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.ProbeLedgerSeamData

open Tile.Geometry Tile.Checker.TreeStock
open Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriver (Driver)
open Tile.Section4.Round3.PassDriverChain
open Tile.Section4.Round3.PassDriverChainProbeCut
open Tile.Section4.Round3.PassDriverProbe
open Tile.Section4.Round3.ProbeWord
open Tile.Section4.Round3.ProbeRowFrame
open Tile.Section4.Round3.PassDriverDeclared (mem_listUnion)
open Tile.Checker.FiniteSingletonTrace (translateMove)

/-- The terminal chain piece writes the cap cell in its own column frame. -/
theorem tc_cap_mem : ((31, 18, -13) : Cell) ∈ cellsK .TC := by
  decide +kernel

/-- The adjacent terminal-piece cell is east of the cap and is also written. -/
theorem tc_east_mem : ((32, 18, -13) : Cell) ∈ cellsK .TC := by
  decide +kernel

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

/-- The uncoupled example reaches station index three in this actual state
and reads zero; the suffix is explicitly the word after its first four bits. -/
theorem mismatch_station_mem :
    ((.p_S_b1_seen0_p00 : PState), false, (probeWord [true]).drop 4) ∈
      (probeDriver .even).stations pInitial (probeWord [true]) := by
  change ((.p_S_b1_seen0_p00 : PState), false, (probeWord [true]).drop 4) ∈
    _ :: _ :: _ ::
      ((.p_S_b1_seen0_p00 : PState), false, (probeWord [true]).drop 4) :: _
  exact List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- That station has 21 unread bits, fixing its negative-pitch origin. -/
theorem mismatch_suffix_length : ((probeWord [true]).drop 4).length = 21 := by
  decide +kernel

/-- Its emitted geometry contains the launch cell that the terminal chain
piece already occupies in the uncoupled frame. -/
theorem mismatch_launch_mem_geometry :
    pos (-1) 1 1 ∈ pgeom (pgeoOf .even .p_S_b1_seen0_p00 false) := by
  decide +kernel

/-- In the old unrestricted example, TC at column two and station index
three share `(95,18,-13)`. This is a coordinate regression, not a weakened
replacement for the coupled separation theorem. -/
theorem mismatch_launch_coordinate :
    cp 2 (31, 18, -13) =
      Position.translate (probe0Offset 1 1 (probeWord [true]).tail)
        (Position.translate ((probeDriver .even).origin 21) (pos (-1) 1 1)) := by
  funext i
  fin_cases i <;>
    norm_num [cp, cellPos, addCell, col, probe0Offset, Driver.origin_apply,
      probeDriver, Position.translate_apply, pos, probeWord,
      Tile.Section4.Round3.Q6serWord.sepSym,
      Tile.Section4.Round3.Q6serWord.bitSym, endSym]

/-- Negative control on the actual ledger separation predicate. Dropping
the word/chain coupling permits the fourth probe station to reuse the TC
cap. The witness is a scheduled route cell, not an occupied guard. -/
theorem missing_coupling_not_disjoint :
    ¬ Disjoint (chainEffect 1 1).mayWrite
      ((rowDriver 1 1 [true] 0).cutVacant pInitial true (probeTail [true] 0)) := by
  intro hdis
  have hwrite : cp 2 (31, 18, -13) ∈ (chainEffect 1 1).mayWrite := by
    apply List.mem_toFinset.mpr
    change cp 2 (31, 18, -13) ∈ (walkMoves 1 1).map Prod.fst
    decide +kernel
  have hvac : cp 2 (31, 18, -13) ∈
      (rowDriver 1 1 [true] 0).cutVacant pInitial true (probeTail [true] 0) := by
    apply Finset.mem_union_left
    apply mem_listUnion.mpr
    refine ⟨((.p_S_b1_seen0_p00 : PState), false, (probeWord [true]).drop 4), ?_, ?_⟩
    · change ((.p_S_b1_seen0_p00 : PState), false, (probeWord [true]).drop 4) ∈
        (probeDriver .even).stations pInitial (probeWord [true])
      exact mismatch_station_mem
    · have hmem : pos (-1) 1 1 ∈ (localMoves .even .p_S_b1_seen0_p00 false).map Prod.fst := by
        rw [ProbeRowChain.geom_eq]
        exact mismatch_launch_mem_geometry
      obtain ⟨move, hmove, hpos⟩ := List.mem_map.mp hmem
      apply List.mem_toFinset.mpr
      apply List.mem_map.mpr
      refine ⟨translateMove ((rowDriver 1 1 [true] 0).origin ((probeWord [true]).drop 4).length)
        (translateMove (rowOffset 1 1 [true] 0) move), ?_, ?_⟩
      · exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨move, hmove, rfl⟩, rfl⟩
      · change Position.translate ((rowDriver 1 1 [true] 0).origin ((probeWord [true]).drop 4).length)
          (Position.translate (rowOffset 1 1 [true] 0) move.1) = _
        rw [mismatch_suffix_length, rowDriver_origin,
          Position.translate_commute, hpos, rowOffset_zero]
        exact mismatch_launch_coordinate.symm
  exact Finset.disjoint_left.mp hdis hwrite hvac

end Tile.Section4.Round3.ProbeLedgerSeamData

#print axioms Tile.Section4.Round3.ProbeLedgerSeamData.tc_cap_mem
#print axioms Tile.Section4.Round3.ProbeLedgerSeamData.tc_east_mem
#print axioms Tile.Section4.Round3.ProbeLedgerSeamData.tc_cap_eq_probe_final_guard
#print axioms Tile.Section4.Round3.ProbeLedgerSeamData.mismatch_station_mem
#print axioms Tile.Section4.Round3.ProbeLedgerSeamData.mismatch_suffix_length
#print axioms Tile.Section4.Round3.ProbeLedgerSeamData.mismatch_launch_mem_geometry
#print axioms Tile.Section4.Round3.ProbeLedgerSeamData.mismatch_launch_coordinate
#print axioms Tile.Section4.Round3.ProbeLedgerSeamData.missing_coupling_not_disjoint
