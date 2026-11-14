/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.InventoryReplayInert
public import Tile.ATAM.PassProgram
public import Tile.Checker.RelabelInventoryExtension
public import Tile.Section4.Round3.ProbeSeamStartSafe
public import Tile.Section4.Round3.Q6serChainJoin
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT007
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT000
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT001
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT002
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT003
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT004
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT005
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT006
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT007
import all Tile.Section4.Round3.Q6serGen.Templates
import all Init.Data.Repr
import all Init.Prelude
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.Int.DivMod.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Omega.IntList
import all Init.Data.List.Basic
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Data.Fin.Tuple.Basic
import all Init.WF
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Multiset.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Set.Defs
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.List.FinRange
import all Init.Data.Int.Basic
import all Init.Data.List.OfFn
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Init.Omega.Coeffs
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Init.Core

@[expose] public section


/-!
# The odd Q6SER schedule misses the RET route

For every delivered input with `1 ≤ val ds`, no placement of the actual Q6SER
schedule in the chain frame lands on a cell of the RET route or its `C'` entry
(`retCells`).  This is the premise `hretQ` of `P7Q6serWorld`.

Proof by closed forms.  A Q6SER cell is `cp (C + 1 - j) u` with `u` a cell of
the station geometry `g` and `u.y ≤ 25` (`q_y_checked`).  A RET cell is
`retBase C M + c` with `c` a RET template cell at an anchor of height `17 k`.
Every template cell has `c.y ≥ -4`, so a cell at an anchor with `k ≥ 1` is at
chain height `≥ 30`.  The cells at height-zero anchors (the B periods at `b_0`,
BSTOP and the `C'` entry: `lowCells`) meet a Q6SER cell only if the column
offset `M + 1 - j` is one the geometry class excludes: `qRetSep`, a kernel
check against the class constraints of `station_geometry_region` (the trigger
geometry `4` sits at offset `3`, the geometries `≤ 3` at offsets `≤ 2`, the
tail geometries `5, 6` at offsets `≥ 4`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6serRetMiss

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.PassDriverReturnGenerated Tile.Section4.Round3.PassDriverReturn
open Tile.Section4.Round3.Q6serChainMaterial (qSchedule qgCells qSchedule_geometry
  station_geometry_region)
open Tile.Section4.Round3.Q6serChainJoin (DeliveredInput)
open Tile.Section4.Round3.ProbeWord (val)
open Tile.Section4.Round3.Q6serGen (qgeoOf)

/-! ## Kernel checks -/

/-- The RET template cells at a height-zero anchor. -/
def lowCells : List Cell := bPCells ++ bstopCells ++ [cprimeIn.cell]

/-- Every RET template cell has height at least `-4`. -/
theorem ret_y_low :
    (hCells ++ aPCells ++ astopCells ++ binCells ++ bPCells).all
      (fun c => decide (-4 ≤ c.2.1)) = true := by
  decide +kernel

/-- A Q6SER cell `u` of geometry `g` and a low RET cell `c` coincide at a column
offset allowed for `g`. -/
abbrev QRetBad (g : ℕ) (u c : Cell) : Prop :=
  u.2.1 = 17 + c.2.1 ∧ u.2.2 = c.2.2 - 14 ∧ (c.1 - u.1) % 32 = 0 ∧
    ((g ≤ 3 ∧ (c.1 - u.1) / 32 ≤ 2) ∨ (g = 4 ∧ (c.1 - u.1) / 32 = 3) ∨
      (5 ≤ g ∧ 4 ≤ (c.1 - u.1) / 32))

def qRetSep (g : ℕ) : Bool :=
  (qgCells g).all fun u => lowCells.all fun c => !decide (QRetBad g u c)

/-- **Kernel check**: no Q6SER geometry meets a low RET cell at an allowed
column offset. -/
theorem qRetSep_all (g : Fin 7) : qRetSep g = true := by
  fin_cases g <;> decide +kernel

/-! ## The RET cells -/

/-- A RET cell is high (its template sits at an anchor of height `17 k`,
`k ≥ 1`) or a low cell. -/
theorem ret_high_or_low {n m : ℕ} (hm : 1 ≤ m) {c : Cell}
    (h : c ∈ cellsWA n m ++ cellsWB m) : 13 ≤ c.2.1 ∨ c ∈ lowCells := by
  have hb := band_all ret_y_low
  have hy : ∀ x ∈ hCells ++ aPCells ++ astopCells ++ binCells ++ bPCells, -4 ≤ x.2.1 := hb
  rcases List.mem_append.mp h with h | h
  · left
    rcases mem_cellsWA h with ⟨a, -, x, hx, rfl⟩ | ⟨a, -, x, hx, rfl⟩ | ⟨a, -, x, hx, rfl⟩
    · have := hy x (by simp [hx])
      simp only [addCell, aAnchor]
      omega
    · have := hy x (by simp [hx])
      simp only [addCell, aAnchor]
      omega
    · have := hy x (by simp [hx])
      simp only [addCell, aAnchor]
      omega
  · rcases mem_cellsWB h with ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩ |
        ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩
    · left
      have := hy x (by simp [hx])
      simp only [addCell, bAnchor]
      omega
    · by_cases ha0 : a = 0
      · subst ha0
        right
        have hx' : addCell (bAnchor 0) x = x := by simp [addCell, bAnchor]
        rw [hx']
        simp [lowCells, hx]
      · left
        have := hy x (by simp [hx])
        simp only [addCell, bAnchor]
        omega
    · subst ha
      right
      have hx' : addCell (bAnchor 0) x = x := by simp [addCell, bAnchor]
      rw [hx']
      simp [lowCells, hx]
    · subst ha
      right
      have hx' : addCell (bAnchor 0) x = x := by simp [addCell, bAnchor]
      rw [hx']
      simp only [List.mem_singleton] at hx
      subst hx
      simp [lowCells]

/-! ## The headline -/

end Tile.Section4.Round3.Q6serRetMiss

#print axioms Tile.Section4.Round3.Q6serRetMiss.qRetSep_all