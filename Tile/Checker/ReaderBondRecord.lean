/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.TreeStock

@[expose] public section


/-!
# Shared entry / branch bond records

An entry row exposes two nonblank branch bonds. A branch row selects one of
those same labels and places it on the facing side. Label ids are zero-based
and their numeric face codes are successors. The xm labels belong to the
individual rows; the two side labels form the shared record.

These are constructor laws only. Connecting the rows to actual stock indices
requires the structural row references emitted by the stock generator.
-/

set_option autoImplicit false

namespace Tile.Checker.ReaderBondRecord

open TreeStock

/-- Both branches of the same reader entry, with bounded nonblank label ids. -/
structure Bonds (labelCount : Nat) where
  falseID : Fin labelCount
  trueID : Fin labelCount

/-- A row's own xm label and its shared branch-bond record. -/
structure RowLabels (labelCount : Nat) where
  xmID : Fin labelCount
  bonds : Bonds labelCount

/-- Select the same numeric side code at the entry and its facing branch. -/
def Bonds.code {n : Nat} (bonds : Bonds n) (bit : Bool) : Nat :=
  (if bit then bonds.trueID else bonds.falseID).val + 1

/-- Both branch bonds are nonblank by their representation. -/
theorem Bonds.code_ne_zero {n : Nat} (bonds : Bonds n) (bit : Bool) :
    bonds.code bit ≠ 0 := Nat.succ_ne_zero _

/-- Entry row: xm input, the false branch on ym and true branch on yp. -/
def entry {n : Nat} (labels : RowLabels n) : TileRow :=
  ⟨labels.xmID.val + 1, 0, labels.bonds.code false, labels.bonds.code true, 0, 0⟩

/-- Branch row: the selected bond faces back toward the entry. -/
def guard {n : Nat} (labels : RowLabels n) (bit : Bool) : TileRow :=
  ⟨labels.xmID.val + 1, 0,
    if bit then labels.bonds.code bit else 0,
    if bit then 0 else labels.bonds.code bit, 0, 0⟩

/-- The selected entry face is the shared branch code. -/
theorem entry_side {n : Nat} (labels : RowLabels n) (bit : Bool) :
    (entry labels).code (if bit then yp else ym) = labels.bonds.code bit := by
  cases bit <;> rfl

/-- Entries and guards may have different xm inputs while selecting the
same two-label record. Their side match and the nonzero bond are automatic. -/
theorem guard_entry_match {n : Nat} (entryXm guardXm : Fin n)
    (bonds : Bonds n) (bit : Bool) :
    let e := entry ⟨entryXm, bonds⟩
    let g := guard ⟨guardXm, bonds⟩ bit
    let bond := e.code (if bit then yp else ym)
    g = (⟨g.xmCode, 0, if bit then bond else 0,
      if bit then 0 else bond, 0, 0⟩ : TileRow) ∧ bond ≠ 0 := by
  cases bit <;> exact ⟨rfl, Nat.succ_ne_zero _⟩

/-- Every generated guard has the original blank positive-z face. -/
theorem guard_blank_zp {n : Nat} (labels : RowLabels n) (bit : Bool) :
    (guard labels bit).code zp = 0 := by
  cases bit <;> rfl

end Tile.Checker.ReaderBondRecord
