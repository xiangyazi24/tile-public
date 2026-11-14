/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.LocatedTreeRef
public import Tile.Checker.ReaderBondRecord

@[expose] public section


/-!
# Shared-record rows and reader references

Rows are rendered before any station references are defined. An entry and
a guard each carry their own xm label and the same selected pair of branch
labels. Typed paths then name both rows in that one completed tree. A guard
does not choose a unique entry path: distinct occurrences may select their
own entry references with the same bond record.

The first six indices and coordinates are constructor projections. Their
remaining ordered suffixes are data. Consequently the original sixth-row,
matching-bond, and blank-zp conclusions follow from generic path laws and
the two bit cases, independently of the state type or number of stations.
-/

set_option autoImplicit false
namespace Tile.Checker.ReaderStock

open Tile.Geometry TreeStock ReaderBondRecord
open LocatedTree (MarkedRef)

/-- Ordinary stock rows retain all six scalar face codes. Required reader
rows use constructor data so that typed references cannot select raw rows. -/
inductive Row (labelCount : Nat) where
  | ordinary (row : TileRow)
  | entry (labels : RowLabels labelCount)
  | guard (labels : RowLabels labelCount) (bit : Bool)

/-- The actual six-face value stored in the public stock tree. -/
def Row.render {N : Nat} : Row N → TileRow
  | .ordinary row => row
  | .entry labels => ReaderBondRecord.entry labels
  | .guard labels bit => ReaderBondRecord.guard labels bit

/-- A data marker can end only at an entry with this shared bond pair. -/
inductive EntryMark {N : Nat} (bonds : Bonds N) : Row N → Type where
  | intro (xm : Fin N) : EntryMark bonds (.entry ⟨xm, bonds⟩)

/-- A data marker can end only at the requested bit's guard with this pair. -/
inductive GuardMark {N : Nat} (bonds : Bonds N) (bit : Bool) : Row N → Type where
  | intro (xm : Fin N) : GuardMark bonds bit (.guard ⟨xm, bonds⟩ bit)

/-- A typed entry path in the same completed row tree used by the stock. -/
abbrev EntryRef {N lo n : Nat} (tree : LocatedTree (fun _ => Row N) lo n)
    (bonds : Bonds N) := MarkedRef (EntryMark bonds) tree

/-- The guard path is indexed by its bit and bond pair, not an EN ordinal. -/
abbrev GuardRef {N lo n : Nat} (tree : LocatedTree (fun _ => Row N) lo n)
    (bonds : Bonds N) (bit : Bool) := MarkedRef (GuardMark bonds bit) tree

/-- Constructor markers force the exact original guard equation. -/
theorem marked_guard_entry {N : Nat} {bonds : Bonds N} {bit : Bool}
    {e g : Row N} (em : EntryMark bonds e) (gm : GuardMark bonds bit g) :
    let entry := e.render
    let guard := g.render
    let bond := entry.code (if bit then yp else ym)
    guard = (⟨guard.xmCode, 0, if bit then bond else 0,
      if bit then 0 else bond, 0, 0⟩ : TileRow) ∧ bond ≠ 0 := by
  cases em with
  | intro entryXm =>
      cases gm with
      | intro guardXm => exact guard_entry_match entryXm guardXm bonds bit

/-- Blank zp is a constructor consequence at any marked guard. -/
theorem marked_guard_blank {N : Nat} {bonds : Bonds N} {bit : Bool}
    {g : Row N} (gm : GuardMark bonds bit g) : g.render.code zp = 0 := by
  cases gm with
  | intro xm => exact guard_blank_zp ⟨xm, bonds⟩ bit

/-- The seven existing geometry alternatives, intrinsically indexed by
the bit controlling the sixth reader position. -/
inductive GeometryKind : Bool → Type where
  | g0 : GeometryKind false
  | g1 : GeometryKind true
  | g2 : GeometryKind true
  | g3 : GeometryKind false
  | g4 : GeometryKind false
  | g5 : GeometryKind false
  | g6 : GeometryKind true

/-- Preserve the existing qgeoOf/qgeom numeric tags. -/
def GeometryKind.ordinal : {bit : Bool} → GeometryKind bit → Nat
  | _, .g0 => 0
  | _, .g1 => 1
  | _, .g2 => 2
  | _, .g3 => 3
  | _, .g4 => 4
  | _, .g5 => 5
  | _, .g6 => 6

/-- All geometry differences after the fixed reader prefix remain data. -/
structure GeometryCatalog where
  tail0 : List (Position 3)
  tail1 : List (Position 3)
  tail2 : List (Position 3)
  tail3 : List (Position 3)
  tail4 : List (Position 3)
  tail5 : List (Position 3)
  tail6 : List (Position 3)

/-- The first six source-reader positions, including the read-bit branch. -/
def readerPrefix (bit : Bool) : List (Position 3) :=
  [pos (-1) 1 1, pos 0 1 1, pos 1 1 1, pos 1 1 0, pos 2 1 0,
    pos 2 (if bit then 2 else 0) 0]

/-- A geometry retains its exact ordered suffix after the common prefix. -/
def GeometryKind.coordinates (catalog : GeometryCatalog) {bit : Bool}
    (kind : GeometryKind bit) : List (Position 3) :=
  readerPrefix bit ++ match kind with
    | .g0 => catalog.tail0
    | .g1 => catalog.tail1
    | .g2 => catalog.tail2
    | .g3 => catalog.tail3
    | .g4 => catalog.tail4
    | .g5 => catalog.tail5
    | .g6 => catalog.tail6

/-- The public qgeom convention, including its original empty default. -/
def GeometryCatalog.at (catalog : GeometryCatalog) : Nat → List (Position 3)
  | 0 => GeometryKind.g0.coordinates catalog
  | 1 => GeometryKind.g1.coordinates catalog
  | 2 => GeometryKind.g2.coordinates catalog
  | 3 => GeometryKind.g3.coordinates catalog
  | 4 => GeometryKind.g4.coordinates catalog
  | 5 => GeometryKind.g5.coordinates catalog
  | 6 => GeometryKind.g6.coordinates catalog
  | _ => []

/-- Geometry lookup agrees with the typed alternative by seven constructor
cases, not by a proof for each generated state or station. -/
theorem GeometryCatalog.at_ordinal (catalog : GeometryCatalog) {bit : Bool}
    (kind : GeometryKind bit) : catalog.at kind.ordinal = kind.coordinates catalog := by
  cases kind <;> rfl

/-- One occurrence supplies two paths with the same bond pair. There are no
stored lookup equations, guard bridge proofs, or model-level assumptions. -/
structure Reader {N n : Nat} (tree : LocatedTree (fun _ => Row N) 0 n) (bit : Bool) where
  bonds : Bonds N
  entry : EntryRef tree bonds
  guard : GuardRef tree bonds bit
  lu : Nat
  ln : Nat
  pb : Nat
  bl : Nat
  tail : List Nat
  geometry : GeometryKind bit

namespace Reader
variable {N n : Nat} {tree : LocatedTree (fun _ => Row N) 0 n} {bit : Bool}

/-- qidx is a projection of one occurrence, with its fifth and sixth slots
computed from the actual stock paths. Every other ordinal retains its order. -/
def indices (reader : Reader tree bit) : List Nat :=
  [reader.lu, reader.ln, reader.pb, reader.bl, reader.entry.ordinal, reader.guard.ordinal] ++
    reader.tail

theorem entry_slot (reader : Reader tree bit) :
    reader.indices[4]? = some reader.entry.ordinal := rfl

theorem guard_slot (reader : Reader tree bit) :
    reader.indices[5]? = some reader.guard.ordinal := rfl

/-- The old guard bridge, now stated over the actual erased stock rows and
the original defaulting lookups of qidx slots four and five. -/
theorem guard_bridge (reader : Reader tree bit) :
    let rows := tree.render (fun _ => Row.render)
    let guard := (rows.get? ((reader.indices[5]?).getD 0)).getD blankRow
    let entry := (rows.get? ((reader.indices[4]?).getD 0)).getD blankRow
    let bond := entry.code (if bit then yp else ym)
    guard = (⟨guard.xmCode, 0, if bit then bond else 0,
      if bit then 0 else bond, 0, 0⟩ : TileRow) ∧ bond ≠ 0 := by
  simp only [guard_slot, entry_slot, Option.getD_some,
    reader.guard.lookup Row.render, reader.entry.lookup Row.render]
  exact marked_guard_entry reader.entry.marker reader.guard.marker

/-- Actual stock lookup at the sixth ordinal has a blank positive-z face. -/
theorem guard_blank (reader : Reader tree bit) :
    (((tree.render (fun _ => Row.render)).get?
      ((reader.indices[5]?).getD 0)).getD blankRow).code zp = 0 := by
  simp only [guard_slot, Option.getD_some, reader.guard.lookup Row.render]
  exact marked_guard_blank reader.guard.marker

/-- Preserve the public zip definition of the station template. -/
def template (reader : Reader tree bit) (catalog : GeometryCatalog) :
    List (Position 3 × Nat) :=
  (catalog.at reader.geometry.ordinal).zip reader.indices

/-- The sixth occurrence is forced jointly by the bit-indexed geometry
and the guard reference, for arbitrary ordered suffixes. -/
theorem template_guard (reader : Reader tree bit) (catalog : GeometryCatalog) :
    (reader.template catalog)[5]? =
      some (pos 2 (if bit then 2 else 0) 0, (reader.indices[5]?).getD 0) := by
  rw [template, GeometryCatalog.at_ordinal]
  cases bit <;> rfl

end Reader
end Tile.Checker.ReaderStock
