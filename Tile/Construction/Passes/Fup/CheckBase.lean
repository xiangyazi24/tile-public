/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.RowType

@[expose] public section

/-!
# FUP contact checker: the parts that do not read the stock

Bits, direction indices, face codes of a row, the pair-free test and list lookup, cut out of
`Tile.Construction.Passes.Fup.Check` (same namespace, so the names are unchanged) so that the G4 checker (`Tile.Construction.Passes.Fup.G4Contact`) can use
them without importing the literal masks. Definitions only. No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Check

open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Fup.PieceGenerated (TileRow xm xp ym yp zm zp)

/-- Bit `g` of `m`. -/
def bit (m g : Nat) : Bool := m / 2 ^ g % 2 == 1

/-- The index of the opposite direction. -/
def oppIdx (g : Nat) : Nat := if g % 2 = 0 then g + 1 else g - 1

/-- The six directions in row order. -/
def dirs : List (Direction 3) := [xm, xp, ym, yp, zm, zp]

/-- The row-order index of a direction. -/
def idx (d : Direction 3) : Nat :=
  if d = xm then 0 else if d = xp then 1 else if d = ym then 2 else if d = yp then 3
  else if d = zm then 4 else 5

/-- The face code of a row on a direction. -/
def code (r : TileRow) (d : Direction 3) : Nat :=
  if d = xm then r.xmCode else if d = xp then r.xpCode else if d = ym then r.ymCode
  else if d = yp then r.ypCode else if d = zm then r.zmCode else r.zpCode

/-- No two opposite bits. -/
def pairFree (m : Nat) : Bool :=
  (List.range 6).all fun g => !(bit m g && bit m (oppIdx g))

/-- List lookup with a default, by recursion (used only in statements). -/
def nth {α : Type} : List α → Nat → α → α
  | [], _, a => a
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, a => nth xs n a

def blank : TileRow := ⟨0, 0, 0, 0, 0, 0⟩

end Tile.Construction.Passes.Fup.Check
