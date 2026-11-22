/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSeedCertificate

@[expose] public section

/-!
# FUP stock rows: the row type

The label type, the six directions, `TileRow` and its decoding to a physical tile, cut out of the
generated `Tile.Construction.Passes.Fup.PieceGenerated` (same namespace, so the names are unchanged)
so that the G4 generator (`Tile.Construction.Passes.Fup.G4Rows`) can build rows without importing
the literal stock. No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed

abbrev Label := Fin 7888

abbrev PhysicalTile := TileType 3 (GluePort Label)

def xm : Direction 3 := ⟨0, .negative⟩

def xp : Direction 3 := ⟨0, .positive⟩

def ym : Direction 3 := ⟨1, .negative⟩

def yp : Direction 3 := ⟨1, .positive⟩

def zm : Direction 3 := ⟨2, .negative⟩

def zp : Direction 3 := ⟨2, .positive⟩

def mk (a b c d e f : GluePort Label) : PhysicalTile := fun q =>
  if q = xm then a else if q = xp then b else
  if q = ym then c else if q = yp then d else
  if q = zm then e else f

/-- Six face codes of a stock row (`0` blank, `c + 1` label `c`). -/
structure TileRow where
  xmCode : Nat
  xpCode : Nat
  ymCode : Nat
  ypCode : Nat
  zmCode : Nat
  zpCode : Nat
  deriving DecidableEq, Repr

def decodePort : Nat → GluePort Label
  | 0 => none
  | Nat.succ n => if h : n < 7888 then some ⟨n, h⟩ else none

def TileRow.toPhysical (r : TileRow) : PhysicalTile :=
  Tile.Construction.Passes.Fup.PieceGenerated.mk (decodePort r.xmCode) (decodePort r.xpCode)
    (decodePort r.ymCode) (decodePort r.ypCode)
    (decodePort r.zmCode) (decodePort r.zpCode)

end Tile.Construction.Passes.Fup.PieceGenerated
