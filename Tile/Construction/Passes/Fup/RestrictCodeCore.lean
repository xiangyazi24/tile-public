/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.PieceGenerated

@[expose] public section


/-! A numeric row anchor read directly from one generated FUP tile row. -/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RestrictCodeCore

open Tile.Construction.Passes.Fup.PieceGenerated

/-- The first nonblank face code in a fixed order, tagged by its face.  The
source-bound codebook separately proves that these anchors distinguish rows. -/
def anchorCode (r : TileRow) : Nat :=
  if r.ymCode != 0 then r.ymCode
  else if r.ypCode != 0 then 7889 + r.ypCode
  else if r.zmCode != 0 then 2 * 7889 + r.zmCode
  else if r.zpCode != 0 then 3 * 7889 + r.zpCode
  else if r.xmCode != 0 then 4 * 7889 + r.xmCode
  else 5 * 7889 + r.xpCode

end Tile.Construction.Passes.Fup.RestrictCodeCore
