/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.G4Anchor
public import Tile.Construction.Passes.Fup.RestrictCodeCore
import all Tile.Construction.Passes.Fup.PieceGenerated

@[expose] public section


/-! All generated FUP row anchors are different.  The stock is the encoded typed generator
(`Tile.Construction.Passes.Fup.PieceGenerated.tileRows =
Tile.Construction.Passes.Fup.G4Rows.tileRowsG`), and the anchors are distinct by
`Tile.Construction.Passes.Fup.G4Anchor.generatedG_anchor_nodup` (the census: each anchor-face label
sits on one template). No anchor table and no bucket certificate. -/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RestrictAnchorCert

open Tile.Construction.Passes.Fup.PieceGenerated
open Tile.Construction.Passes.Fup.RestrictCodeCore

theorem generated_anchor_nodup : (tileRows.map anchorCode).Nodup :=
  Tile.Construction.Passes.Fup.G4Anchor.generatedG_anchor_nodup

end Tile.Construction.Passes.Fup.RestrictAnchorCert

#print axioms Tile.Construction.Passes.Fup.RestrictAnchorCert.generated_anchor_nodup
