/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.CommonDecoder
public import Tile.Construction.Native.CommonSeedSourceDecoder
public import Tile.Construction.Model.DecodeTables
public import Tile.Construction.Native.SelectClassifierSourceWrite
public import Tile.Construction.Seed.MacroSeedLane

@[expose] public section


/-!
# Concrete common-String R5 decode tables

The seed decoder names the semantic source SEED centre, the RACE side decoder
reads the source side tag, and the SELECT classifiers read the explicit source
store write bit.  None of these fields uses a generated dictionary.

**Side convention (`the transport plan` §0c.1).**  The decoder side `d` (the
station frame `rotQn d`) is served by the installed SELECT family of source index
`sideIdx d = -d`, rendered at frame `cbpFrameIndex (sideIdx d) = d`.  So the take/pass
classifiers of decoder side `d` read the store label of source index `sideIdx d`.  The
earlier same-index form `IsTake d` never recognized a side-1 or side-3 take
(`R5FamNativeSelect.side_one_render_not_take`, `side_three_render_not_take`); the positive
direction for all four sides is `R5NativeDecodeSideSign.side_render_is_take`.
-/

set_option autoImplicit false

namespace Tile.Construction.Native.StringDecodeTables

open Tile.ATAM Tile.Simulation
open Tile.Construction.Model.CodeBuilderTables

/-- The intended six-field common-String decoder record for an arbitrary valid
canonical code with one target seed entry. -/
noncomputable def nativeDecodeTables (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1) :
    R5DecodeTables (L := String) code hcode where
  seedOf := Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf code hseed
  sideOf := Tile.Construction.Native.CommonDecoder.sideOf
  IsTake d k τ := Tile.Construction.Native.CommonSelectSourceDecoder.IsTake
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k τ
  IsPass d k τ := Tile.Construction.Native.CommonSelectSourceDecoder.IsPass
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k τ
  take_not_pass d k τ :=
    Tile.Construction.Native.CommonSelectSourceDecoder.take_not_pass
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k τ
  seed_names := Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf_names code hcode hseed

#print axioms nativeDecodeTables

end Tile.Construction.Native.StringDecodeTables
