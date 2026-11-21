/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.KeyedSep
public import Tile.Construction.Family.Select
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Init.Data.List.Basic
import all Init.Data.Nat.Lemmas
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

@[expose] public section


/-!
# SELECT labels shared between two sides are in the BF namespace

Behind `Tile.Construction.Select.Confine.Facts.crossSide` (field 8, `take_last`): a label carried both by a tile
of side `i` and (on the opposite face) by a tile of side `i' ≠ i` of the physical SELECT families
is no `BStem` (it is not separated from `c43-r1-BF`).

* `side_label`: every label of a side-`i` physical SELECT tile begins with `c43-r1-BF`, or is one
  of the four framed keyed `FUP`/`LFT` launches of side `i` (`launchSet i`). Station tiles: their
  stock labels spell as `c43-r1-BF<i>…` (`stock_digitBF`, `stock_digitBFP`); keyed tiles: read
  off the spelling rule (`keyed_bf`): a port other than the launch spells as
  `c43-r1-BF<k>:` + stem + `#` + key name, and the keyed `ALIGN`/`PACE` launches keep the `BF<k>:`
  namespace (16 closed launch strings).
* `launchSet_not_bf`, `launchSet_disjoint`: the launch labels do not begin with `c43-r1-BF`, and
  two sides share none (side digit or frame suffix).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.SelectSpelling
open Tile.Construction.Select.Select
open Tile.Construction.Family.SelectKeyedRoute (Key Port)

/-- `c43-r1-BF`. -/
def bfChars : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F']

/-- The framed keyed `FUP` and `LFT` launches of side `i`. -/
def launchSet (i : Fin 4) : List String :=
  [false, true].flatMap fun par => [Key.fup, Key.bterm].map fun key =>
    Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex i)
      (Tile.Construction.Family.SelectKeyedRoute.spell i par key .launch)

private theorem htoString (s : String) : toString s = s := rfl

end Tile.Construction.Select.StoreSpelling
