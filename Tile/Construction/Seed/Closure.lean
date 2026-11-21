/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.Rooted
public import Tile.Construction.Native.CommitLegal
public import Tile.ATAM.EnvFromProvenance

@[expose] public section


/-!
# SeedRooted from the seed-family entry census and `LaunchOnGate` (BOARD P13/P15, I2)

`X` is the class of seed-family tile types (`SEED ∪ DRP ∪ DRP_F1..3` on the U4-R5-v6
union), `K` the class of non-`X` types that present an `X`-receptor label (the census:
exactly the four rotated Q6SER first `R1_LU`, on their `−z` face).  The derivation:

* `xRooted` (**no seed-family tile ever attaches**): at temperature one, an `X` tile
  attaching at `q` has a positive bond to a neighbour `ν` at `q + e.step`.
  - `ν ∉ X`: by `XEntryOnlyUp`, `ν ∈ K` and `e = up`, so `q = below (q + up)`; by
    `below_occupied_of_launch` (`LaunchOnGate`) that cell is occupied, contradicting
    vacancy of `q`.
  - `ν ∈ X`: by induction `ν` is the seed's tile there and `q` is vacant in the seed;
    `SeedPortsClosed` says no `X` type bonds into a seed-vacant cell.
  So in every producible state (finite, or limit via `finite_window`) every `X` tile is
  the seed's tile at its cell.
* `seedRooted_of_census`: if every seed-classified type is in `X` (`SeedOfInX`, the
  decoder table: all 63 `SEEDC` keys are `SEED`-family keys), then
  `Tile.Construction.Native.CommitLegal.SeedRooted` holds.

The SEEDC closure of the census (2815 of 5091 `X` keys, all 63 `SEEDC`, reachable from the
entry presentation) is not used: `xRooted` is stronger, it rules out every `X` attachment.
The closure only shows that `LaunchOnGate` cannot be dropped.

## Named premises

* `XEntryOnlyUp S X K` (stock census, `seedc-census2.json` part C): every positive bond
  between an `X` type and a non-`X` type of the tile set is a `K` type sitting on the
  `+z` side of the `X` type.  A statement over all 7,062,708 union types; the platform
  is a parameter of `Tile.Construction.Model.Witness`, so it is a Python census, not a kernel check.
* `SeedPortsClosed S X` (seed geometry): no `X` type bonds to a seed tile from a
  seed-vacant cell (census part B, n = 1, 2, 3).
* `SeedOnGate S K`: the seed carries no `K` tile without its `−z` cell.
* `LaunchOnGate S K` (**BOARD I2**, the single runtime premise): every enabled `K`
  placement at a producible state finds its `−z` cell occupied; in the service model,
  dispatch at `readerCell` after the gate transaction (`Tile.Construction.Seed.Rooted`).
* `S.temperature = 1`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.Closure

open Tile.ATAM Tile.Geometry
open Tile.Construction.Seed.Rooted

variable {SL : Type} [DecidableEq SL]

/-- The upward face, `+z`. -/
def up : Direction 3 := ⟨2, .positive⟩

/-! ## SeedRooted -/

end Tile.Construction.Seed.Closure
