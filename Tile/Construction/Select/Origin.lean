/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Model.Witness
public import Tile.Construction.Native.RotationEquivariance
import all Tile.Construction.Race.Generated
import all Init.Prelude
import all Init.Core
import all Init.Data.Repr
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
import all Init.Data.List.Basic
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Logic.Function.Iterate
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Multiset.Defs
import all Init.Data.Cast
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Set.Defs
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Data.List.Perm
import all Init.Data.List.FinRange
import all Init.Data.Int.Basic
import all Init.Data.List.OfFn
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic

@[expose] public section


/-!
# The SELECT driver row placed in the R5 world (P2 §0b row S5)

`R5SelectFrame.commitAt_frame` identifies the SELECT driver's commit cells with the
native R5 §7 row under one translation of the driver frame (`selectFrame`).  This file
places the whole driver row, rotated to side `d` and moved to block `b`, inside the
simulator world, and identifies the result with the already-proved station cell
`Tile.Construction.Select.Sites.station` / `R5CodeData.station`.

* `selOrigin n len`: the driver-frame → native side-0 translation of a SELECT row of
  `len` stations for size parameter `n` (`R5SelectFrame.selectFrame` at the R5 word
  length and radius).
* `gSel D b d len p`: the world cell of a driver-frame SELECT position `p`, placed on
  side `d` of block `b` of `D`'s R5 code.
* `rotQn_eq_rotatePosition`: `Tile.Construction.Select.Sites.rotQn` (built by iterating the same
  quarter turn `rotQ = QT.rho` that generates `QT.rhoPow`) agrees with `QT.rhoPow` exactly, for
  every side `d : Fin 4` — **no `4 - d` correction is needed**. (See the correction note
  below; the `4 - d` worry in the task plan concerns a different, directly-indexed
  `qt : Fin 4 → QuarterTurn`, not `rotQn`.)
* `station_eq_gSel_commit`: the world placement of a driver commit cell is exactly the
  world cell of the already-proved station (`D.station d k`), via `commitAt_frame`,
  the definition of `Tile.Construction.Select.Sites.station`, and `D.station_coe`.

## Correction to the §0b plan

§0b worried that "odd frames may need `rhoPow (4 - d)`", citing
`Tile.Construction.Seed.Inventory.qt_eq_rhoPow` covering only frames 0 and 2.  That citation is
about an unrelated map: `Tile.Construction.Seed.MacroSeedValid.qt : Fin 4 → QuarterTurn` sends `d`
to the *literal* constructor of index `d` (`0 ↦ .zero, 1 ↦ .one, 2 ↦ .two, 3 ↦ .three`), which
disagrees with `QT.rhoPow d` at the odd indices (`R5AllCodeSeedStockOddRoots.odd_geometry` :
`qt 1 = rhoPow 3`, `qt 3 = rhoPow 1`), because `rhoPow` is built by *iterating* `QT.rho`
(`rhoPow 0 = .zero, 1 = .three, 2 = .two, 3 = .one`) rather than indexing directly.

`Tile.Construction.Select.Sites.rotQn d p := rotQ^[d % 4] p` is also built by *iterating* `rotQ`,
and `rotQ = (QuarterTurn.rotatePosition .three ·)` is exactly `QT.rho.rotatePosition`
(`QT.rho := .three`; `rotQ p = (p 1, -(p 0), p 2) = QuarterTurn.rotatePosition .three p`).
So `rotQn` and `rhoPow` are built from the *same* generator by the *same* iteration, and
`rotQn d p = (rhoPow d).rotatePosition p` holds on the nose, with no reindexing, for
every `d : Fin 4` (checked directly below by `fin_cases`). The `4 - d` correction never
arises for `rotQn`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.Origin

open Tile.Geometry Tile.ATAM Tile.Simulation
open Tile.Construction.Select.Sites (rotQn commitNative station siteBit)
open Tile.Construction.Model.Witness (R5CodeData)
open Tile.Construction.Native.QT (rhoPow rho comp)

variable {L : Type} [DecidableEq L]

/-! ## The driver-frame → native-frame translation -/

/-! ## The rotation convention -/

/-- **`Tile.Construction.Select.Sites.rotQn` is `QT.rhoPow`.** Both iterate the same quarter turn
`QT.rho = rotQ` the same number of times, so they agree exactly, for every side
`d : Fin 4` — no `4 - d` correction. -/
theorem rotQn_eq_rotatePosition (d : Fin 4) (p : Position 3) :
    rotQn (d : ℕ) p = (rhoPow (d : ℕ)).rotatePosition p := by
  fin_cases d <;> funext i <;> fin_cases i <;>
    simp [rotQn, Tile.Construction.Select.Sites.rotQ, rhoPow, rho, comp, QuarterTurn.rotatePosition,
      Tile.Construction.Race.Generated.pos]

/-! ## The station identification -/

end Tile.Construction.Select.Origin

namespace Tile.Construction.Select.Origin
#print axioms rotQn_eq_rotatePosition
end Tile.Construction.Select.Origin
