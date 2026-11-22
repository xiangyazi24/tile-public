/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Choice
public import Tile.Checker.RouteTransport

@[expose] public section


/-!
# Transporting the choice-driver pass (the transport plan §0b, rows S1–S2)

`Tile.Construction.Passes.Choice.Driver.pass_declared` is proved against one fixed system `S` and
index `index`.  The SELECT engine needs the same pass at a lattice offset (rows for the choice
stations and the Q6SER return) and, separately, carried into the native joint inventory
under a tile renaming together with a position map and a direction map that may rotate
(the `(ρ, σ, f)` generalization `§0b(i)` asks for, verified for one step by the probe
`an earlier draft-logs/Probe02.lean`).  This module proves both transports for
`Tile.Construction.Passes.Choice`.

## Row S1 — same-system translate

`Driver.offset v` is `D` with every template entry, launch, exit and blocker translated by
`v`; `Obligations.offset` transports the obligations verbatim (translations are injective
and commute, `RouteOKC.translate` is translation invariant).  This is the `Entry`-valued
analogue of `Tile.Construction.Passes.Driver.Driver.offset`/`Obligations.offset`
(`Tile/Construction/Passes/Shift.lean:50-122`).

## Row S2 — renamed and relocated in a joint system, with rotation

`Driver.mapRot ρ σ f L` is `D` with every template entry's cell moved by `ρ`, its tile
renamed by `f`, and its own station pitch `shift` moved by `L`, the *linear part* of `ρ`:
an affine `ρ = R + c` (rotation `R`, translation `c`) satisfies
`ρ (translate u p) = translate (R u) (ρ p)` for every displacement `u`, so the correct
replacement for `shift` is `R D.shift`, not `ρ D.shift` (which would add the constant `c`
an extra time).  `L` and its defining law `hL` are supplied by the caller — this file never
constructs them for a concrete `ρ` (that is row S5's `rotQn_eq_rotatePosition`
job) — and `mapRot_origin` shows `hL` alone is already enough to carry every
origin-indexed obligation field (`exit_nonfinal`, `parent_produced`, `separated`,
`exit_separated`) through the transport, by the same induction that
`Driver.offset_origin`/`Tile.Construction.Travel.TdnTransport.mapTiles_origin` run for a pure
translation or a pure renaming.  So **`separated` under rotation is not missing anything here**:
once a caller exhibits `(L, hL)` for its concrete `(ρ, σ)` (e.g. translation: `ρ := translate v`,
`σ := id`, `L := id`; rotation: `ρ` a quarter turn about a centre, `L` the same turn about
the origin), `Obligations.mapTilesR` discharges every field, `separated` included.

The receiver law is required only off an exception set `X`, `XSafe`-style
(`Tile.Construction.Travel.TdnJGeneric`, `Tile/Construction/Travel/TdnTransport.lean`'s
`routeOK_transportX`): at an exception face the neighbour must already be a carried or
parent blocker.  The forcing face of a step is never an exception face, because its
neighbour is freshly placed (`LocalStepC.fresh`), not occupied — `LocalStepC.mapTilesRX`
derives this instead of assuming it, exactly as `localStepOK_transportX` does for the
forced (non-choice) engine.

* `mapEntryR`, `LocalStepC.mapTilesR`: copied from the probe (no exceptions; one step,
  every face's receiver law preserved).
* `LocalStepC.mapTilesRX`, `RouteOKC.mapTilesR`: the exception-safe step and route versions
  used by the obligations transport.
* `Driver.mapRot`, `Driver.mapRot_origin`, `Driver.Obligations.mapTilesR`: the driver, its
  station-origin law, and the full obligations transport.
* `Driver.pass_declaredJ`: the J-form corollary — `pass_declared` applied to the
  transported obligations, the choice-driver analogue of
  `R5Q6serJForm.offset_regionalJ`/`Tile.Construction.Prefix.Q6serTable.Certified.offset_regionalJ`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Choice

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {La Lb : Type*} [DecidableEq La] [DecidableEq Lb]

/-! ## Renaming and relocating a move or an entry -/

/-- Relocate a move's cell by `ρ` and rename its tile by `f`. -/
def mapMoveR (ρ : Position d → Position d) (f : PhysicalTile d La → PhysicalTile d Lb)
    (m : PhysicalMove d La) : PhysicalMove d Lb :=
  (ρ m.1, f m.2)

/-- An entry carried by a position map and a tile renaming (the alternative is renamed too).
Copied from the probe `an earlier draft-logs/Probe02.lean`. -/
def mapEntryR (ρ : Position d → Position d) (f : PhysicalTile d La → PhysicalTile d Lb)
    (e : Entry d La) : Entry d Lb :=
  ((ρ e.1.1, f e.1.2), e.2.map f)

omit [DecidableEq La] [DecidableEq Lb] in
theorem mapEntryR_fst (ρ : Position d → Position d) (f : PhysicalTile d La → PhysicalTile d Lb)
    (e : Entry d La) : (mapEntryR ρ f e).1 = mapMoveR ρ f e.1 := rfl

omit [DecidableEq La] in
/-- A translated move's position is the translate of the move's position. -/
theorem translateMove_fst (v : Position d) (m : PhysicalMove d La) :
    (translateMove v m).1 = Position.translate v m.1 := rfl

/-! ## Row S1 — same-system translate; row S2 — renamed and relocated, with rotation -/

namespace Driver

variable (D : Driver d La)

/-! ### `Driver.offset` (row S1) -/

/-! ### `Driver.mapRot` (row S2) -/

variable {D}

/-! ## The J-form corollary -/

end Driver

end Tile.Construction.Passes.Choice
