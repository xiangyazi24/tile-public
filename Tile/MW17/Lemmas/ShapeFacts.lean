/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Definitions.Def_MW17_shape
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# `MW17.ShapeFacts`: access lemma

`MW17.ShapeFacts S N m` (frozen, `Definitions/Def_MW17_shape.lean`; the interface renamed from `ShapeFacts` of
the frozen statement list) packages exactly the three consequences of the simulation hypothesis that the Theorem 6.1 chain
consumes (zone Z, seed cage, terminal block T); see `notes/SHAPEHYP-613.md` for the consumer of each field.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

theorem ShapeFacts.zone_mem {Label : Type*} [DecidableEq Label]
    {S : Tile.ATAM.System 2 Label} {N : ℕ} {m : ℕ+} (h : ShapeFacts S N m)
    (a : S.State) (ha : S.Producible a) (p : Pos) (hp : p ∈ a.1.support) :
    p ∈ simulationZone m N :=
  h.zone a ha hp

/-- The seed cage in the `scaleInt` form used by the chain. -/
theorem ShapeFacts.cage {Label : Type*} [DecidableEq Label]
    {S : Tile.ATAM.System 2 Label} {N : ℕ} {m : ℕ+} (h : ShapeFacts S N m)
    (p : Pos) (hp : p ∈ S.seed.support) :
    -scaleInt m ≤ p 0 ∧ p 0 < 2 * scaleInt m ∧ -scaleInt m ≤ p 1 ∧ p 1 < 2 * scaleInt m :=
  h.seedCage p hp

end MW17
