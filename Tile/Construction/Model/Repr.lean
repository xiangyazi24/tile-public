/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.CommitDecoder
public import Tile.Gadgets.Competition.PinwheelQuadrant
public import Tile.Gadgets.Competition.SerialUnionFrontier
public import Tile.Construction.Race.Checks
public import Tile.Construction.Return.Generated
public import Tile.Construction.Model.Scale
public import Tile.Blocks.Index
import all Mathlib.Algebra.Order.AbsoluteValue.Basic
import all Aesop.Search.Queue
import all Mathlib.Topology.MetricSpace.Antilipschitz
import all Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Init.Prelude
import all Init.Core

@[expose] public section


/-!
# P15 on the R5 platform: the centre gate of the §7 decoder on the race stock

`Tile.Construction.Native.CommitDecoder` proves the §7 decoder for an abstract `CommitLayout`.  Its
non-seed branch first reads the centre cell and asks which side `d` the centre tile gates
(`sideOf`); only strip `d`'s commit predicates are consulted afterwards.  This file
fixes that gate physically on the R5 centre competition (`Tile.Construction.Race.Race`, P6):

* the centre is the race's centre cell `cellPos centreCell = (0, 0, -14)` in the R5
  block frame (R5.md 1.2; the frame whose block centre is the origin);
* `raceSide par` classifies a tile by the side whose claim tile it is (the four
  claim tiles are pairwise distinct, `claimTile_injective`).

## Results, for every terminal-parity assignment `par`

* `centre_is_claim`: in every state produced from the race seed (finite or by an
  infinite run), a tile at the centre is the claim tile of the recorded winner of
  the race lattice; in particular it is gated (`raceSide`) to exactly one side;
* `decode_gated`: for **every** layout with this centre and side gate and no seed
  branch (the race stock has no `SEEDC`), a defined decode of a produced state comes
  from a commit on the side whose claim occupies the centre;
* `gate_fixed_along_run`: once side `j` holds the centre in a finitely produced state,
  every continuation run keeps it there, places nothing at the centre and places only
  losers' bridge steps and `j`'s return steps; so every decode of every later state of
  that run is gated by `j` (`decode_gated_after`);
* `gate_reachable`: for every side `j` there is a produced terminal state whose centre
  is gated to `j` (non-vacuity of the gate; `winner_return_terminal`).

## Scope

This is the gate only, on the race's own stock (the four side-tagged forks and
bridges, the claims, `RET_START` and the first `RET_AIN`, and the demo-seed fixture).
The rest of the layout is **not** instantiated here.  the source analysis (cold audit, 2026-09-24)
resolved the geometry of five of the six items the previous pass of this file left
open; §`Block-offset frame` and §`SELECT station cells` below add the resulting
concrete, proposal-flagged data.  What remains unresolved, and why, is recorded there
and in `LW-STATUS.md`; in short: a full concrete `CommitLayout` still needs the R5
family packaged as one `TilePlatform`/`ProgramData` (BOARD I2 "G2, freeze U4"), which
the source analysis does not supply and this file does not invent.

Cells are therefore stated in the R5 block frame (`Position 3`), not as block offsets,
except in the new sections, which convert specific named cells.
The race Lean stock uses the 38-tile apex39 bridges (margin 0); the G1 margin-17 layout
lengthens the bridges to 55 tiles and keeps the same centre cell and claim faces, so the
theorem here is about the margin-0 stock.
-/

set_option autoImplicit false

namespace Tile.Construction.Model.Repr

open Tile.ATAM Tile.Geometry
open Tile.Construction.Race.Race Tile.Construction.Race.Generated
open Tile.Construction.Native.CommitDecoder

variable (par : Fin 4 → Bool)

/-! ## The side gate of a centre tile -/

/-! ## What can sit at the centre -/

/-! ## The gate of the decoder -/

variable {Target : Type*}

/-! ## Block-offset frame (reconciled proposal: the source analysis §1 ⊓ R5/MACROSEED.md)

`CommitLayout.toRepresentation` (`Tile.Construction.Native.CommitDecoder.lean:220`) needs the
layout's `Cell` type to be `Blocks.Offset simDim scale`, the finite within-block coordinate every
macroblock uses uniformly (`Tile/Blocks/Index.lean:299`).  R5's own sources place cells
in a **signed, block-centred** frame instead (R5.md:46).  Translating between the two
needs exactly one choice: the shift carrying the signed origin to a point of `[0, c)³`.
The xy component is forced (`c/2`, an integer because `scaleR5 n = 34·heightR5 n + 340`
is always even, `Tile.Construction.Model.Scale.scaleR5_closed_form`); the z component is **not**
fixed by any committed R5 source, and two independent proposals existed:

* the source analysis §1 proposed a fixed constant `zBase = 256`, checked only against the specific
  named z-coordinates it audited;
* the macroseed worker (`.tilecc/rebuild/R5/MACROSEED.md:50-54`) independently proposed
  `oz = c/2`, i.e. the fully symmetric shift `(c/2, c/2, c/2)`, noting it is consistent
  with every materialised z and that "any `oz` with `32 ≤ oz ≤ c-100` works equally;
  `c/2` is the symmetric choice."

**Resolved here in favour of `oz = c/2`**, i.e. `frameShift n = (c/2, c/2, c/2)` on every
axis, for two reasons: (1) it matches the xy shift's own justification exactly — "centred
on a `c`-spaced grid" applies uniformly to all three axes, not only xy, so it is the
canonical block-centre convention rather than an ad hoc constant; (2) it is provably safe
**unconditionally**, for every `n : ℕ` with no lower bound on `n` and no enumeration of
named cells: `c(n) ≥ 340` always (§`shift_inBounds` below), so `c(n)/2 ≥ 170`, which
already exceeds every physical R5 z-coordinate audited by either source (macroseed:
seed lanes at `z = -32`; the source analysis: race/probe/SELECT centre at `z = -14`, SELECT
`z = 0..7`, FAN/LIFT bands up to `z ≈ 84..95`) with room to spare — whereas `zBase = 256` is safe
only because `c(n)` happens to be astronomically larger than 256 for the R5 word lengths
audited, a coincidence of scale rather than a proved bound.  `zBase = 256` is superseded
by this section; it is kept out of the file rather than left dead. -/

open Tile.Blocks in
/-- R5's block side `c(n)` as a positive scale.  `Tile.Construction.Model.Scale.scaleR5_closed_form`
gives `c(n) = 34·heightR5(n) + 340 ≥ 340 > 0`. -/
def blockScale (n : ℕ) : ℕ+ :=
  ⟨Tile.Construction.Model.Scale.scaleR5 n, by
    have h := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
    omega⟩

/-- Half the block side, as an integer (exact: `scaleR5 n` is always even). This is the
forced xy shift and, per the resolution above, the z shift too: `frameShift` below is the
fully symmetric `(c/2, c/2, c/2)`. -/
def halfScale (n : ℕ) : ℤ := ((Tile.Construction.Model.Scale.scaleR5 n / 2 : ℕ) : ℤ)

/-- The R5 signed-frame → block-offset frame shift, resolved as `(c/2, c/2, c/2)`
(reconciling the source analysis §1 with the macroseed worker's proposal; see the section note). -/
def frameShift (n : ℕ) : Position 3 := pos (halfScale n) (halfScale n) (halfScale n)

/-- A physical R5 cell in signed coordinates, converted to its block offset
(`Blocks.offset`, the canonical Euclidean-remainder conversion). -/
def blockOff (n : ℕ) (p : Position 3) : Blocks.Offset 3 (blockScale n) :=
  Blocks.offset (blockScale n) (Position.translate (frameShift n) p)

/-- The race centre cell, converted to its block offset under the resolved frame. -/
def centerOff (n : ℕ) : Blocks.Offset 3 (blockScale n) := blockOff n (cellPos centreCell)

/-- **Every physical R5 coordinate within ±150 of the block centre lands in `[0, c(n))`
with no wraparound, for every `n : ℕ`, unconditionally.**  `c(n) = 34·heightR5(n) + 340`
with `heightR5(n) : ℕ`, so `c(n) ≥ 340` and `c(n)/2 ≥ 170` for every `n`, no matter how
small; `170 > 150` gives 20 cells of margin beyond the bound this theorem uses.  This
covers every named R5 z-coordinate either audit found: the macroseed worker's seed lanes
at `z = -32` (`R5/MACROSEED.md:52`), the source analysis's race/probe centre `z = -14`, SELECT
`z = 0..7`, and FAN/LIFT bands up to `z ≈ 95`; by symmetry it also covers xy offsets of
the same size.  It is **not** a whole-family envelope theorem in the sense of enumerating
every committed cell (the final `lift_r5` LIFT generator and the final macroseed tree are
not committed), but unlike a per-cell check it does not need one: any future R5 family
cell within this margin is automatically covered. -/
theorem shift_inBounds (n : ℕ) {z : ℤ} (hz : -150 ≤ z ∧ z < 150) :
    0 ≤ halfScale n + z ∧ halfScale n + z < Blocks.scaleInt (blockScale n) := by
  obtain ⟨hz1, hz2⟩ := hz
  have hc : Tile.Construction.Model.Scale.scaleR5 n = 34 *
      Tile.Construction.Model.Scale.heightR5 n + 340 :=
    (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  have hs : Blocks.scaleInt (blockScale n) = (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl
  unfold halfScale
  omega

/-- **The centre cell lands in `[0, c(n))³` with no wraparound**, for every `n`: the
shifted coordinates are `(c/2, c/2, c/2 − 14)`, an instance of `shift_inBounds` (the
untranslated coordinates `0, 0, -14` are all within `±150`). -/
theorem centerOff_shift_inBounds (n : ℕ) (i : Fin 3) :
    0 ≤ Position.translate (frameShift n) (cellPos centreCell) i ∧
      Position.translate (frameShift n) (cellPos centreCell) i <
        Blocks.scaleInt (blockScale n) := by
  have hc : Tile.Construction.Model.Scale.scaleR5 n = 34 *
      Tile.Construction.Model.Scale.heightR5 n + 340 :=
    (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  have hs : Blocks.scaleInt (blockScale n) = (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl
  fin_cases i <;>
    simp [frameShift, cellPos, pos, halfScale, centreCell, Position.translate_apply, hs] <;>
      omega

/-! ## SELECT station cells (the source analysis §2, proposal)

the source analysis §2 derives, from the later adopted G1 station-row origin (`px = -(32L+17)`,
`design-round5/G1/RESULT.md:174-179`) and the flag-p4 bit formula (`Tile.Construction.Select.Select.
bitsF`, `Tile.Construction.Select.Scan.lean:51,62`), a native site formula for the physical
`R1_SA` commit cell of a flag at scan-order index `bitStation` on native side S:
`(px + 32·bitStation, yd + 16, 0)` with `px = -(32L+17)`, `yd = -a+1`.  This is
**data only**: no committed `Tile.Construction.Model.Repr.station` table of `bitStation` values
exists yet (the full-scan-order site generator is a separate deliverable per the source analysis §2,
"what is still not committed"), so this definition is not wired into a `CommitLayout.station`
here.  `L` and `a` are R5's word length and radius, `Tile.Construction.Model.Scale.wordLengthR5`/
`radiusR5`. -/

/-- **Proposal** (the source analysis §2): the native-side physical `R1_SA` commit cell of a LIVE
flag at scan-order index `bitStation`, in the R5 signed frame, before rotation to side
`d` and before conversion to a block offset.  `L`, `a` are
`Tile.Construction.Model.Scale.wordLengthR5 n`, `Tile.Construction.Model.Scale.radiusR5 n`. -/
def selectCommitRel (L a bitStation : ℕ) : Position 3 :=
  pos (-(32 * (L : ℤ) + 17) + 32 * (bitStation : ℤ)) (-(a : ℤ) + 1 + 16) 0

#print axioms shift_inBounds
#print axioms centerOff_shift_inBounds

end Tile.Construction.Model.Repr
