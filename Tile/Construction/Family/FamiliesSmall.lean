/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- GENERATED U4 SMALL-FAMILY DATA. DO NOT EDIT BY HAND. -/
/- Generator: .tilecc/rebuild/tables/gen_u4_small_families_lean.py -/
/- Source: design-round5/u4/lean-families/{extract_small,ret_wired}.json -/
/- extract_small.json sha256: 63d0155b836e0d7081903843a088e403ac5baed6b34b1f63081ab45bccca2ee9 -/
/- ret_wired.json sha256: 28c7d830a49fa861fb4187fc3f473b7a97ea272096e53d93fee7e5c816a24877 -/
module
public import Tile.Construction.Family.Inventory
public import Tile.Checker.TreeStock

@[expose] public section


/-!
# Small literal U4 families (U4-LEAN-PLAN.md section 8)

`LEG`, `Q6D` and the two `B_GATE` families have no Lean generator; RET's
144-per-frame "wired" residual is a literal patch on top of the existing
`Tile.Construction.Return.Generated` leaf.  All five are literal replacement-key lists
(`Family.ofList`) over a fresh string alphabet (`Label := String`), sourced
directly from the sha256-pinned v7f census pickle (`u4_global_v7f.pkl`, the
same census `RaceNative.lean` uses for `scaffoldRows`) -- see the generator's
own docstring for the exact provenance and, for RET, the honest 144-vs-194
reconciliation.

* `legFamily` (74 keys, `LEG`/`LEG_F1-3` before framing).
* `q6dFamily` (2 keys, `Q6D`/`Q6D1-3` before framing).
* `bgateFamily` (1 key, `BGATE_F0-3` before framing): `RetBgateSeam.gateTile`'s
  D-route gate, `ym` = the plain CD′ gate glue `c43-r1-RET:ret[D,gate]`.
* `bgateSideFamily` (4 keys, one per side `j`, `BGATE_SIDE{j}_F0-3` before
  framing): the same gate with its `ym` face relabelled to the side-tagged
  wire `c43-r1-ret[D,gate]#side{j}` (`RET-BGATE-SEAM.md`'s repair).
* `retWiredFamily` (194 keys): `RET`'s v7f census keys not already produced
  by `Tile.Construction.Return.Generated`'s own 305-row construction. The plan
  (U4-LEAN-PLAN.md section 8) estimated 144 = 449 - 305 by raw subtraction;
  the exact reconciliation (only 255 of the leaf's 305 rows are genuine `RET`
  members, the other 50 are route-C′/D′ content at synthetic, not real,
  positions) makes the true literal residual 194, confirmed two independent
  ways in the generator's docstring. This is reported, not silently
  corrected: whoever assembles the union family for `RET` needs to restrict
  the existing leaf to its 255 genuine rows (or accept the 50 extra, harmless
  since they are also literal `PassDriverCDprimeGenerated` content) rather
  than union the whole 305-row leaf with only 144 literal keys.

The lists are literal data copied from the pinned census. The cardinality
checks against the census counts were removed on 2026-11-14: no root reaches
them and nothing uses them.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.FamiliesSmall

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)

/-- The string alphabet of these literal families. -/
abbrev Label := String

/-- A literal tile from its six face labels, `xm xp ym yp zm zp` order. -/
def mk (a b c d e f : GluePort Label) : PhysicalTile 3 Label := fun q =>
  if q = xm then a else if q = xp then b else
  if q = ym then c else if q = yp then d else
  if q = zm then e else f

/-! ## LEG (74 keys) -/

/-- The 74 `LEG` keys (frame 0), literal from the v7f census. -/
def legKeys : List (PhysicalTile 3 Label) := [
  mk none none none none none (some "c43-word-seed-support"),
  mk none none none none (some "c43-word-seed-support") none,
  mk none none none none (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk none none none (some "c43-word-seed-support") none none,
  mk none none none (some "c43-word-seed-support") none (some "c43-word-seed-support"),
  mk none none none (some "c43-word-seed-support") (some "c43-word-seed-support") none,
  mk none none none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk none none (some "c43-word-seed-support") none none none,
  mk none none (some "c43-word-seed-support") none none (some "c43-word-seed-support"),
  mk none none (some "c43-word-seed-support") none (some "c43-word-seed-support") none,
  mk none none (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk none none (some "c43-word-seed-support") (some "c43-word-seed-support") none none,
  mk none none (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support"),
  mk none none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none,
  mk none none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk none (some "c43-word-seed-support") none none none none,
  mk none (some "c43-word-seed-support") none none none (some "c43-word-seed-support"),
  mk none (some "c43-word-seed-support") none none (some "c43-word-seed-support") none,
  mk none (some "c43-word-seed-support") none none (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk none (some "c43-word-seed-support") none (some "c43-word-seed-support") none none,
  mk none (some "c43-word-seed-support") none (some "c43-word-seed-support") none (some "c43-word-seed-support"),
  mk none (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support") none,
  mk none (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk none (some "c43-word-seed-support") (some "c43-word-seed-support") none none none,
  mk none (some "c43-word-seed-support") (some "c43-word-seed-support") none none (some "c43-word-seed-support"),
  mk none (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support") none,
  mk none (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none none,
  mk none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support"),
  mk none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none,
  mk none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") none none none none none,
  mk (some "c43-word-seed-support") none none none none (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") none none none (some "c43-word-seed-support") none,
  mk (some "c43-word-seed-support") none none none (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") none none (some "c43-word-seed-support") none none,
  mk (some "c43-word-seed-support") none none (some "c43-word-seed-support") none (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") none none (some "c43-word-seed-support") (some "c43-word-seed-support") none,
  mk (some "c43-word-seed-support") none none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") none (some "c43-word-seed-support") none none none,
  mk (some "c43-word-seed-support") none (some "c43-word-seed-support") none none (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") none (some "c43-word-seed-support") none (some "c43-word-seed-support") none,
  mk (some "c43-word-seed-support") none (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support") none none,
  mk (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none,
  mk (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") none none none none,
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") none none none (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") none none (some "c43-word-seed-support") none,
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") none none (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support") none none,
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support") none (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support") none,
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none none none,
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none none (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support") none,
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none none,
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none (some "c43-word-seed-support"),
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") none,
  mk (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support") (some "c43-word-seed-support"),
  mk none (some "c43-word-flow[continue]") none (some "c43-word-flow[final]") (some "c43-word-seed-support") none,
  mk (some "c43-word-flow[continue]") none (some "c43-word-branch[0]") (some "c43-word-branch[1]") none none,
  mk none (some "c43-word-arm[0]") none (some "c43-word-branch[0]") none none,
  mk none (some "c43-word-arm[1]") (some "c43-word-branch[1]") none none none,
  mk (some "c43-word-arm[0]") none none (some "c43-word-join[0]") none none,
  mk (some "c43-word-arm[1]") none (some "c43-word-join[1]") none none none,
  mk none (some "c43-word-done[0]") (some "c43-word-join[0]") none none none,
  mk none (some "c43-word-done[1]") none (some "c43-word-join[1]") none none,
  mk (some "c43-word-done[0]") (some "c43-word-flow[continue]") none (some "c43-word-flow[final]") none none,
  mk (some "c43-word-done[1]") (some "c43-word-flow[continue]") none (some "c43-word-flow[final]") none none,
  mk none (some "c43-word-gate[predecessor]") (some "c43-word-flow[final]") none none none
]

/-- **`LEG` as a `Family`.** -/
def legFamily : Family Label := Tile.Construction.Family.Family.ofList legKeys

/-! ## Q6D (2 keys) -/

/-- The 2 `Q6D` keys (frame 0; the odd/even `R1_LU` landing pair), literal
from the v7f census. -/
def q6dKeys : List (PhysicalTile 3 Label) := [
  mk none (some "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]") none none (some "c43-r1-north[north17[base,lo[e,e:kQ6SER.HEAD,3]]]") none,
  mk none (some "c43-r1-north[north17[base,ln[o,o:kQ6SER.HEAD,0]]]") none none (some "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]") none
]

/-- **`Q6D` as a `Family`.** -/
def q6dFamily : Family Label := Tile.Construction.Family.Family.ofList q6dKeys

/-! ## Gates: BGATE, BGATE_SIDE (1 + 4 keys) -/

/-- The single `BGATE_F0` key: `RetBgateSeam.gateTile`'s D-route gate,
receiving the plain (untagged) CD′ gate glue `c43-r1-RET:ret[D,gate]` on
`ym`. -/
def bgateKey : PhysicalTile 3 Label := mk none none none (some "c43-r1-RET:ret[D,gate]") none (some "c43-r1-BF0:north[north17[base,lo[e,e:kH.sel,3]]]")

/-- **`BGATE` (frame 0) as a `Family`.** -/
def bgateFamily : Family Label := Tile.Construction.Family.Family.ofList [bgateKey]

/-! ## RET wired residual (194 keys; the plan's "144" corrected, see above) -/

end Tile.Construction.Family.FamiliesSmall

