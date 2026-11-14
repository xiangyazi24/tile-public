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
public import Tile.Section4.U4.Inventory
public import Tile.Checker.TreeStock

@[expose] public section


/-!
# Small literal U4 families (U4-LEAN-PLAN.md section 8)

`LEG`, `Q6D` and the two `B_GATE` families have no Lean generator; RET's
144-per-frame "wired" residual is a literal patch on top of the existing
`PassDriverReturnGenerated` leaf.  All five are literal replacement-key lists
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
  by `PassDriverReturnGenerated`'s own 305-row construction. The plan
  (U4-LEAN-PLAN.md section 8) estimated 144 = 449 - 305 by raw subtraction;
  the exact reconciliation (only 255 of the leaf's 305 rows are genuine `RET`
  members, the other 50 are route-C′/D′ content at synthetic, not real,
  positions) makes the true literal residual 194, confirmed two independent
  ways in the generator's docstring. This is reported, not silently
  corrected: whoever assembles the union family for `RET` needs to restrict
  the existing leaf to its 255 genuine rows (or accept the 50 extra, harmless
  since they are also literal `PassDriverCDprimeGenerated` content) rather
  than union the whole 305-row leaf with only 144 literal keys.

Each list's cardinality is checked against the census count by `decide
+kernel` (`List.Nodup`, matching `RaceNative.scaffoldTiles_card`'s pattern):
the literal data is asserted correct at construction (copied from the pinned
census), and the kernel check catches any transcription duplicate.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FamiliesSmall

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
def legFamily : Family Label := Family.ofList legKeys

theorem legKeys_nodup : legKeys.Nodup := by decide +kernel

/-- **Matches the v7f census count** (`LEG`, 74 keys). -/
theorem legFamily_stock_card : legFamily.stock.card = 74 := by decide +kernel

/-! ## Q6D (2 keys) -/

/-- The 2 `Q6D` keys (frame 0; the odd/even `R1_LU` landing pair), literal
from the v7f census. -/
def q6dKeys : List (PhysicalTile 3 Label) := [
  mk none (some "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]") none none (some "c43-r1-north[north17[base,lo[e,e:kQ6SER.HEAD,3]]]") none,
  mk none (some "c43-r1-north[north17[base,ln[o,o:kQ6SER.HEAD,0]]]") none none (some "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]") none
]

/-- **`Q6D` as a `Family`.** -/
def q6dFamily : Family Label := Family.ofList q6dKeys

theorem q6dKeys_nodup : q6dKeys.Nodup := by decide +kernel

/-- **Matches the v7f census count** (`Q6D`, 2 keys). -/
theorem q6dFamily_stock_card : q6dFamily.stock.card = 2 := by decide +kernel

/-! ## Gates: BGATE, BGATE_SIDE (1 + 4 keys) -/

/-- The single `BGATE_F0` key: `RetBgateSeam.gateTile`'s D-route gate,
receiving the plain (untagged) CD′ gate glue `c43-r1-RET:ret[D,gate]` on
`ym`. -/
def bgateKey : PhysicalTile 3 Label := mk none none none (some "c43-r1-RET:ret[D,gate]") none (some "c43-r1-BF0:north[north17[base,lo[e,e:kH.sel,3]]]")

/-- **`BGATE` (frame 0) as a `Family`.** -/
def bgateFamily : Family Label := Family.ofList [bgateKey]

/-- **Matches the v7f census count** (`BGATE_F0`, 1 key). -/
theorem bgateFamily_stock_card : bgateFamily.stock.card = 1 := by decide +kernel

/-- The 4 `BGATE_SIDE{j}_F0` keys (`j = 0..3`): the same gate with `ym`
relabelled to the side-tagged wire `c43-r1-ret[D,gate]#side{j}`
(`RET-BGATE-SEAM.md`'s repair). -/
def bgateSideKeys : List (PhysicalTile 3 Label) := [
  mk none none none (some "c43-r1-ret[D,gate]#side0") none (some "c43-r1-BF0:north[north17[base,lo[e,e:kH.sel,3]]]"),
  mk none (some "c43-r1-ret[D,gate]#side1") none none none (some "c43-r1-BF3:north[north17[base,lo[e,e:kH.sel,3]]]@F1"),
  mk none none (some "c43-r1-ret[D,gate]#side2") none none (some "c43-r1-BF2:north[north17[base,lo[e,e:kH.sel,3]]]@F2"),
  mk (some "c43-r1-ret[D,gate]#side3") none none none none (some "c43-r1-BF1:north[north17[base,lo[e,e:kH.sel,3]]]@F3")
]

/-- **`BGATE_SIDE0-3` (frame 0) as a `Family`.** -/
def bgateSideFamily : Family Label := Family.ofList bgateSideKeys

theorem bgateSideKeys_nodup : bgateSideKeys.Nodup := by decide +kernel

/-- **Matches the v7f census count** (`BGATE_SIDE{0,1,2,3}_F0`, 4 keys). -/
theorem bgateSideFamily_stock_card : bgateSideFamily.stock.card = 4 := by decide +kernel

/-! ## RET wired residual (194 keys; the plan's "144" corrected, see above) -/

/-- The 194 `RET` (frame 0) census keys not already produced by
`PassDriverReturnGenerated`'s 305-row construction. -/
def retWiredKeys : List (PhysicalTile 3 Label) := [
  mk none none none none (some "c43-r1-ret[('Acont',),32]#side0") (some "c43-r1-ret[('Acont',),33]#side0"),
  mk none none none none (some "c43-r1-ret[('Acont',),33]#side0") (some "c43-r1-ret[('Acont',),34]#side0"),
  mk none none none none (some "c43-r1-ret[('Acont',),34]#side0") (some "c43-r1-ret[('Acont',),35]#side0"),
  mk none none none none (some "c43-r1-ret[('Acont',),35]#side0") (some "c43-r1-ret[('Acont',),36]#side0"),
  mk none none none none (some "c43-r1-ret[('Acont',),36]#side0") (some "c43-r1-ret[('Acont',),37]#side0"),
  mk none none none none (some "c43-r1-ret[('Acont',),37]#side0") (some "c43-r1-ret[('Acont',),38]#side0"),
  mk none none none none (some "c43-r1-ret[('Ain',),2]#side0") (some "c43-r1-ret[('Ain',),1]#side0"),
  mk none none none none (some "c43-r1-ret[('Ain',),3]#side0") (some "c43-r1-ret[('Ain',),2]#side0"),
  mk none none none none (some "c43-r1-ret[('Ain',),4]#side0") (some "c43-r1-ret[('Ain',),3]#side0"),
  mk none none none none (some "c43-r1-ret[('Ain',),5]#side0") (some "c43-r1-ret[('Ain',),4]#side0"),
  mk none none none none (some "c43-r1-ret[('Ain',),6]#side0") (some "c43-r1-ret[('Ain',),5]#side0"),
  mk none none none none (some "c43-r1-ret[('Ain',),7]#side0") (some "c43-r1-ret[('Ain',),6]#side0"),
  mk none none none none (some "c43-r1-ret[('Astop',),10]#side0") (some "c43-r1-ret[('Astop',),11]#side0"),
  mk none none none none (some "c43-r1-ret[('Astop',),6]#side0") (some "c43-r1-ret[('Astop',),7]#side0"),
  mk none none none none (some "c43-r1-ret[('Astop',),7]#side0") (some "c43-r1-ret[('Astop',),8]#side0"),
  mk none none none none (some "c43-r1-ret[('Astop',),8]#side0") (some "c43-r1-ret[('Astop',),9]#side0"),
  mk none none none none (some "c43-r1-ret[('Astop',),9]#side0") (some "c43-r1-ret[('Astop',),10]#side0"),
  mk none none none none (some "c43-r1-ret[('Bcont',),19]#side0") (some "c43-r1-ret[('Bcont',),20]#side0"),
  mk none none none none (some "c43-r1-ret[('Bcont',),20]#side0") (some "c43-r1-ret[('Bcont',),21]#side0"),
  mk none none none none (some "c43-r1-ret[('Bcont',),21]#side0") (some "c43-r1-ret[('Bcont',),22]#side0"),
  mk none none none none (some "c43-r1-ret[('Bcont',),22]#side0") (some "c43-r1-ret[('Bcont',),23]#side0"),
  mk none none none none (some "c43-r1-ret[('Bcont',),23]#side0") (some "c43-r1-ret[('Bcont',),24]#side0"),
  mk none none none none (some "c43-r1-ret[('Bcont',),24]#side0") (some "c43-r1-ret[('Bcont',),25]#side0"),
  mk none none none none (some "c43-r1-ret[('Bcont',),25]#side0") (some "c43-r1-ret[('Bcont',),26]#side0"),
  mk none none none none (some "c43-r1-ret[('Bcont',),26]#side0") (some "c43-r1-ret[('Bcont',),27]#side0"),
  mk none none none none (some "c43-r1-ret[('Bcont',),27]#side0") (some "c43-r1-ret[('Bcont',),28]#side0"),
  mk none none none none (some "c43-r1-ret[('Bcont',),28]#side0") (some "c43-r1-ret[('Bcont',),29]#side0"),
  mk none none none none (some "c43-r1-ret[('Bcont',),29]#side0") (some "c43-r1-ret[('Bcont',),30]#side0"),
  mk none none none none (some "c43-r1-ret[('Bcont',),30]#side0") (some "c43-r1-ret[('Bcont',),31]#side0"),
  mk none none none none (some "c43-r1-ret[('Bin',),10]#side0") (some "c43-r1-ret[('Bin',),9]#side0"),
  mk none none none none (some "c43-r1-ret[('Bin',),11]#side0") (some "c43-r1-ret[('Bin',),10]#side0"),
  mk none none none none (some "c43-r1-ret[('Bin',),12]#side0") (some "c43-r1-ret[('Bin',),11]#side0"),
  mk none none none none (some "c43-r1-ret[('Bin',),13]#side0") (some "c43-r1-ret[('Bin',),12]#side0"),
  mk none none none none (some "c43-r1-ret[('Bin',),14]#side0") (some "c43-r1-ret[('Bin',),13]#side0"),
  mk none none none none (some "c43-r1-ret[('Bin',),15]#side0") (some "c43-r1-ret[('Bin',),14]#side0"),
  mk none none none none (some "c43-r1-ret[('Bin',),7]#side0") (some "c43-r1-ret[('Bin',),6]#side0"),
  mk none none none none (some "c43-r1-ret[('Bin',),8]#side0") (some "c43-r1-ret[('Bin',),7]#side0"),
  mk none none none none (some "c43-r1-ret[('Bin',),9]#side0") (some "c43-r1-ret[('Bin',),8]#side0"),
  mk none none none none (some "c43-r1-ret[('Bstop',),19]#side0") (some "c43-r1-ret[('Bstop',),20]#side0"),
  mk none none none none (some "c43-r1-ret[('Bstop',),20]#side0") (some "c43-r1-ret[('Bstop',),21]#side0"),
  mk none none none none (some "c43-r1-ret[('Bstop',),21]#side0") (some "c43-r1-ret[('Bstop',),22]#side0"),
  mk none none none none (some "c43-r1-ret[('Bstop',),22]#side0") (some "c43-r1-ret[('Bstop',),23]#side0"),
  mk none none none none (some "c43-r1-ret[('Bstop',),23]#side0") (some "c43-r1-ret[('Bstop',),24]#side0"),
  mk none none none none (some "c43-r1-ret[('Bstop',),24]#side0") (some "c43-r1-ret[('Bstop',),25]#side0"),
  mk none none none none (some "c43-r1-ret[('Bstop',),25]#side0") (some "c43-r1-ret[('Bstop',),26]#side0"),
  mk none none none none (some "c43-r1-ret[('Bstop',),26]#side0") (some "c43-r1-ret[('Bstop',),27]#side0"),
  mk none none none none (some "c43-r1-ret[('Bstop',),3]#side0") (some "c43-r1-ret[('Bstop',),4]#side0"),
  mk none none none none (some "c43-r1-ret[('Bstop',),4]#side0") (some "c43-r1-ret[('Bstop',),5]#side0"),
  mk none none none none (some "c43-r1-ret[('Bstop',),5]#side0") (some "c43-r1-ret[('Bstop',),6]#side0"),
  mk none none none none (some "c43-r1-ret[Bin,fork-in]#side0") (some "c43-r1-ret[('Bin',),17]#side0"),
  mk none none none (some "c43-r1-ret[('Astop',),5]#side0") none (some "c43-r1-ret[('Astop',),6]#side0"),
  mk none none none (some "c43-r1-ret[('Bcont',),18]#side0") none (some "c43-r1-ret[('Bcont',),19]#side0"),
  mk none none none (some "c43-r1-ret[('Bstop',),18]#side0") none (some "c43-r1-ret[('Bstop',),19]#side0"),
  mk none none none (some "c43-r1-ret[('C',),5]#side0") (some "c43-r1-ret[('C',),4]#side0") none,
  mk none none none (some "c43-r1-ret[('C',),8]#side0") (some "c43-r1-ret[('C',),7]#side0") none,
  mk none none none (some "c43-r1-ret[B,entry]#side0") (some "c43-r1-ret[('Bin',),0]#side0") none,
  mk none none (some "c43-r1-ret[('Astop',),0]#side0") none (some "c43-r1-ret[Ain,stop]#side0") none,
  mk none none (some "c43-r1-ret[('Astop',),3]#side0") (some "c43-r1-ret[('Astop',),2]#side0") none none,
  mk none none (some "c43-r1-ret[('Astop',),4]#side0") (some "c43-r1-ret[('Astop',),3]#side0") none none,
  mk none none (some "c43-r1-ret[('Astop',),5]#side0") (some "c43-r1-ret[('Astop',),4]#side0") none none,
  mk none none (some "c43-r1-ret[('Bcont',),0]#side0") (some "c43-r1-ret[Bin,cont]#side0") none none,
  mk none none (some "c43-r1-ret[('Bcont',),10]#side0") (some "c43-r1-ret[('Bcont',),9]#side0") none none,
  mk none none (some "c43-r1-ret[('Bcont',),11]#side0") (some "c43-r1-ret[('Bcont',),10]#side0") none none,
  mk none none (some "c43-r1-ret[('Bcont',),12]#side0") (some "c43-r1-ret[('Bcont',),11]#side0") none none,
  mk none none (some "c43-r1-ret[('Bcont',),13]#side0") (some "c43-r1-ret[('Bcont',),12]#side0") none none,
  mk none none (some "c43-r1-ret[('Bcont',),14]#side0") (some "c43-r1-ret[('Bcont',),13]#side0") none none,
  mk none none (some "c43-r1-ret[('Bcont',),15]#side0") (some "c43-r1-ret[('Bcont',),14]#side0") none none,
  mk none none (some "c43-r1-ret[('Bcont',),16]#side0") (some "c43-r1-ret[('Bcont',),15]#side0") none none,
  mk none none (some "c43-r1-ret[('Bcont',),17]#side0") (some "c43-r1-ret[('Bcont',),16]#side0") none none,
  mk none none (some "c43-r1-ret[('Bcont',),18]#side0") (some "c43-r1-ret[('Bcont',),17]#side0") none none,
  mk none none (some "c43-r1-ret[('Bcont',),1]#side0") (some "c43-r1-ret[('Bcont',),0]#side0") none none,
  mk none none (some "c43-r1-ret[('Bcont',),2]#side0") (some "c43-r1-ret[('Bcont',),1]#side0") none none,
  mk none none (some "c43-r1-ret[('Bcont',),6]#side0") (some "c43-r1-ret[('Bcont',),5]#side0") none none,
  mk none none (some "c43-r1-ret[('Bcont',),7]#side0") (some "c43-r1-ret[('Bcont',),6]#side0") none none,
  mk none none (some "c43-r1-ret[('Bcont',),8]#side0") (some "c43-r1-ret[('Bcont',),7]#side0") none none,
  mk none none (some "c43-r1-ret[('Bcont',),9]#side0") (some "c43-r1-ret[('Bcont',),8]#side0") none none,
  mk none none (some "c43-r1-ret[('Bin',),4]#side0") (some "c43-r1-ret[('Bin',),5]#side0") none none,
  mk none none (some "c43-r1-ret[('Bin',),5]#side0") none (some "c43-r1-ret[('Bin',),6]#side0") none,
  mk none none (some "c43-r1-ret[('Bstop',),10]#side0") (some "c43-r1-ret[('Bstop',),9]#side0") none none,
  mk none none (some "c43-r1-ret[('Bstop',),11]#side0") (some "c43-r1-ret[('Bstop',),10]#side0") none none,
  mk none none (some "c43-r1-ret[('Bstop',),14]#side0") (some "c43-r1-ret[('Bstop',),13]#side0") none none,
  mk none none (some "c43-r1-ret[('Bstop',),15]#side0") (some "c43-r1-ret[('Bstop',),14]#side0") none none,
  mk none none (some "c43-r1-ret[('Bstop',),16]#side0") (some "c43-r1-ret[('Bstop',),15]#side0") none none,
  mk none none (some "c43-r1-ret[('Bstop',),17]#side0") (some "c43-r1-ret[('Bstop',),16]#side0") none none,
  mk none none (some "c43-r1-ret[('Bstop',),18]#side0") (some "c43-r1-ret[('Bstop',),17]#side0") none none,
  mk none none (some "c43-r1-ret[('C',),0]#side0") (some "c43-r1-ret[('C',),1]#side0") none none,
  mk none none (some "c43-r1-ret[('C',),1]#side0") (some "c43-r1-ret[('C',),2]#side0") none none,
  mk none none (some "c43-r1-ret[('C',),2]#side0") (some "c43-r1-ret[('C',),3]#side0") none none,
  mk none none (some "c43-r1-ret[('C',),3]#side0") none none (some "c43-r1-ret[('C',),4]#side0"),
  mk none none (some "c43-r1-ret[('C',),5]#side0") (some "c43-r1-ret[('C',),6]#side0") none none,
  mk none none (some "c43-r1-ret[('C',),6]#side0") none none (some "c43-r1-ret[('C',),7]#side0"),
  mk none none (some "c43-r1-ret[('Dcont',),31]#side0") none none (some "c43-r1-ret[('Dcont',),32]#side0"),
  mk none none (some "c43-r1-ret[B,entry]#side0") none (some "c43-r1-ret[('Astop',),11]#side0") none,
  mk none none (some "c43-r1-ret[B,entry]#side0") none (some "c43-r1-ret[('Bcont',),31]#side0") none,
  mk none none (some "c43-r1-ret[D,gate]#side0") (some "c43-r1-ret[D,stop]#side0") none none,
  mk none none (some "c43-r1-ret[D,stop]#side0") (some "c43-r1-ret[D,entry]#side0") (some "c43-r1-ret[D,cont]#side0") none,
  mk none (some "c43-r1-ret[('Acont',),28]#side0") none none none (some "c43-r1-ret[('Acont',),29]#side0"),
  mk none (some "c43-r1-ret[('Acont',),31]#side0") none none none (some "c43-r1-ret[('Acont',),32]#side0"),
  mk none (some "c43-r1-ret[('Ain',),0]#side0") none none (some "c43-r1-ret[('Ain',),1]#side0") none,
  mk none (some "c43-r1-ret[('Astop',),1]#side0") (some "c43-r1-ret[('Astop',),2]#side0") none none none,
  mk none (some "c43-r1-ret[('Bcont',),4]#side0") (some "c43-r1-ret[('Bcont',),5]#side0") none none none,
  mk none (some "c43-r1-ret[('Bin',),16]#side0") none none (some "c43-r1-ret[('Bin',),17]#side0") none,
  mk none (some "c43-r1-ret[('Bin',),1]#side0") none none none (some "c43-r1-ret[('Bin',),0]#side0"),
  mk none (some "c43-r1-ret[('Bstop',),12]#side0") (some "c43-r1-ret[('Bstop',),13]#side0") none none none,
  mk none (some "c43-r1-ret[('Bstop',),1]#side0") (some "c43-r1-ret[('Bstop',),0]#side0") none none none,
  mk none (some "c43-r1-ret[('Bstop',),8]#side0") (some "c43-r1-ret[('Bstop',),9]#side0") none none none,
  mk none (some "c43-r1-ret[('C',),11]#side0") (some "c43-r1-ret[('C',),10]#side0") none none none,
  mk none (some "c43-r1-ret[('C',),9]#side0") (some "c43-r1-ret[('C',),8]#side0") none none none,
  mk none (some "c43-r1-ret[('Dcont',),30]#side0") none (some "c43-r1-ret[('Dcont',),31]#side0") none none,
  mk none (some "c43-r1-ret[('Dcont',),33]#side0") (some "c43-r1-ret[D,entry]#side0") none none none,
  mk none (some "c43-r1-ret[Ain,fork-in]#side0") none none none (some "c43-r1-ret[('Ain',),7]#side0"),
  mk none (some "c43-r1-ret[Bin,stop]#side0") none (some "c43-r1-ret[('Bstop',),0]#side0") none none,
  mk none (some "c43-r1-ret[konn]#side0") none (some "c43-r1-ret[('C',),0]#side0") none none,
  mk (some "c43-r1-ret[('Acont',),0]#side0") none none none none (some "c43-r1-ret[Ain,cont]#side0"),
  mk (some "c43-r1-ret[('Acont',),10]#side0") (some "c43-r1-ret[('Acont',),9]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),11]#side0") (some "c43-r1-ret[('Acont',),10]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),12]#side0") (some "c43-r1-ret[('Acont',),11]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),13]#side0") (some "c43-r1-ret[('Acont',),12]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),14]#side0") (some "c43-r1-ret[('Acont',),13]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),15]#side0") (some "c43-r1-ret[('Acont',),14]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),16]#side0") (some "c43-r1-ret[('Acont',),15]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),17]#side0") (some "c43-r1-ret[('Acont',),16]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),18]#side0") (some "c43-r1-ret[('Acont',),17]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),19]#side0") (some "c43-r1-ret[('Acont',),18]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),1]#side0") (some "c43-r1-ret[('Acont',),0]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),20]#side0") (some "c43-r1-ret[('Acont',),19]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),21]#side0") (some "c43-r1-ret[('Acont',),20]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),22]#side0") (some "c43-r1-ret[('Acont',),21]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),23]#side0") (some "c43-r1-ret[('Acont',),22]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),24]#side0") (some "c43-r1-ret[('Acont',),23]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),25]#side0") (some "c43-r1-ret[('Acont',),24]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),26]#side0") (some "c43-r1-ret[('Acont',),25]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),27]#side0") (some "c43-r1-ret[('Acont',),26]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),28]#side0") (some "c43-r1-ret[('Acont',),27]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),2]#side0") (some "c43-r1-ret[('Acont',),1]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),30]#side0") none none none (some "c43-r1-ret[('Acont',),29]#side0") none,
  mk (some "c43-r1-ret[('Acont',),31]#side0") (some "c43-r1-ret[('Acont',),30]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),3]#side0") (some "c43-r1-ret[('Acont',),2]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),4]#side0") (some "c43-r1-ret[('Acont',),3]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),5]#side0") (some "c43-r1-ret[('Acont',),4]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),6]#side0") (some "c43-r1-ret[('Acont',),5]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),7]#side0") (some "c43-r1-ret[('Acont',),6]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),8]#side0") (some "c43-r1-ret[('Acont',),7]#side0") none none none none,
  mk (some "c43-r1-ret[('Acont',),9]#side0") (some "c43-r1-ret[('Acont',),8]#side0") none none none none,
  mk (some "c43-r1-ret[('Astop',),1]#side0") none none (some "c43-r1-ret[('Astop',),0]#side0") none none,
  mk (some "c43-r1-ret[('Bcont',),3]#side0") none none (some "c43-r1-ret[('Bcont',),2]#side0") none none,
  mk (some "c43-r1-ret[('Bcont',),4]#side0") (some "c43-r1-ret[('Bcont',),3]#side0") none none none none,
  mk (some "c43-r1-ret[('Bin',),16]#side0") none none none none (some "c43-r1-ret[('Bin',),15]#side0"),
  mk (some "c43-r1-ret[('Bin',),1]#side0") (some "c43-r1-ret[('Bin',),2]#side0") none none none none,
  mk (some "c43-r1-ret[('Bin',),2]#side0") (some "c43-r1-ret[('Bin',),3]#side0") none none none none,
  mk (some "c43-r1-ret[('Bin',),3]#side0") none none (some "c43-r1-ret[('Bin',),4]#side0") none none,
  mk (some "c43-r1-ret[('Bstop',),12]#side0") none none (some "c43-r1-ret[('Bstop',),11]#side0") none none,
  mk (some "c43-r1-ret[('Bstop',),1]#side0") (some "c43-r1-ret[('Bstop',),2]#side0") none none none none,
  mk (some "c43-r1-ret[('Bstop',),2]#side0") none none none none (some "c43-r1-ret[('Bstop',),3]#side0"),
  mk (some "c43-r1-ret[('Bstop',),7]#side0") none none none (some "c43-r1-ret[('Bstop',),6]#side0") none,
  mk (some "c43-r1-ret[('Bstop',),8]#side0") (some "c43-r1-ret[('Bstop',),7]#side0") none none none none,
  mk (some "c43-r1-ret[('C',),11]#side0") none (some "c43-r1-ret[D,entry]#side0") none none none,
  mk (some "c43-r1-ret[('C',),9]#side0") none none (some "c43-r1-ret[('C',),10]#side0") none none,
  mk (some "c43-r1-ret[('Dcont',),0]#side0") none none none none (some "c43-r1-ret[D,cont]#side0"),
  mk (some "c43-r1-ret[('Dcont',),10]#side0") (some "c43-r1-ret[('Dcont',),9]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),11]#side0") (some "c43-r1-ret[('Dcont',),10]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),12]#side0") (some "c43-r1-ret[('Dcont',),11]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),13]#side0") (some "c43-r1-ret[('Dcont',),12]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),14]#side0") (some "c43-r1-ret[('Dcont',),13]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),15]#side0") (some "c43-r1-ret[('Dcont',),14]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),16]#side0") (some "c43-r1-ret[('Dcont',),15]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),17]#side0") (some "c43-r1-ret[('Dcont',),16]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),18]#side0") (some "c43-r1-ret[('Dcont',),17]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),19]#side0") (some "c43-r1-ret[('Dcont',),18]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),1]#side0") (some "c43-r1-ret[('Dcont',),0]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),20]#side0") (some "c43-r1-ret[('Dcont',),19]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),21]#side0") (some "c43-r1-ret[('Dcont',),20]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),22]#side0") (some "c43-r1-ret[('Dcont',),21]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),23]#side0") (some "c43-r1-ret[('Dcont',),22]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),24]#side0") (some "c43-r1-ret[('Dcont',),23]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),25]#side0") (some "c43-r1-ret[('Dcont',),24]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),26]#side0") (some "c43-r1-ret[('Dcont',),25]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),27]#side0") (some "c43-r1-ret[('Dcont',),26]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),28]#side0") (some "c43-r1-ret[('Dcont',),27]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),29]#side0") (some "c43-r1-ret[('Dcont',),28]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),2]#side0") (some "c43-r1-ret[('Dcont',),1]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),30]#side0") (some "c43-r1-ret[('Dcont',),29]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),33]#side0") none none none (some "c43-r1-ret[('Dcont',),32]#side0") none,
  mk (some "c43-r1-ret[('Dcont',),3]#side0") (some "c43-r1-ret[('Dcont',),2]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),4]#side0") (some "c43-r1-ret[('Dcont',),3]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),5]#side0") (some "c43-r1-ret[('Dcont',),4]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),6]#side0") (some "c43-r1-ret[('Dcont',),5]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),7]#side0") (some "c43-r1-ret[('Dcont',),6]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),8]#side0") (some "c43-r1-ret[('Dcont',),7]#side0") none none none none,
  mk (some "c43-r1-ret[('Dcont',),9]#side0") (some "c43-r1-ret[('Dcont',),8]#side0") none none none none,
  mk (some "c43-r1-ret[A,entry]#side0") none none none (some "c43-r1-ret[('Acont',),38]#side0") none,
  mk (some "c43-r1-ret[Ain,fork-in]#side0") none none none (some "c43-r1-ret[Ain,cont]#side0") (some "c43-r1-ret[Ain,stop]#side0"),
  mk (some "c43-r1-ret[Bin,stop]#side0") none (some "c43-r1-ret[Bin,cont]#side0") none none (some "c43-r1-ret[Bin,fork-in]#side0"),
  mk (some "c43-r1-ret[konn]#side0") none none none (some "c43-r1-ret[('Bstop',),27]#side0") none
]

/-- **The RET wired residual as a `Family`.** -/
def retWiredFamily : Family Label := Family.ofList retWiredKeys

theorem retWiredKeys_nodup : retWiredKeys.Nodup := by decide +kernel

/-- **Matches the exact residual count** (`RET \ ` the leaf's genuine rows,
194 keys; see the module docstring for the reconciliation with the plan's
144 estimate). -/
theorem retWiredFamily_stock_card : retWiredFamily.stock.card = 194 := by decide +kernel

end Tile.Section4.U4.FamiliesSmall

#print axioms Tile.Section4.U4.FamiliesSmall.legFamily_stock_card
#print axioms Tile.Section4.U4.FamiliesSmall.q6dFamily_stock_card
#print axioms Tile.Section4.U4.FamiliesSmall.bgateFamily_stock_card
#print axioms Tile.Section4.U4.FamiliesSmall.bgateSideFamily_stock_card
#print axioms Tile.Section4.U4.FamiliesSmall.retWiredFamily_stock_card
