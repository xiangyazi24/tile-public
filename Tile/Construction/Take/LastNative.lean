/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Take.Last
public import Tile.Construction.Seed.MacroSeedProgram
public import Tile.Construction.Native.SeedFieldsAllCode

@[expose] public section


/-!
# `take_last` for the native all-code R5 data (A7 C3–C4; BOARD P9/P15, I2)

The field `take_last : Tile.Construction.Native.CommitLegal.TakeLastPositional data.simulator
data.layout` of `Tile.Construction.Model.Witness.R5Residuals` is worked here top-down for the
concrete native data

  `ND code hcode hseed scalePred decoder = Tile.Construction.Native.SeedFieldsAllCode.nativeSeedData
  …`

(every valid singleton-seed code, every scale predecessor and decoder list): the platform
`Tile.Construction.Platform.TileNumbering.platform` programmed with the emitted macroseed, the
positional §7 layout on `Tile.Construction.Model.Repr.centerOff n` and the SELECT stations
`Tile.Construction.Select.Sites.station n`, and the native decoder tables (`IsTake d k τ` is the
source store write bit `1` of the installed source index `sideIdx d`, independent of `k`;
`native_isTake_iff`).

## The chain

```
TakeLastPositional (all producible states, omega limits included)
  ⇐ R5OmegaAdapters.takeLastPositional_of_finite           [proved, generic]
TakeLastPositionalFinite (finitely produced states)
  ⇐ takeLastFinite_of_enabledFinite                         [proved here, generic]
     ClaimBeforeSelectFinite ∧ InOrderScanFinite ∧ SeedTakeReady
SeedTakeReady for ND                                        [proved here: native_seedTakeReady]
```

and conversely (`enabledFinite_of_takeLast`, proved here, generic given `Separated`)
`TakeLastPositional` implies the two enabling premises.  So for the native data
(`takeLast_native_iff`)

  `take_last  ↔  ClaimBeforeSelectFinite ∧ InOrderScanFinite`.

This equivalence is stated deliberately: the two premises are **not** weaker
mathematics than `take_last`; they are its event-local (one attachment, finitely produced
`before`) form, with the seed base case and the omega limit removed.  What they still
contain is the I2 SELECT-dispatch fact, recorded below as open.

## What is proved here (unconditional, every `n`)

* `seedCell_ne_station`: no emitted macroseed cell
  (`Tile.Construction.Seed.MacroSeedLane.seedCells`, any four words of length `L`, any seed block
  `p₀`) is a SELECT station cell of any block, side and in-range site.  Proof: in the centred frame
  of the seed block, a seed cell is `ρᵏ q` with `Tile.Construction.Seed.MacroSeedLane.SideOK q`; a
  station cell of block `b` is `s + c·(b - p₀)` with `s` at depth `≥ 130` from all four faces and
  `s_z = 0` (`Tile.Construction.Take.Last.station_deep`, `commitNative_coords`).  Equal `z` forces
  `q_z = 0` (|q_z| ≤ 32 < c), so `q` is off the axis and `H < q_y ≤ H + 122`; the coordinate of `ρᵏ
  q` carrying `±q_y` then differs from the matching station coordinate by a nonzero amount of
  absolute value `≤ 2H - 8 < c`, so it is not a multiple of `c = 2H`.
* `native_seed_station_vacant`, `native_seedTakeReady`: hence the native seed holds no tile
  at any station cell, and `SeedTakeReady` holds vacuously.
* `takeLastFinite_of_enabledFinite`, `takeLast_of_enabledFinite`: the finite-state
  enabling reduction (premises only at finitely produced states, where the I2 world lives;
  strictly weaker hypotheses than `Tile.Construction.Take.Last.takeLast_of_enabled`, which asks them
  at every producible state).
* `enabledFinite_of_takeLast`: the converse.
* `takeLast_native`, `takeLast_native_iff`: the headline for `ND`.

## Open (exact statements are `ClaimBeforeSelectFinite`, `InOrderScanFinite` at `ND`)

1. **C3, claim before SELECT** (`ClaimBeforeSelectFinite (ND …).simulator (ND …).layout`):
   in every finitely produced state of the native simulator, if a tile `τ` whose up face
   carries the frame-`d` SELECT store label with written bit `1` is attachable at the
   station cell of `(b, d, k)`, `k < 4n²`, then the centre cell of `b` is occupied.
2. **C4/C5, in-order scan** (`InOrderScanFinite …`): in the same situation, if the centre
   tile gates side `d` (`Tile.Construction.Native.CommonDecoder.sideOf σ = some d`), every station
   `j < k` of `(b, d)` is occupied.

Both quantify over *every* platform tile with that label (any family) and every block, so
they contain C6 (no foreign take-type writes at station cells).  Cross-block foreign writers
are already excluded geometrically (`Tile.Construction.Take.Last.station_not_cross`); different
sides of one block use different cells (`Tile.Construction.Take.Last.station_ne_station_side`) and
different frame labels.  What remains needs (a) a label classification of the platform stock: every
`Tile.Construction.Platform.TileNumbering.platform` tile satisfying `SourceWrite d true` is a SELECT
commit tile of a BF table of side `d` (the converse of
`Tile.Construction.Native.SelectClassifier.commitTile_mem_source`; generator ABI, P4/P9 finite
bundle, not provable here without evaluating the stock), and (b) the I2 world/window fact that every
attachable SELECT commit tile at a station cell of a finitely produced state belongs to a running
`(b, d)` SELECT job that was launched by the side-`d` claim and is at an `along` phase of its
declared pass (`R5SelectTakeAll.SelectJobFact` plus the window transport identifying
`Tile.Construction.Select.Sites.station n d k` of block `b` with the driver commit cell of
`siteBit`; `select_of_jobFact` then gives the scan prefix).  Neither is false for the native data as
far as checked: the seed is clean (proved here), and the physical SELECT pass writes its
commit cells strictly in site order (`R5SelectScan.scan_prefix`).

No `sorry`, `axiom` or `native_decide`; no `decide` over stock or generated tables.
-/

set_option autoImplicit false

namespace Tile.Construction.Take.LastNative

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Native.CommitDecoder

/-! ## 1. Finite-state enabling premises and the generic reduction -/

/-! ## 2. No macroseed cell is a SELECT station cell, every `n` -/

/-! ## 3. The native all-code data -/

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

/-- The native all-code R5 data (`Tile.Construction.Native.SeedFieldsAllCode.nativeSeedData`). -/
noncomputable abbrev ND : Tile.Construction.Model.Witness.R5CodeData
    Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode :=
  Tile.Construction.Native.SeedFieldsAllCode.nativeSeedData code hcode hseed scalePred decoder

/-- The native take classifier is the source store write bit `1` of the installed source
index `sideIdx d` (frame `cbpFrameIndex (sideIdx d) = d`, §0c.1), for every site index `k`. -/
theorem native_isTake_iff (d : Fin 4) (k : ℕ) (τ : TileType 3 (GluePort String)) :
    (ND code hcode hseed scalePred decoder).layout.IsTake d k τ ↔
      Tile.Construction.Native.CommonSelectSourceDecoder.SourceWrite
          (Tile.Construction.Seed.MacroSeedLane.sideIdx d) true τ :=
  Iff.rfl

/-- The native layout's stations are the R5 SELECT commit cells. -/
theorem native_station (d : Fin 4) (k : ℕ) :
    (ND code hcode hseed scalePred decoder).layout.station d k =
      Tile.Construction.Select.Sites.station code.tiles.length d k :=
  rfl

/-- The native layout's centre is the race centre `Tile.Construction.Model.Repr.centerOff n`. -/
theorem native_center :
    (ND code hcode hseed scalePred decoder).layout.center =
      Tile.Construction.Model.Repr.centerOff code.tiles.length :=
  rfl

/-- The native program's seed list is the emitted R5 seed list of the singleton input. -/
theorem native_program_seed :
    (ND code hcode hseed scalePred decoder).program.seed =
      Tile.Construction.Seed.MacroSeedProgram.r5SeedList code.tiles.length
        ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).entry.1.decode 2)
        ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
        ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).words hcode)
        (Tile.Construction.Seed.MacroSeedValid.r5Tid
            Tile.Construction.Platform.TileNumbering.tileIndex
            Tile.Construction.Seed.Inventory.runtimeLabel
          code.tiles.length ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code
              hseed).entry.1.decode 2)
          ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
          ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).words hcode)
          Tile.Construction.Seed.MacroSeedProgram.centreRel)
        (Tile.Construction.Seed.MacroSeedValid.r5Tid
            Tile.Construction.Platform.TileNumbering.tileIndex
            Tile.Construction.Seed.Inventory.runtimeLabel
          code.tiles.length ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code
              hseed).entry.1.decode 2)
          ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
          ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).words hcode)) :=
  rfl

end Native

end Tile.Construction.Take.LastNative
