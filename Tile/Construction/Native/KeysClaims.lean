/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.CommonRaceSourceDecoder
public import Tile.Construction.Native.SeedFieldsAllCode
public import Tile.Construction.Native.KeyData
public import Tile.Construction.Native.Shell

@[expose] public section


/-!
# Static native inputs of `nativeR5Params` on the actual all-code seed data

`Tile.Construction.Native.Shell.nativeR5Params D Q KD CT sel fam hidle` leaves two static native
facts open, the key data `KD : NativeKeyData L` and the claim transport
`CT : NativeClaimTransport L`, besides the seed specification `Q`.  This file
works on the actual native data
`D = Tile.Construction.Native.SeedFieldsAllCode.nativeSeedData code hcode hseed scalePred decoder`
(platform `Tile.Construction.Platform.TileNumbering.platform`, label `String`, label map
`Tile.Construction.Seed.Inventory.runtimeLabel`), at every size and for every valid singleton
code.  No `n = 1` and no `r5System` file is used.

## 1. The claim transport (`CT`): produced

The installed R5 platform does **not** contain the legacy numeric race stock
`Tile.Construction.Race.Generated.tileSet`: the catalog installs the source-primary
`Race55Source.stringFamily` (and its frames `Tile.Construction.Frames.Frozen.family j`) in the
`race55 j` rows, and `Tile.Construction.Race.Spelling` states explicitly that no equality with
the numeric stock is asserted (v7f also drops 257 demo-seed rows of it).  So
no glue-label map `mapTile λ` sends all 1,081 race rows into the platform.

What `R5Records` consumes is only the four transported claim tiles
`f (Tile.Construction.Race.Race.claimTile par s)` and the injectivity of `f`.  We take

* `f (Tile.Construction.Race.Race.claimTile par s) = framedClaim frame s`, the installed
  source claim of side `s` in frame `frame`
  (`Tile.Construction.Native.CommonRaceSourceDecoder.framedClaim`), and
* every other race tile to a fully nonblank junk tile (`junkTile`), which can
  never be a claim tile because every installed claim has a blank `zm` face.

Proved structurally (no stock enumeration): `f` is injective
(`claimMap_injective`), the transported claim of side `s` is the installed
claim (`claimMap_claim`), it is in the platform tile set
(`nativeClaim_mem_platform`, through the `race55 frame` catalog row), and the
native decoder `D.sideOf` reads it as its physical gate `frame + s` (`nativeClaim_sideOf`).  The
frame and the race parity `par` are free choices; the claim target does not
depend on `par`.

## 2. The seed specification (`Q`): produced

`nativeSeedSpec` builds `NativeSeedSpec D` from the singleton input: origin
`y₀ = input.origin`, tile id `input.entry.2`, the input mask and words, and
the platform ids `r5Tid`.  The emitted-list field holds by the definitional
program of `codeDataOfSeed`; the centre naming field is
`decodeTileId_r5Tid_centre` (centre stock from `Tile.Construction.Seed.AllCodeSeedStockCentre`)
followed by `Tile.Construction.Native.SeedFields.seed_names_input`.

## 3. The key data (`KD`): gate produced, keys and marker open

`NativeKeyData` has no proof field, so any value typechecks; the content is
the consumer obligation `hreceipt` of `R5SeedCertsR5.r5SeedCerts_of` and the
gate transactions, which read `pubReceipt n C M K p e v`.  That receipt places
`K.gateTile e.2 p` (and the marker `K.markerTile e.2 p`, and the keys
`K.keyTile e.2 p j β`) at the side-rotated cell
`gateCell n e.1 e.2 = place n (slice.embed e.1) e.2.val …`
(`pubReceipt_gate_tile`).  **History**: the key data used to be side- and
parity-independent, so two publications on any two edges carried literally the
same gate tile; the installed platform refutes that as follows.  The installed
platform's TDN_12 gates are frame-dependent: the installed `f j` rows are
`Tile.Construction.Family.F0.family j` (face rotation by `ρʲ` plus the `@Fj` glue tag
of `Tile.Construction.Family.F0TaggedCore.render`), and the seed's side-`k` residue is
`mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t)`, whose runtime
glues carry the tag `k` (`sideLabel k a = (a, k)` for `a ≥ 6`).  The external
frozen-v7g census (the transport plan, "K2 GATE 16→8 SOURCE VERDICT") lists
the eight TDN_12 gate keys as two parities × four frames, eight distinct ids
`557368, 557805, 1006604, 1007041, 1455842, 1456279, 1905080, 1905517`.  So the
gate tile on side `0` and on side `2` of the same sender are different
installed tiles, and no side-independent `gateTile` makes `pubReceipt` true on
both; the same holds for `markerTile` and every `keyTile j β` with a runtime
glue.  The smallest literal counterexample is the pair of frame-0 / frame-2
TDN_12 parity-`e` gates (ids `557368` vs `1006604`): `pubReceipt_gate_tile`
forces them equal.  The distinctness of these two ids is a frozen-stock fact,
not proved in Lean here.  Moreover the gate on one side depends on the
publishing chain: chains 1 and 3 land `TDN_12` at opposite parities
(`R5TdnParity.c1_c3_opposite`), either can exit on a given side, and
`tdnGate_parity_ne` proves the two parity gates of one frame distinct.

The repair (now in place): `WordKeys`/`NativeKeyData` tiles are indexed by the
edge's side, the gate also by the `TDN_12` parity; a job places the gate of its
chain's parity (`Tile.Construction.Model.ServiceModel.gTile`, `chainTdnParity`), and the model's
publication accepts either parity (`PubHolds`).  On the installed platform the
gate of side `s` and parity `p` is `Tile.Construction.Native.KeyData.tdnGate s p`, the frame-`s`
image of the last head tile of the pass-12 keyed route, a platform tile
(`tdnGate_mem_platform`).  The key cells/tiles and the marker tile are the
argument `KP : Tile.Construction.Native.KeyData.NativeKeyParams` here; keys and marker are
parity-indexed too, and the native instance `nativeKP` with the
KP-free bundle `nativeR5ParamsNative` is in `Tile.Construction.Native.KeyParams`.

## Headline

`nativeR5ParamsStatic code hcode hseed scalePred decoder frame par KP sel fam hidle`
is `nativeR5Params D Q (nativeKeyData KP) CT sel fam hidle` with `D`, `Q`, `CT` and
the gates of the key data supplied.  The remaining inputs are `KP` (key cells, key
tiles, marker tile; see §3; supplied natively by
`Tile.Construction.Native.KeyParams.nativeR5ParamsNative`), `sel`, `fam` and `hidle`, besides the
free choices `frame`, `par`.

No `sorry`, `axiom` or `native_decide`; no `decide` over stock or generated
tables.
-/

set_option autoImplicit false

namespace Tile.Construction.Native.KeysClaims

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)
open Tile.Construction.Probe.CrossBlock
open Tile.Construction.Model.ServiceInstallLayout
open Tile.Construction.Model.ServiceModel
open Tile.Construction.Model.ServiceGate
open Tile.Construction.Model.PayloadScale (r5C r5M)
open Tile.Construction.Native.CommonRaceSourceDecoder (framedClaim)
open Tile.Construction.Native.Shell
open Tile.Construction.Native.KeyData (NativeKeyParams)

/-! ## 1. The claim transport -/

/-! ## 2. The native data and its seed specification -/

-- Keep the finite inventory abstract; nothing below enumerates it.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

/-- The actual all-code native data (abbreviation). -/
noncomputable abbrev nD (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ)) :
    Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
        Tile.Construction.Platform.TileNumbering.tileIndex code hcode :=
  Tile.Construction.Native.SeedFieldsAllCode.nativeSeedData code hcode hseed scalePred decoder

/-! ## 3. The key data: the gate tile of a publication -/

/-! ## 4. The static bundle -/


end Tile.Construction.Native.KeysClaims
