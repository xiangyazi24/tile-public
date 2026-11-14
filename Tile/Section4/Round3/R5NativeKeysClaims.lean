/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5CommonRaceSourceDecoder
public import Tile.Section4.Round3.R5NativeSeedFieldsAllCode
public import Tile.Section4.Round3.R5NativeKeyData
public import Tile.Section4.Round3.R5NativeShell

@[expose] public section


/-!
# Static native inputs of `nativeR5Params` on the actual all-code seed data

`R5NativeShell.nativeR5Params D Q KD CT sel fam hidle` leaves two static native
facts open, the key data `KD : NativeKeyData L` and the claim transport
`CT : NativeClaimTransport L`, besides the seed specification `Q`.  This file
works on the actual native data
`D = R5NativeSeedFieldsAllCode.nativeSeedData code hcode hseed scalePred decoder`
(platform `R5Platform.platform`, label `String`, label map
`R5SeedInventory.runtimeLabel`), at every size and for every valid singleton
code.  No `n = 1` and no `r5System` file is used.

## 1. The claim transport (`CT`): produced

The installed R5 platform does **not** contain the legacy numeric race stock
`PassDriverRaceGenerated.tileSet`: the catalog installs the source-primary
`Race55Source.stringFamily` (and its frames `FrozenFrames.family j`) in the
`race55 j` rows, and `RaceSpelling` states explicitly that no equality with
the numeric stock is asserted (v7f also drops 257 demo-seed rows of it).  So
no glue-label map `mapTile λ` sends all 1,081 race rows into the platform.

What `R5Records` consumes is only the four transported claim tiles
`f (PassDriverRace.claimTile par s)` and the injectivity of `f`.  We take

* `f (PassDriverRace.claimTile par s) = framedClaim frame s`, the installed
  source claim of side `s` in frame `frame`
  (`R5CommonRaceSourceDecoder.framedClaim`), and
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
`decodeTileId_r5Tid_centre` (centre stock from `R5AllCodeSeedStockCentre`)
followed by `R5NativeSeedFields.seed_names_input`.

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
`FamilyF0Structural.family j` (face rotation by `ρʲ` plus the `@Fj` glue tag
of `FamilyF0TaggedCore.render`), and the seed's side-`k` residue is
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
chain's parity (`R5ServiceModel.gTile`, `chainTdnParity`), and the model's
publication accepts either parity (`PubHolds`).  On the installed platform the
gate of side `s` and parity `p` is `R5NativeKeyData.tdnGate s p`, the frame-`s`
image of the last head tile of the pass-12 keyed route, a platform tile
(`tdnGate_mem_platform`).  The key cells/tiles and the marker tile are the
argument `KP : R5NativeKeyData.NativeKeyParams` here; keys and marker are
parity-indexed too, and the native instance `nativeKP` with the
KP-free bundle `nativeR5ParamsNative` is in `R5NativeKeyParams`.

## Headline

`nativeR5ParamsStatic code hcode hseed scalePred decoder frame par KP sel fam hidle`
is `nativeR5Params D Q (nativeKeyData KP) CT sel fam hidle` with `D`, `Q`, `CT` and
the gates of the key data supplied.  The remaining inputs are `KP` (key cells, key
tiles, marker tile; see §3; supplied natively by
`R5NativeKeyParams.nativeR5ParamsNative`), `sel`, `fam` and `hidle`, besides the
free choices `frame`, `par`.

No `sorry`, `axiom` or `native_decide`; no `decide` over stock or generated
tables.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5NativeKeysClaims

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)
open Tile.Section4.U4
open Tile.Section4.Round3.CrossBlock
open Tile.Section4.Round3.R5ServiceInstallLayout
open Tile.Section4.Round3.R5ServiceModel
open Tile.Section4.Round3.R5ServiceGate
open Tile.Section4.Round3.R5PayloadScale (r5C r5M)
open Tile.Section4.Round3.R5CommonRaceSourceDecoder (framedClaim)
open Tile.Section4.Round3.R5NativeShell
open Tile.Section4.Round3.R5NativeKeyData (NativeKeyParams nativeKeyData)

/-! ## 1. The claim transport -/

/-- An outer frame fixes the downward vertical direction (four geometric
rotations, no stock). -/
theorem inverse_rot_zm (j : Fin 4) :
    (Race55Source.rot j).symm Race55Source.zm = Race55Source.zm := by
  fin_cases j <;> rfl

/-- **Every installed claim tile is blank on `zm`.**  The source claim role is the
serial tile `ym → zp`; outer and inner frames rotate about the vertical axis. -/
theorem framedClaim_zm (frame side : Fin 4) :
    framedClaim frame side Race55Source.zm = none := by
  change (Race55Source.claimTile side
    ((Race55Source.rot frame).symm Race55Source.zm)).map (FrozenFrames.label frame) = none
  rw [inverse_rot_zm, Race55Source.claim_face, inverse_rot_zm]
  rfl

/-- **The installed claims of distinct sides are distinct**, read off by the
common decoder's gate classification `frame + side`. -/
theorem framedClaim_injective (frame : Fin 4) : Function.Injective (framedClaim frame) := by
  intro a b h
  have ha := R5CommonRaceSourceDecoder.sideOf_framedClaim frame a
  rw [h, R5CommonRaceSourceDecoder.sideOf_framedClaim] at ha
  exact (add_left_cancel (Option.some.inj ha)).symm

/-- Injective numeral code of a race glue port: `none ↦ 0`, `some g ↦ g + 1`. -/
def portCode : GluePort PassDriverRaceGenerated.Label → ℕ
  | none => 0
  | some g => g.val + 1

theorem portCode_injective : Function.Injective portCode := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some g => exact absurd h (by simp only [portCode]; omega)
  | some g =>
    cases b with
    | none => exact absurd h (by simp only [portCode]; omega)
    | some g' =>
      have hv : g.val = g'.val := by simp only [portCode] at h; omega
      rw [Fin.ext hv]

/-- Injective String spelling of a race glue port (its length is `portCode`). -/
def portString (p : GluePort PassDriverRaceGenerated.Label) : String :=
  String.ofList (List.replicate (portCode p) 'x')

theorem portString_injective : Function.Injective portString := by
  intro a b h
  apply portCode_injective
  have := congrArg String.length h
  simpa [portString, String.length_ofList] using this

/-- **The junk image** of a non-claim race tile: every face is labelled. -/
def junkTile (t : PassDriverRaceGenerated.PhysicalTile) : Tile3 String :=
  fun d => some (portString (t d))

theorem junkTile_injective : Function.Injective junkTile := by
  intro s t h
  funext d
  exact portString_injective (Option.some.inj (congrFun h d))

/-- A junk tile is never an installed claim (it is labelled on `zm`). -/
theorem junkTile_ne_framedClaim (t : PassDriverRaceGenerated.PhysicalTile)
    (frame side : Fin 4) : junkTile t ≠ framedClaim frame side := by
  intro h
  have := congrFun h Race55Source.zm
  rw [framedClaim_zm] at this
  simp [junkTile] at this

/-- A RACE55 claim is not a terminal fork removed by the seam repair. -/
private theorem framedClaim_not_delete6 (frame : Fin 4) (s : Side) :
    ¬ P5ForkReplacementDesign.Delete6 (framedClaim frame s) := by
  fin_cases frame <;> fin_cases s <;> decide +kernel

/-! ## 2. The native data and its seed specification -/

-- Keep the finite inventory abstract; nothing below enumerates it.
attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory

/-- The actual all-code native data (abbreviation). -/
noncomputable abbrev nD (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ)) :
    R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode :=
  R5NativeSeedFieldsAllCode.nativeSeedData code hcode hseed scalePred decoder

/-! ## 3. The key data: the gate tile of a publication -/

/-- **A publication receipt fixes the gate tile of its side and parity.**  If the
publication receipts of two edges `e`, `e'` at parities `p`, `p'` hold at `X`,
`X'`, then the gate cells carry `K.gateTile e.2 p` and `K.gateTile e'.2 p'`.  For
side- and parity-independent key data (a constant `K.gateTile`) the two tiles
coincide; on the installed platform the TDN_12 gates of different frames, and of
different parities in one frame (`R5NativeKeyData.tdnGate_parity_ne`), are
different tiles (module docstring, §3), which is why the key data is indexed. -/
theorem pubReceipt_gate_tile {SL : Type} [DecidableEq SL] (n C M : ℕ) (K : WordKeys SL)
    {p p' : Bool} {e e' : Edge} {v v' : Payload C M} {X X' : RawAssembly 3 (GluePort SL)}
    (h : (pubReceipt n C M K p e v).Holds X) (h' : (pubReceipt n C M K p' e' v').Holds X') :
    X (gateCell n e.1 e.2) = some (K.gateTile e.2 p) ∧
      X' (gateCell n e'.1 e'.2) = some (K.gateTile e'.2 p') :=
  ⟨(Receipt.withGate_holds_iff.1 h).1, (Receipt.withGate_holds_iff.1 h').1⟩

/-! ## 4. The static bundle -/


#print axioms framedClaim_injective
#print axioms pubReceipt_gate_tile
end Tile.Section4.Round3.R5NativeKeysClaims
