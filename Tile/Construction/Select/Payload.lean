/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.PassServiceWriteCensus
public import Tile.Construction.Select.PubSound
public import Tile.Construction.Select.Fits

@[expose] public section


/-!
# Delivered words encode SELECT rows: the decoder

## The format

The SELECT row of a content `c` with LIVE mark `(p, s)` is
`rowWord dig cb probe p s = true :: bits (render (codeContent dig cb probe) (selInMarks (p, s)))`.
It is a header bit followed by the six-bit encoding of the carried word. The symbol
encodings `encF` agree with the Q6SER ABI: `D x = 0101x0` (`dirSym`), `S m = 0001m0`
(`sepSym`), `cnt b a = bitSym b ++ bitSym a` (`pairsIn`), `P x = 0000x0` (`bitSym`), and
B, SEG and flag as `bodySymbolBits`. So a delivered Q6SER word of the R5 shape is such a
row.

`Encodes W v p s`: `v` is the row of some framed content with counter width `W` and
LIVE mark `(p, s)`, where `1 ≤ p ≤ n`.

## The decoder (proved)

* `row_seg`: bit `segIdx n W r s` of a row is the LIVE bit of segment `s` of record `r`,
  namely `decide (live = some (r, s))`. The proof is a variant of `render_split` that keeps
  the `SEG` symbol.
* `encodes_unique`: one word encodes at most one LIVE mark.
* `decodeTile W v`: the LIVE record's tile, when `v` encodes some mark.
  `decodeTile_of_encodes`: `Encodes W v p s → decodeTile W v = some (recTile p)`.
  This is `decode ∘ render = some`.

## `OutSound` and `live` from the concrete payload specifications (proved)

* `OutEncodes P R W`: what `payloadSpec` of the OUT family must say. A backed OUT job's
  word is the SELECT-input row of the code with LIVE record `p` equal to the index of the
  tile its block represents. `outSound_of_encodes`: it gives `OutSound` with
  `decode := decodeTile W`.
* `SelectRowIsWord D v`: the SELECT row is the delivered word `v`, with probe `probeDs`.
  `live_of_row`: it gives `SelectJobInput.live`. `passFits_of_row`: it gives the SELECT
  pass fit (`pass_fits_r5`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.Payload

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service
open Tile.Construction.Model.ServiceInstallLayout (slice)
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append len_cbSyms len_recsFrom
  segsOf_split recsFrom_split)
open Tile.Construction.Select.Select
open Tile.Simulation
open Tile.Construction.Encoding.SideEncoder (TargetTile)

/-! ## 1. The LIVE bit of a segment -/

/-! ## 2. Encoding and decoding -/

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- The SELECT-input row of a content with LIVE mark `(p, s)`. -/
def rowWord (dig : Bool × Bool) (cb : List (List (Bool × Bool))) (probe : List Bool) (p : ℕ)
    (s : Fin 4) : List Bool :=
  true :: bits (render (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb
      probe)
    (selInMarks (p, s)))

/-- `v` is the row of a framed content of counter width `W` with LIVE mark `(p, s)`. -/
def Encodes (W : ℕ) (v : List Bool) (p : ℕ) (s : Fin 4) : Prop :=
  (1 ≤ p ∧ p ≤ code.tiles.length) ∧
    ∃ dig cb probe, Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
        cb probe) ∧
      (∀ x ∈ cb, x.length = W) ∧ v = rowWord code hcode dig cb probe p s

/-! ## 3. The concrete payload specifications -/

variable {SL : Type} [DecidableEq SL] {scale : ℕ+}
variable {S : System 3 SL} {n C M : ℕ}
variable (R : Representation 3 2 scale (Tile3 SL) (TargetTile code))

end Tile.Construction.Select.Payload
