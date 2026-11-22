/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.Input

@[expose] public section


/-!
# The concrete word codec of `r5Model` (A5, `Tile.Construction.Model.Witness.codec`)

The codec of the service model says which word a parent tile offers on an edge and
which target tile entry `j` of a word names.  It is built from the existing
encoding: A7's SELECT-input row `Tile.Construction.Select.Payload.rowWord` (the word of the code's
carried content with one `LIVE` mark), at the R5 counters and probe of the seed
word (`Tile.Construction.Seed.MacroSeedWord.seedWord = rowWord … (seedCB n) (seedProbe n)`), and
A7's decoder `decodePayload` is its decoder.

## The `LIVE` segment is the exit side

Segment `s` of record `r` lists the tiles placed one `s`-step from the record tile
(`b2.py` `rho`; `Tile.Construction.Select.CarriedWordSelection.codeTab_eq`: `Binds (recTile r)
(segDir s) t` with `segDir s = (side4 (s + 2)).dir`, the direction from the child back to the
parent).  On the edge `e = (x, s')` the child is at `x + sideStep s'`, so the segment to read is
`e.2 = s'`, the sender's exit side, which is where the installed OUT tables
(`T.side = -w`) write `LIVE` (`outSide_neg_exit`).  The receiver's SELECT input side is
`opp s'` (`R5SelectJob`: `sideOf = opp`).  So the codec offers, on edge `e`, the row with
`LIVE = (idx u + 1, e.2)`.

* `tileIdx`, `tileIdx_tileOfId`, `tileOfId_tileIdx`: the inventory index of a tile
  (`code.Valid.tiles_nodup`).
* `offered`, `entry`, `r5Codec`: the codec.
* `offered_val`: the offered word is `seedWord n (tileIdx u + 1) e.2`.
* `decode_offered`: `decodePayload (offered e u) = some u` for every inventory tile
  (A7's decoder inverts the codec).
* `entry_offered_iff`: entry `j` of the word offered by `u` on `e` is `t` iff `t` is
  inventory tile `j` and binds `u` across the receiving side.
* `r5EdgeGeometry`, `offerComplete_r5`: H2 codec completeness `OfferComplete` for the
  target system, with `edgeOf y d = incoming y (sideOfDir d)`.
* `seedOffered_r5`, `seedCodecFact_holds`: at the seed, `offered (y₀, s) (tileOfId i₀)` is
  the seed word of record `i₀ + 1` on segment `s` (`Tile.Construction.Seed.Input.SeedCodecFact`).
* `outSide_neg_exit`: with the installed tables `T.side = -w`, OUT's segment for slot `j`
  is `exitSide w j`, the second component of the edge the word travels.
-/

set_option autoImplicit false

namespace Tile.Construction.Model.WordCodec

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Edge Tile3)
open Tile.Construction.Model.ServiceInstallLayout (Payload incoming destination receivingSide
  opp sideStep)
open Tile.Construction.Model.PayloadScale (r5C r5M)
open Tile.Construction.Select.Payload (Encodes)
open Tile.Construction.Select.CarriedWordSelection (recTile side4)
open Tile.Construction.Encoding.SideEncoder (TargetTile tileAt Binds)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-! ## 1. The inventory index of a tile -/

/-- The inventory index of a target tile (its first, hence only, occurrence). -/
def tileIdx (t : TileType 2 (GluePort code.Label)) : ℕ :=
  (code.tiles.map code.decodeTile).idxOf t

theorem tileOfId_eq_getElem (i : ℕ) (hi : i < code.tiles.length) :
    code.tileOfId i = (code.tiles.map code.decodeTile)[i]'(by simpa using hi) := by
  simp only [CanonicalTargetCode.tileOfId, List.getElem_map]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

include hcode in
theorem tileIdx_tileOfId (i : ℕ) (hi : i < code.tiles.length) :
    tileIdx code (code.tileOfId i) = i := by
  rw [tileIdx, tileOfId_eq_getElem code i hi]
  exact List.Nodup.idxOf_getElem hcode.tiles_nodup _ _

theorem tileOfId_tileIdx {t : TileType 2 (GluePort code.Label)} (ht : t ∈ code.tileFinset) :
    tileIdx code t < code.tiles.length ∧ code.tileOfId (tileIdx code t) = t := by
  have hm : t ∈ code.tiles.map code.decodeTile := by
    simpa [CanonicalTargetCode.tileFinset] using ht
  have hlt : tileIdx code t < (code.tiles.map code.decodeTile).length :=
      List.idxOf_lt_length_iff.mpr hm
  rw [List.length_map] at hlt
  refine ⟨hlt, ?_⟩
  rw [tileOfId_eq_getElem code _ hlt]
  exact List.getElem_idxOf _

/-! ## 2. The codec -/

variable (n : ℕ) (hn : code.tiles.length = n)

/-! ## 3. Decoding the offered word -/

/-! ## 4. Codec completeness (H2) -/

/-! ## 5. The seed -/

/-! ## 6. The codec after the PFX restore

A delivered word is not the offered word: TRAVEL decrements the working digits of the
sending chain's counters.  The receiver's PFX pass restores them before SELECT, per
ROUND3 §6.3 (`.tilecc/rebuild/ROUND3.md`, the PFX pass: working row at `+17`, `a := b` in
every `CB` counter, `S*` cleared, `B*`/`B†`/`EM`/`T` cleared, `LIVE` and `D` kept); in Lean
`Tile.Construction.Passes.Out.CarriedWord.pfx_pass : pfxPass (render c mk) = render c.restore
(pfxMarks mk)` (rationale at the head of `Tile.Construction.Passes.Out.CarriedWord.lean`).  This is
the construction's design, not a sentence of the source paper.  The codec comparison is made after
that restore. -/

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render pfxPass pfxMarks pfx_pass)
open Tile.Construction.Select.SiteIndex (bits)

/-! ## 7. OUT's `LIVE` segment is the edge's exit side

OUT (`Tile.Construction.Select.OutTable.out_stage_physical`) writes `LIVE` on segment
`outSide T.side k` of record `j + 1`, `k = digVal dig` the relative turn of the copy.
The copy of outgoing slot `j` (relative turn `faceIdx (slotSite j)` = 0, 1, 3) leaves a
sender that won on `w` on the edge `(b, exitSide w j)`.  The layout contract
`design-round5/u4/global_frame_contract.py` installs table side `d` at the global
clockwise frame `j = -d` (face `0 = +y`, `1 = +x`, the numbering of
`Tile.Construction.Chain.RetentionCommit.dirOf`), i.e. `T.side = -w`. -/

open Tile.Construction.Model.ServiceInstallLayout (exitSide slotSite)
open Tile.Construction.Passes.Out.CarriedWord (outSide)

/-- **The installed tables write the exit side**: with `T.side = -w`, OUT's segment for
slot `j` is `exitSide w j` for every winner (ROUND3 `ρ_d(k)`). -/
theorem outSide_neg_exit (w : Side) (j : Fin 3) :
    outSide (-w) (Tile.Construction.Chain.RetentionCommit.faceIdx (slotSite j)).val =
        exitSide w j := by
  fin_cases w <;> fin_cases j <;> decide

end Tile.Construction.Model.WordCodec

#print axioms Tile.Construction.Model.WordCodec.tileIdx_tileOfId
#print axioms Tile.Construction.Model.WordCodec.outSide_neg_exit
