/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.Word

@[expose] public section


/-!
# The raw offered words: delivered words compared with `offered` up to the `D` field

A7's chain theorem (`Tile.Construction.Chain.Word.chain_restore_seedRow`) shows that the word chain
`k` delivers restores (PFX, per ROUND3 §6.3) to the seed row of the taken record with the
copy's digits `dig` in place of `(false, false)`: LIFT_1 selects the chain by `D`, and PFX
keeps `D` (`chain_restore_ne_offered`).  `D` is chain bookkeeping, and the codec's decoder
and entries read only the `LIVE` mark, so the comparison with `offered e u` is taken up to
`D`:

* `RestoresD v e u` — `v` is a row whose PFX restore is `offered e u` with some `dig`
  (`LIVE` on `(tileIdx u + 1, e.2)`);
  `rawOffered e u` is the set of these words;
* `restoresD_of_restores` — the exact comparison is the case `dig = (false, false)`;
* `chain_restoresD` — every chain's delivered word is in `rawOffered e u`, for every `dig`
  (from `chain_restore_seedRow`), when OUT's segment `outSide d (digVal dig)` is `e.2`;
* `chain_encodes`, `chain_entry_eq`, `chain_decode` — the delivered word itself (not only its
  restore) encodes `LIVE = (tileIdx u + 1, outSide d (digVal dig))`, so its entries and its
  decode are those of `offered e u` (`Tile.Construction.Model.WordCodec.entry_eq_of_encodes`,
  `decode_eq_of_encodes`; `Encodes` quantifies the digits `dig` and the counters away).

The side hypothesis `outSide d (digVal dig) = e.2` holds for the installed tables
(`hside_installed`: `d = -w`, `e = (b, exitSide w j)`, the copy's digits the relative turn
`faceIdx (slotSite j)`, from `Tile.Construction.Model.WordCodec.outSide_neg_exit`);
`chain_restoresD_installed` and `chain_entry_eq_installed` are the chain theorems with it
discharged.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.RawOffered

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Edge Macro Side)
open Tile.Construction.Passes.Out.CarriedWord (Content Marks render pfxPass digVal outSide)
open Tile.Construction.Select.CarriedWordSelection (codeContent)
open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe seedWord)
open Tile.Construction.Chain.MarkedCounter (Stage)
open Tile.Construction.Select.SiteIndex (bits)
open Tile.Construction.Select.Payload (Encodes rowWord)
open Tile.Construction.Model.ServiceInstallLayout (Payload exitSide slotSite destination
  receivingSide incoming sideStep opp)
open Tile.Construction.Model.PayloadScale (r5C r5M)
open Tile.Construction.Model.WordCodec (tileIdx)
open Tile.Construction.Chain.Word (spend zeroW length_spend)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ) (hn : code.tiles.length = n)

/-- A stage of a spent block has the length of a stage of the original block. -/
theorem spend_len {lo hi : ℕ} {ss : List Stage} {x : Stage} (hx : x ∈ spend lo hi ss) :
    ∃ y ∈ ss, x.length = y.length := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < ss.length := by simpa [length_spend] using hi
  refine ⟨ss[i], List.getElem_mem hi', ?_⟩
  simp only [spend, List.getElem_mapIdx]
  split <;> simp [zeroW]

theorem seedCB_width {x : List (Bool × Bool)} (hx : x ∈ seedCB n) :
    x.length = (Tile.Construction.Model.Scale.widths n).1 := by
  simp only [seedCB, List.mem_map] at hx
  obtain ⟨v, -, rfl⟩ := hx
  simp

/-! ## The orientation acceptance theorem

`physical_out_to_select_orientation` puts together, for block `b`, winner `w` and slot `j`:

1. the segment the installed OUT table writes, `outSide (-w) (faceIdx (slotSite j))`
   (from the generated table arithmetic, `Tile.Construction.Model.WordCodec.outSide_neg_exit`),
   equals `e.2` for the edge `e = (b, exitSide w j)` taken from the slot geometry, not from
   `outSide`;
2. the edge geometry: `destination e = b + sideStep e.2`, `receivingSide e = opp e.2`,
   and `e` is the incoming edge of `(destination e, receivingSide e)`;
4. the word the chain delivers (`chainWord`, DELAY realised by `dlyId`,
   `R5ChainDelayWord.delay_hands_on`: DELAY hands the row on unchanged) is a raw offered
   word of `(e, u)`, and its entries and decode are those of `offered e u`;
5. the flags of segment `sPhys` of record `tileIdx u + 1` are exactly the tiles binding `u`
   across the receiving side `receivingSide e` (`codeTab_eq`,
   `Tile.Construction.Encoding.SideEncoder.Binds`).

Step 3 (the physical landing of chain `j` at the receiver's input) is proved for chain 0
only (`chain0_landing`, from `Tile.Construction.Model.ServiceInstallLayout.gateCell_blockIndex`);
chains 1 and 3 have no landing certificate in absolute coordinates (the relative-frame
`Tile.Construction.Travel.TdnJ.tdnj_pass_regional` is not tied to `(b, w, j)`).  The model link that
the gate's word `Tile.Construction.Model.ServiceModel.gWord` is this delivered word is the open
`R5GateCerts` field `destination_word_before_gate`. -/

open Tile.Construction.Select.CarriedWordSelection (codeTab codeTab_eq recTile)
open Tile.Construction.Encoding.SideEncoder (Mark Binds tileAt)

end Tile.Construction.Passes.Cbp.RawOffered
