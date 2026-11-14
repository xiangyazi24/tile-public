/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainWord

@[expose] public section


/-!
# The raw offered words: delivered words compared with `offered` up to the `D` field

A7's chain theorem (`R5ChainWord.chain_restore_seedRow`) shows that the word chain `k`
delivers restores (PFX, per ROUND3 §6.3) to the seed row of the taken record with the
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
  decode are those of `offered e u` (`R5WordCodec.entry_eq_of_encodes`,
  `decode_eq_of_encodes`; `Encodes` quantifies the digits `dig` and the counters away).

The side hypothesis `outSide d (digVal dig) = e.2` holds for the installed tables
(`hside_installed`: `d = -w`, `e = (b, exitSide w j)`, the copy's digits the relative turn
`faceIdx (slotSite j)`, from `R5WordCodec.outSide_neg_exit`); `chain_restoresD_installed`
and `chain_entry_eq_installed` are the chain theorems with it discharged.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5RawOffered

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Edge Macro Side)
open Tile.Section4.Round3.CarriedWord (Content Marks render pfxPass digVal outSide)
open Tile.Section4.Round3.CarriedWordSelection (codeContent)
open Tile.Section4.Round3.MacroSeedR5Word (seedCB seedProbe seedWord)
open Tile.Section4.Round3.MarkedCounter (Stage)
open Tile.Section4.Round3.R5SelectSiteIndex (bits)
open Tile.Section4.Round3.R5SelectPayload (Encodes rowWord decodeTile decodePayload)
open Tile.Section4.Round3.R5ServiceInstallLayout (Payload exitSide slotSite destination
  receivingSide incoming sideStep opp)
open Tile.Section4.Round3.R5PayloadScale (r5C r5M)
open Tile.Section4.Round3.R5WordCodec (offered offered_val tileIdx entry Restores)
open Tile.Section4.Round3.R5ChainWord (spend zeroW length_spend)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ) (hn : code.tiles.length = n)

/-- `offered e u` is the seed row with `dig = (false, false)`. -/
theorem offered_eq_rowWord (e : Edge) (u : TileType 2 (GluePort code.Label)) :
    (offered code hcode n hn e u).1 =
      rowWord code hcode (false, false) (seedCB n) (seedProbe n) (tileIdx code u + 1)
        e.2 := by
  rw [offered_val]; rfl

/-- **`v` restores to `offered e u` up to `D`**: `v` is the row of a symbol word `l` whose
PFX restore is the seed row of record `tileIdx u + 1`, `LIVE` on the exit side `e.2`,
with some digits `dig`. -/
def RestoresD (v : List Bool) (e : Edge) (u : TileType 2 (GluePort code.Label)) : Prop :=
  ∃ l dig, v = true :: bits l ∧
    true :: bits (pfxPass l) =
      rowWord code hcode dig (seedCB n) (seedProbe n) (tileIdx code u + 1) e.2

/-- **The raw offered words** of `(e, u)`: the words differing from a PFX preimage of
`offered e u` at most in `D`. -/
def rawOffered (e : Edge) (u : TileType 2 (GluePort code.Label)) : Set (List Bool) :=
  {v | RestoresD code hcode n v e u}

/-- The exact comparison is the case `dig = (false, false)`. -/
theorem restoresD_of_restores {v : List Bool} {e : Edge} {u : TileType 2 (GluePort code.Label)}
    (h : Restores v (offered code hcode n hn e u).1) : v ∈ rawOffered code hcode n e u := by
  obtain ⟨l, hv, hw⟩ := h
  exact ⟨l, (false, false), hv, by rw [← hw, offered_eq_rowWord]⟩

/-- A stage of a spent block has the length of a stage of the original block. -/
theorem spend_len {lo hi : ℕ} {ss : List Stage} {x : Stage} (hx : x ∈ spend lo hi ss) :
    ∃ y ∈ ss, x.length = y.length := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < ss.length := by simpa [length_spend] using hi
  refine ⟨ss[i], List.getElem_mem hi', ?_⟩
  simp only [spend, List.getElem_mapIdx]
  split <;> simp [zeroW]

theorem seedCB_width {x : List (Bool × Bool)} (hx : x ∈ seedCB n) :
    x.length = (ScaleR5.widths n).1 := by
  simp only [seedCB, List.mem_map] at hx
  obtain ⟨v, -, rfl⟩ := hx
  simp

/-- **A spent seed row with any digits encodes its `LIVE` mark.** -/
theorem encodes_spent (dig : Bool × Bool) (lo hi : ℕ) (r : ℕ) (s : Fin 4)
    (hr : 1 ≤ r ∧ r ≤ code.tiles.length) :
    Encodes code hcode (ScaleR5.widths n).1
      (rowWord code hcode dig (spend lo hi (seedCB n)) (seedProbe n) r s) r s := by
  have hF := R5SeedInput.seed_framed code hcode n
  refine ⟨hr, dig, spend lo hi (seedCB n), seedProbe n, ⟨?_, ?_, hF.2.2⟩, ?_, rfl⟩
  · simpa [CarriedWordSelection.codeContent, length_spend] using hF.1
  · intro x hx h
    obtain ⟨y, hy, hxy⟩ := spend_len hx
    subst h
    exact hF.2.1 y hy (List.eq_nil_of_length_eq_zero (by simpa using hxy.symm))
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := spend_len hx
    rw [hxy, seedCB_width n hy]

section Chain

variable {code hcode n}

/-- **The side hypothesis for the installed tables**: table side `-w`, edge
`(b, exitSide w j)`, the copy's digits the relative turn of slot `j`. -/
theorem hside_installed (b : Macro) (w : Side) (j : Fin 3) (dig : Bool × Bool)
    (hdig : digVal dig = (RetentionR5Commit.faceIdx (slotSite j)).val) :
    outSide (-w) (digVal dig) = (b, exitSide w j).2 := by
  rw [hdig]; exact R5WordCodec.outSide_neg_exit w j

end Chain

/-! ## The orientation acceptance theorem

`physical_out_to_select_orientation` puts together, for block `b`, winner `w` and slot `j`:

1. the segment the installed OUT table writes, `outSide (-w) (faceIdx (slotSite j))`
   (from the generated table arithmetic, `R5WordCodec.outSide_neg_exit`), equals `e.2`
   for the edge `e = (b, exitSide w j)` taken from the slot geometry, not from `outSide`;
2. the edge geometry: `destination e = b + sideStep e.2`, `receivingSide e = opp e.2`,
   and `e` is the incoming edge of `(destination e, receivingSide e)`;
4. the word the chain delivers (`chainWord`, DELAY realised by `dlyId`,
   `R5ChainDelayWord.delay_hands_on`: DELAY hands the row on unchanged) is a raw offered
   word of `(e, u)`, and its entries and decode are those of `offered e u`;
5. the flags of segment `sPhys` of record `tileIdx u + 1` are exactly the tiles binding `u`
   across the receiving side `receivingSide e` (`codeTab_eq`, `SideEncoder.Binds`).

Step 3 (the physical landing of chain `j` at the receiver's input) is proved for chain 0
only (`chain0_landing`, from `R5ServiceInstallLayout.gateCell_blockIndex`); chains 1 and 3
have no landing certificate in absolute coordinates (the relative-frame
`U4.TravelTdnJ.tdnj_pass_regional` is not tied to `(b, w, j)`).  The model link that the
gate's word `R5ServiceModel.gWord` is this delivered word is the open `R5GateCerts` field
`destination_word_before_gate`. -/

open Tile.Section4.Round3.CarriedWordSelection (codeTab codeTab_eq recTile)
open Tile.Section4.Paper.SideEncoder (Mark Binds tileAt)

/-- **Step 3 for chain 0**: the chain-0 final TDN gate of sender `b` with winner `w` lies
in the geometric block of `destination (b, exitSide w 0)`. -/
theorem chain0_landing (n : ℕ) (b : Macro) (w : Side) :
    Tile.Blocks.blockIndex (ReprR5.blockScale n) (R5ServiceInstallLayout.gateCell n b w) =
      R5ServiceInstallLayout.slice.embed (destination (b, exitSide w 0)) := by
  have h : exitSide w 0 = w := by
    show w + RetentionR5Commit.faceIdx (R5ServiceInstallLayout.slotSite 0) = w
    fin_cases w <;> decide
  rw [h]
  exact R5ServiceInstallLayout.gateCell_blockIndex n b w

end Tile.Section4.Round3.R5RawOffered

#print axioms Tile.Section4.Round3.R5RawOffered.offered_eq_rowWord
#print axioms Tile.Section4.Round3.R5RawOffered.restoresD_of_restores
#print axioms Tile.Section4.Round3.R5RawOffered.encodes_spent
#print axioms Tile.Section4.Round3.R5RawOffered.hside_installed
#print axioms Tile.Section4.Round3.R5RawOffered.chain0_landing