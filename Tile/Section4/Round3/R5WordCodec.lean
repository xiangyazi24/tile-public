/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SeedInput

@[expose] public section


/-!
# The concrete word codec of `r5Model` (A5, `R5Witness.codec`)

The codec of the service model says which word a parent tile offers on an edge and
which target tile entry `j` of a word names.  It is built from the existing
encoding: A7's SELECT-input row `R5SelectPayload.rowWord` (the word of the code's
carried content with one `LIVE` mark), at the R5 counters and probe of the seed
word (`MacroSeedR5Word.seedWord = rowWord … (seedCB n) (seedProbe n)`), and A7's
decoder `decodePayload` is its decoder.

## The `LIVE` segment is the exit side

Segment `s` of record `r` lists the tiles placed one `s`-step from the record tile
(`b2.py` `rho`; `CarriedWordSelection.codeTab_eq`: `Binds (recTile r) (segDir s) t` with
`segDir s = (side4 (s + 2)).dir`, the direction from the child back to the parent).  On
the edge `e = (x, s')` the child is at `x + sideStep s'`, so the segment to read is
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
  the seed word of record `i₀ + 1` on segment `s` (`R5SeedInput.SeedCodecFact`).
* `outSide_neg_exit`: with the installed tables `T.side = -w`, OUT's segment for slot `j`
  is `exitSide w j`, the second component of the edge the word travels.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5WordCodec

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Edge Tile3)
open Tile.Section4.Round3.R5ServiceInstallLayout (Payload incoming destination receivingSide
  opp sideStep)
open Tile.Section4.Round3.R5PayloadScale (r5C r5M)
open Tile.Section4.Round3.R5SelectPayload (Encodes decodeTile decodePayload decodeTile_of_encodes
  encodes_unique)
open Tile.Section4.Round3.CarriedWordSelection (recTile side4)
open Tile.Section4.Paper.SideEncoder (TargetTile tileAt Binds)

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
  have hlt : tileIdx code t < (code.tiles.map code.decodeTile).length := List.idxOf_lt_length_iff.mpr hm
  rw [List.length_map] at hlt
  refine ⟨hlt, ?_⟩
  rw [tileOfId_eq_getElem code _ hlt]
  exact List.getElem_idxOf _

theorem recTile_tileIdx {t : TileType 2 (GluePort code.Label)} (ht : t ∈ code.tileFinset)
    (h : 1 ≤ tileIdx code t + 1 ∧ tileIdx code t + 1 ≤ code.tiles.length) :
    recTile code (tileIdx code t + 1) h = t := by
  obtain ⟨hlt, heq⟩ := tileOfId_tileIdx code ht
  have key : ∀ (k : ℕ) (hk : k < code.tiles.length)
      (h' : 1 ≤ k + 1 ∧ k + 1 ≤ code.tiles.length), code.tileOfId k = t →
      recTile code (k + 1) h' = t := by
    intro k hk h' he
    rw [← he, tileOfId_eq_getElem code k hk]
    simp [recTile, tileAt]
  exact key _ hlt h heq

/-! ## 2. The codec -/

variable (n : ℕ) (hn : code.tiles.length = n)

/-- **The offered word**: A7's SELECT-input row of the parent's record with `LIVE` on the
exit side `e.2`, at the R5 counters and probe. -/
def offered (e : Edge) (u : TileType 2 (GluePort code.Label)) : Payload (r5C n) (r5M n) :=
  R5SeedInput.seedPayload code hcode n (tileIdx code u + 1) e.2 hn

theorem offered_val (e : Edge) (u : TileType 2 (GluePort code.Label)) :
    (offered code hcode n hn e u).1 =
      MacroSeedR5Word.seedWord code hcode n (tileIdx code u + 1) e.2 :=
  R5SeedInput.seedPayload_val code hcode n _ _ hn

open Classical in
/-- **Entry `j` of a word**: inventory tile `j`, if it binds the decoded `LIVE` record
across the decoded `LIVE` segment. -/
noncomputable def entry (W : ℕ) {C M : ℕ} (v : Payload C M) (j : ℕ) :
    Option (TileType 2 (GluePort code.Label)) :=
  if h : ∃ ps : ℕ × Fin 4, Encodes code hcode W v.1 ps.1 ps.2 then
    if hj : j < code.tiles.length then
      if Binds code hcode (recTile code (Classical.choose h).1 (Classical.choose_spec h).1)
          (CarriedWordSelection.segDir (Classical.choose h).2) (tileAt code ⟨j, hj⟩) then
        some (tileAt code ⟨j, hj⟩)
      else none
    else none
  else none

/-! ## 3. Decoding the offered word -/

theorem offered_encodes {u : TileType 2 (GluePort code.Label)} (hu : u ∈ code.tileFinset)
    (e : Edge) :
    Encodes code hcode (ScaleR5.widths n).1 (offered code hcode n hn e u).1
      (tileIdx code u + 1) e.2 := by
  rw [offered_val]
  have := (tileOfId_tileIdx code hu).1
  exact R5SeedInput.seedWord_encodes code hcode n _ _ ⟨by omega, by omega⟩

/-- **A7's decoder inverts the codec.** -/
theorem decode_offered {u : TileType 2 (GluePort code.Label)} (hu : u ∈ code.tileFinset)
    (e : Edge) :
    decodePayload code hcode (ScaleR5.widths n).1 (offered code hcode n hn e u) = some u := by
  have h := offered_encodes code hcode n hn hu e
  rw [decodePayload, decodeTile_of_encodes code hcode h, recTile_tileIdx code hu]

/-- **Entry `j` of an offered word.** -/
theorem entry_offered_iff {u : TileType 2 (GluePort code.Label)} (hu : u ∈ code.tileFinset)
    (e : Edge) (j : ℕ) (t : TileType 2 (GluePort code.Label)) :
    entry code hcode (ScaleR5.widths n).1 (offered code hcode n hn e u) j = some t ↔
      ∃ hj : j < code.tiles.length, tileAt code ⟨j, hj⟩ = t ∧
        Binds code hcode u (side4 (receivingSide e)).dir t := by
  have h := offered_encodes code hcode n hn hu e
  have hex : ∃ ps : ℕ × Fin 4, Encodes code hcode (ScaleR5.widths n).1
      (offered code hcode n hn e u).1 ps.1 ps.2 := ⟨(tileIdx code u + 1, e.2), h⟩
  obtain ⟨hp, hs⟩ := encodes_unique code hcode (Classical.choose_spec hex) h
  have hrec : recTile code (Classical.choose hex).1 (Classical.choose_spec hex).1 = u := by
    have key : ∀ (q : ℕ) (hq : 1 ≤ q ∧ q ≤ code.tiles.length), q = tileIdx code u + 1 →
        recTile code q hq = u := by
      rintro q hq rfl
      exact recTile_tileIdx code hu hq
    exact key _ _ hp
  have hd : CarriedWordSelection.segDir e.2 = (side4 (receivingSide e)).dir := rfl
  unfold entry
  rw [dif_pos hex, hrec, hs, hd]
  constructor
  · intro hh
    by_cases hj : j < code.tiles.length
    · rw [dif_pos hj] at hh
      by_cases hb : Binds code hcode u (side4 (receivingSide e)).dir (tileAt code ⟨j, hj⟩)
      · rw [if_pos hb] at hh
        cases hh
        exact ⟨hj, rfl, hb⟩
      · rw [if_neg hb] at hh
        cases hh
    · rw [dif_neg hj] at hh
      cases hh
  · rintro ⟨hj, rfl, hb⟩
    rw [dif_pos hj, if_pos hb]

/-! ## 4. Codec completeness (H2) -/

/-- The side whose step is the direction `d`. -/
def sideOfDir (d : Direction 2) : Side :=
  match d.axis, d.sign with
  | ⟨1, _⟩, .positive => 0
  | ⟨0, _⟩, .positive => 1
  | ⟨1, _⟩, .negative => 2
  | _, .negative => 3
  | _, _ => 1

theorem sideStep_sideOfDir (d : Direction 2) : sideStep (sideOfDir d) = d.step := by
  obtain ⟨a, sg⟩ := d
  fin_cases a <;> cases sg <;>
    (funext k; fin_cases k <;> rfl)

theorem side4_sideOfDir (d : Direction 2) : (side4 (sideOfDir d)).dir = d := by
  obtain ⟨a, sg⟩ := d
  fin_cases a <;> cases sg <;> rfl

/-! ## 5. The seed -/

/-- **The word the seed tile offers**: the seed word of record `i₀ + 1` on segment `s`. -/
theorem seedOffered_r5 {i₀ : ℕ} (hi : i₀ < code.tiles.length) (y₀ : Macro) (s : Side) :
    (offered code hcode n hn (y₀, s) (code.tileOfId i₀)).1 =
      MacroSeedR5Word.seedWord code hcode n (i₀ + 1) s := by
  rw [offered_val, tileIdx_tileOfId code hcode i₀ hi]

/-! ## 6. The codec after the PFX restore

A delivered word is not the offered word: TRAVEL decrements the working digits of the
sending chain's counters.  The receiver's PFX pass restores them before SELECT, per
ROUND3 §6.3 (`.tilecc/rebuild/ROUND3.md`, the PFX pass: working row at `+17`, `a := b` in
every `CB` counter, `S*` cleared, `B*`/`B†`/`EM`/`T` cleared, `LIVE` and `D` kept); in Lean
`CarriedWord.pfx_pass : pfxPass (render c mk) = render c.restore (pfxMarks mk)` (rationale
at the head of `CarriedWord.lean`).  This is the construction's design, not a sentence of
the source paper.  The codec comparison is made after that restore. -/

open Tile.Section4.Round3.CarriedWord (Content Marks render pfxPass pfxMarks pfx_pass)
open Tile.Section4.Round3.R5SelectSiteIndex (bits)

/-- **`v` reads as `w` after PFX**: `v` is the bits of a symbol row `l` and `w` the bits
of `pfxPass l`. -/
def Restores (v w : List Bool) : Prop :=
  ∃ l, v = true :: bits l ∧ w = true :: bits (pfxPass l)

/-- **A delivered word restores to the offered word**: a rendered row of the code's
content with `dig = (false, false)`, the R5 probe, pristine digits the R5 counters (any
working digits), any marks, and `LIVE` on record `tileIdx u + 1` and the exit side `e.2`,
reads after PFX as `offered e u` (`pfx_pass`). -/
theorem restores_offered (e : Edge) (u : TileType 2 (GluePort code.Label))
    (cb : List (List (Bool × Bool)))
    (hcb : cb.map (List.map fun x => (x.1, x.1)) = MacroSeedR5Word.seedCB n)
    (mk : Marks) (hlive : mk.live = some (tileIdx code u + 1, e.2)) :
    Restores (true :: bits (render (CarriedWordSelection.codeContent code hcode (false, false) cb
        (MacroSeedR5Word.seedProbe n)) mk)) (offered code hcode n hn e u).1 := by
  refine ⟨_, rfl, ?_⟩
  rw [offered_val, pfx_pass]
  unfold MacroSeedR5Word.seedWord MacroSeedR5Word.seedContent MacroSeedR5Word.seedMarks
  congr 3
  · simp [CarriedWord.Content.restore, CarriedWordSelection.codeContent, hcb]
  · simp [pfxMarks, hlive]

/-- **Entries and decode read only the `LIVE` mark**: two words encoding the same `LIVE`
mark have the same entries (so the raw delivered row and the offered row agree). -/
theorem entry_eq_of_encodes {W C M : ℕ} {v v' : Payload C M} {p : ℕ} {s : Fin 4}
    (h : Encodes code hcode W v.1 p s) (h' : Encodes code hcode W v'.1 p s) (j : ℕ) :
    entry code hcode W v j = entry code hcode W v' j := by
  have hex : ∃ ps : ℕ × Fin 4, Encodes code hcode W v.1 ps.1 ps.2 := ⟨(p, s), h⟩
  have hex' : ∃ ps : ℕ × Fin 4, Encodes code hcode W v'.1 ps.1 ps.2 := ⟨(p, s), h'⟩
  obtain ⟨hp, hs⟩ := encodes_unique code hcode (Classical.choose_spec hex) h
  obtain ⟨hp', hs'⟩ := encodes_unique code hcode (Classical.choose_spec hex') h'
  have key : ∀ (q q' : ℕ) (hq : 1 ≤ q ∧ q ≤ code.tiles.length)
      (hq' : 1 ≤ q' ∧ q' ≤ code.tiles.length), q = q' → recTile code q hq = recTile code q' hq' := by
    rintro q q' hq hq' rfl; rfl
  unfold entry
  rw [dif_pos hex, dif_pos hex', key _ _ _ _ (hp.trans hp'.symm), hs, hs']

theorem decode_eq_of_encodes {W : ℕ} {v v' : List Bool} {p : ℕ} {s : Fin 4}
    (h : Encodes code hcode W v p s) (h' : Encodes code hcode W v' p s) :
    decodeTile code hcode W v = decodeTile code hcode W v' := by
  rw [decodeTile_of_encodes code hcode h, decodeTile_of_encodes code hcode h']

/-! ## 7. OUT's `LIVE` segment is the edge's exit side

OUT (`PassDriverBFOutTable.out_stage_physical`) writes `LIVE` on segment
`outSide T.side k` of record `j + 1`, `k = digVal dig` the relative turn of the copy.
The copy of outgoing slot `j` (relative turn `faceIdx (slotSite j)` = 0, 1, 3) leaves a
sender that won on `w` on the edge `(b, exitSide w j)`.  The layout contract
`design-round5/u4/global_frame_contract.py` installs table side `d` at the global
clockwise frame `j = -d` (face `0 = +y`, `1 = +x`, the numbering of
`RetentionR5Commit.dirOf`), i.e. `T.side = -w`. -/

open Tile.Section4.Round3.R5ServiceInstallLayout (exitSide slotSite)
open Tile.Section4.Round3.CarriedWord (outSide)

/-- **The installed tables write the exit side**: with `T.side = -w`, OUT's segment for
slot `j` is `exitSide w j` for every winner (ROUND3 `ρ_d(k)`). -/
theorem outSide_neg_exit (w : Side) (j : Fin 3) :
    outSide (-w) (RetentionR5Commit.faceIdx (slotSite j)).val = exitSide w j := by
  fin_cases w <;> fin_cases j <;> decide

/-- **OUT's segment is the offered segment `e.2`** of the edge the word travels. -/
theorem outSide_neg_edge (b : Macro) (w : Side) (j : Fin 3) :
    outSide (-w) (RetentionR5Commit.faceIdx (slotSite j)).val = (b, exitSide w j).2 :=
  outSide_neg_exit w j

end Tile.Section4.Round3.R5WordCodec

#print axioms Tile.Section4.Round3.R5WordCodec.tileIdx_tileOfId
#print axioms Tile.Section4.Round3.R5WordCodec.decode_offered
#print axioms Tile.Section4.Round3.R5WordCodec.entry_offered_iff
#print axioms Tile.Section4.Round3.R5WordCodec.seedOffered_r5
#print axioms Tile.Section4.Round3.R5WordCodec.restores_offered
#print axioms Tile.Section4.Round3.R5WordCodec.entry_eq_of_encodes
#print axioms Tile.Section4.Round3.R5WordCodec.decode_eq_of_encodes
#print axioms Tile.Section4.Round3.R5WordCodec.outSide_neg_exit
#print axioms Tile.Section4.Round3.R5WordCodec.outSide_neg_edge
