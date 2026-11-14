/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTakeSites
import Tile.Section4.Round3.R5StarStationCell

/-! # Static SELECT prefix stations before a TAKE, and the exact decode they force

`docs/r5-colored-one-step-proof.md` §6.5 (`ScriptDecodesExact`), corrected by cold review
the source analysis §4 and §7.3: the earlier PASS stores need the written bit `bp = 0`, which is
`TakeSitesPassed` (`R5StarTakeSites.takeSitesPassed`, checked), not only the read bit;
and the exact value `= some t` needs the station-index arithmetic.

This module works for a **prospective** SELECT, with no actual history: every object is a
function of a SELECT station role (its word, side, parity, frame and option path).

* `outputPath_split`: an installed option path splits at every input boundary;
* `prefixColumn`: for a station `role` and an earlier column `j`, the column trace at `j`
  obtained by splitting `role`'s own option path; its written bit is entry `j` of `role`'s
  written prefix (`prefixColumn_bp`);
* `prefixStation role j hj slot`: the SELECT station of that column at `slot`, with the
  same word, side, parity and frame as `role`;
* `passStation_tile`, `passStation_position`: for an even TAKE station on the normalized
  word of a receiver context whose input encodes a SELECT row, the slot-8 station of the
  column of every earlier site `j` carries a PASS of decoder side `2 + side` at the
  positional station `j`;
* `take_decodes_exact`: every raw assembly holding the context's claim, the TAKE tile and
  these PASS tiles decodes the receiver to the positional candidate of the TAKE site.
* `bindingSite`: the binding-set candidate theorem — a tile of the binding set of the LIVE
  record across `segDir s` is the positional candidate of the site
  `4n(p-1) + n·s + j` (the station-index arithmetic of `R5StarSelectTake.take_candidate`).
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarSelectPrefixStations
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open Tile.Section4.Paper.SideEncoder (bindingSet)
open R5StarHistory R5StarSource
noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

/-! ## 1. Splitting an option path -/

/-- An installed option path splits at every input boundary. -/
theorem outputPath_split {D : PassDriverSelect.Data} :
    ∀ (i₁ i₂ : List Bool) {s t : Nat} {o : List Bool},
      SelectPrefixEffect.OutputPath D s (i₁ ++ i₂) o t →
      ∃ o₁ o₂ u, o = o₁ ++ o₂ ∧ SelectPrefixEffect.OutputPath D s i₁ o₁ u ∧
        SelectPrefixEffect.OutputPath D u i₂ o₂ t
  | [], i₂, s, t, o, h => ⟨[], o, s, rfl, .nil s, h⟩
  | b :: bs, i₂, s, t, o, h => by
    rw [List.cons_append] at h
    cases h with
    | cons _ _ _ out _ r hr hs hb hk h' =>
      obtain ⟨o₁, o₂, u, rfl, h₁, h₂⟩ := outputPath_split bs i₂ h'
      exact ⟨r.bp :: o₁, o₂, u, rfl, .cons s b bs o₁ u r hr hs hb hk h₁, h₂⟩

/-! ## 2. The column traces of earlier columns -/

theorem prefixColumn_exists (role : SelectStationRole) (j : Nat) (hj : j < role.column.val) :
    ∃ tr : SelectColumn role.side role.odd role.word.bits
        ⟨j, lt_trans hj role.column.isLt⟩,
      role.trace.writtenPrefix[j]? = some tr.row.bp := by
  have hjl : j < role.word.bits.length := lt_trans hj role.column.isLt
  have htake : role.word.bits.take role.column.val =
      role.word.bits.take j ++
        (role.word.bits[j] :: (role.word.bits.drop (j + 1)).take (role.column.val - j - 1)) := by
    have h1 : role.column.val = j + (role.column.val - j) := by omega
    have h2 : role.column.val - j = (role.column.val - j - 1) + 1 := by omega
    conv_lhs => rw [h1, List.take_add, List.drop_eq_getElem_cons hjl, h2, List.take_succ_cons]
  have hP := role.trace.path
  rw [htake] at hP
  obtain ⟨o₁, o₂, u, ho, P₁, P₂⟩ := outputPath_split _ _ hP
  cases P₂ with
  | cons _ _ _ out _ r hr hs hb hk _ =>
    refine ⟨⟨o₁, u, P₁, r, hr, hs, hb⟩, ?_⟩
    have hlen : o₁.length = j := by
      rw [P₁.length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hjl)]
    rw [ho, List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self]
    rfl

/-- The column trace of an earlier column `j`, from `role`'s own option path. -/
def prefixColumn (role : SelectStationRole) (j : Nat) (hj : j < role.column.val) :
    SelectColumn role.side role.odd role.word.bits ⟨j, lt_trans hj role.column.isLt⟩ :=
  Classical.choose (prefixColumn_exists role j hj)

theorem prefixColumn_bp (role : SelectStationRole) (j : Nat) (hj : j < role.column.val) :
    role.trace.writtenPrefix[j]? = some (prefixColumn role j hj).row.bp :=
  Classical.choose_spec (prefixColumn_exists role j hj)

/-- The station of the earlier column `j` at `slot`, with `role`'s word, side, parity
and frame. -/
def prefixStation (role : SelectStationRole) (j : Nat) (hj : j < role.column.val)
    (slot : Fin ((R5StarOutgoingSource.cbpData role.side role.odd).slots
      (prefixColumn role j hj).row.b (prefixColumn role j hj).row.bp).length) :
    SelectStationRole where
  word := role.word
  side := role.side
  odd := role.odd
  column := ⟨j, lt_trans hj role.column.isLt⟩
  trace := prefixColumn role j hj
  slot := slot
  frame := role.frame
  frame_eq := role.frame_eq

/-! ## 3. PASS stations before an even TAKE -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The read bit of an earlier column is the word bit. -/
theorem prefixColumn_b (role : SelectStationRole) (j : Nat) (hj : j < role.column.val) :
    (prefixColumn role j hj).row.b = role.word.bits[j]'(lt_trans hj role.column.isLt) :=
  (prefixColumn role j hj).read_eq

/-- An even read-zero row has a slot 8. -/
theorem slot_eight_lt (side : Fin 4) (odd b bp : Bool) (hodd : odd = false) (hb : b = false) :
    8 < ((R5StarOutgoingSource.cbpData side odd).slots b bp).length := by
  subst hodd; subst hb
  exact (List.getElem?_eq_some_iff.mp (R5NativeSelectClassifier.even_commit_getElem side bp)).1

/-- The facts of the receiver's SELECT at an earlier site: the read bit is `0` (the
encoding) and the written bit is `0` (`TakeSitesPassed`). -/
theorem site_bits (context : ReceiverContext code) {p : Nat} {s : Fin 4}
    (hEnc : R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
      context.original.bits p s)
    (take : SelectStationRole) (hw : take.word = context.selectWord) (hodd : take.odd = false)
    (htake : take.IsTake) (k : Nat) (hk : k < R5SelectSites.siteCount code.tiles.length)
    (hcol : take.column.val =
      R5SelectSites.siteBit code.tiles.length (ScaleR5.widths code.tiles.length).1 k)
    (j : Nat) (hj : j < k) :
    ∃ hlt : R5SelectSites.siteBit code.tiles.length (ScaleR5.widths code.tiles.length).1 j <
        take.column.val,
      (prefixColumn take _ hlt).row.b = false ∧ (prefixColumn take _ hlt).row.bp = false := by
  have hjk := R5SelectSites.siteBit_strictMono code.tiles.length
    (ScaleR5.widths code.tiles.length).1 hj
  have hlt : R5SelectSites.siteBit code.tiles.length (ScaleR5.widths code.tiles.length).1 j <
      take.column.val := by rw [hcol]; exact hjk
  refine ⟨hlt, ?_, ?_⟩
  · have hlenw : take.word.bits.length = ScaleR5.wordLengthR5 code.tiles.length := by
      rw [hw]; exact R5StarFirstDecodeChronology.selectWord_length context
    have hsb : R5SelectSites.siteBit code.tiles.length (ScaleR5.widths code.tiles.length).1 j <
        context.selectWord.bits.length := by
      rw [R5StarFirstDecodeChronology.selectWord_length, ← hlenw]
      exact lt_trans hlt take.column.isLt
    have hz := R5StarTakeAuth.siteBitsZero_of_encodes code hcode context hEnc j (by omega) hsb
    have h1 : take.word.bits[R5SelectSites.siteBit code.tiles.length
        (ScaleR5.widths code.tiles.length).1 j]? = some (prefixColumn take _ hlt).row.b := by
      rw [prefixColumn_b, List.getElem?_eq_getElem]
    have hbits : take.word.bits = context.selectWord.bits := by rw [hw]
    have h2 : take.word.bits[R5SelectSites.siteBit code.tiles.length
        (ScaleR5.widths code.tiles.length).1 j]? = some false := by
      rw [hbits, List.getElem?_eq_getElem hsb, hz]
    rw [h2] at h1
    exact (Option.some.inj h1).symm
  · have hEnc' : R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
        take.word.bits p s := by
      rw [hw]
      exact q6Run_head_encodes code hcode _ context.original.bits p s hEnc
    have hpass := R5StarTakeSites.takeSitesPassed code hcode take hodd htake p s hEnc' j hlt
    rw [prefixColumn_bp take _ hlt] at hpass
    exact Option.some.inj hpass

/-! ## 4. The exact decode forced by the claim, the TAKE and the PASS stations -/

/-- The prefix station of column `siteBit j` at slot 8 of an even read-zero row: the
PASS station of site `j`. -/
theorem passStation_facts (context : ReceiverContext code) (take : SelectStationRole)
    (hrole : R5StarCaseEntry.ScriptRole hcode hseed context take)
    (j : Nat) (hlt : R5SelectSites.siteBit code.tiles.length (ScaleR5.widths code.tiles.length).1 j <
      take.column.val)
    (hb : (prefixColumn take _ hlt).row.b = false) (hbp : (prefixColumn take _ hlt).row.bp = false)
    (h8 : 8 < ((R5StarOutgoingSource.cbpData take.side take.odd).slots
      (prefixColumn take _ hlt).row.b (prefixColumn take _ hlt).row.bp).length) :
    (prefixStation take _ hlt ⟨8, h8⟩).position =
        Blocks.cellOf (ReprR5.blockScale code.tiles.length)
          (Paper.GridLayout.slice.embed context.receiver)
          (R5SelectSites.station code.tiles.length (2 + context.side) j) ∧
      (R5StarConstruction.layout code hcode hseed 0 []).IsPass (2 + context.side) j
        (prefixStation take _ hlt ⟨8, h8⟩).tile := by
  obtain ⟨hw, hs, hodd, hframe⟩ := hrole
  set r := prefixStation take _ hlt ⟨8, h8⟩ with hr
  have hodd' : r.odd = false := hodd
  have hb' : r.trace.row.b = false := hb
  have hbp' : r.trace.row.bp = false := hbp
  have hslot : r.slot.val = 8 := rfl
  have hloc := R5StarStationCell.commit_slot_eight r hodd' hb' hslot
  have hlenw : take.word.bits.length = ScaleR5.wordLengthR5 code.tiles.length := by
    rw [hw]; exact R5StarFirstDecodeChronology.selectWord_length context
  have hm : r.column.val < ScaleR5.wordLengthR5 code.tiles.length := by
    rw [← hlenw]; exact lt_trans hlt take.column.isLt
  have hpos := R5StarStationCell.commit_position hcode hseed context r hframe hloc hm
  refine ⟨hpos, ?_⟩
  rw [R5StarConstruction.pass_iff]
  have hside : r.side = MacroSeedR5Lane.sideIdx (2 + context.side) := by
    change take.side = _
    rw [hs]; rfl
  rw [← hside]
  exact R5StarTakeDecode.pass_tile r hodd' hb' hslot hbp'

/-- **Exact decode of a prospective SELECT** (`ScriptDecodesExact`, ∀-context form):
a receiver context whose input encodes a SELECT row, an even TAKE station of its native
SELECT at site `k` with positional candidate `t`, and any raw assembly holding the claim,
the TAKE tile and the PASS tiles of every earlier site: the receiver decodes to `t`. -/
theorem take_decodes_exact (context : ReceiverContext code) {p : Nat} {s : Fin 4}
    (hEnc : R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
      context.original.bits p s)
    (take : SelectStationRole) (hrole : R5StarCaseEntry.ScriptRole hcode hseed context take)
    (htake : take.IsTake) (k : Nat) (hk : k < R5SelectSites.siteCount code.tiles.length)
    (hcol : take.column.val =
      R5SelectSites.siteBit code.tiles.length (ScaleR5.widths code.tiles.length).1 k)
    (t : TileType 2 (GluePort code.Label))
    (hcand : R5SelectSites.cand code code.tiles.length (2 + context.side) k = some t)
    (X : RawAssembly 3 (GluePort String))
    (hclaim : X (context.centre hcode hseed) = some context.claimTile)
    (htakeX : X take.position = some take.tile)
    (hpassX : ∀ j, j < k → ∀ (hlt : R5SelectSites.siteBit code.tiles.length
        (ScaleR5.widths code.tiles.length).1 j < take.column.val)
      (h8 : 8 < ((R5StarOutgoingSource.cbpData take.side take.odd).slots
        (prefixColumn take _ hlt).row.b (prefixColumn take _ hlt).row.bp).length),
      X (prefixStation take _ hlt ⟨8, h8⟩).position =
        some (prefixStation take _ hlt ⟨8, h8⟩).tile) :
    (representation code hcode hseed).represented Paper.GridLayout.slice X context.receiver =
      some t := by
  have hrole' := hrole
  obtain ⟨hw, hs, hodd, hframe⟩ := hrole'
  have hsideIdx : take.side = MacroSeedR5Lane.sideIdx (2 + context.side) := by rw [hs]; rfl
  change (R5StarConstruction.layout code hcode hseed 0 []).decode
    (Blocks.extract (ReprR5.blockScale code.tiles.length) X
      (Paper.GridLayout.slice.embed context.receiver)) = some t
  have hns : R5StarCbpTakeExclusion.NSTile context.claimTile :=
    (R5StarTakeClassification.receiver_excl hcode hseed context .claim).1
  apply CommitDecoder.CommitLayout.decode_commit _ (τ := context.claimTile)
    (d := 2 + context.side) (k := k)
  · rw [Blocks.extract_apply, R5StarRootOwnership.layout_center,
      ← R5StarReceiverCube.context_centre (hcode := hcode) (hseed := hseed) context]
    exact hclaim
  · rw [R5StarTakeDecode.layout_seedOf]
    change R5CommonSeedSourceDecoder.sourceSeedOf code hseed context.claimTile = none
    unfold R5CommonSeedSourceDecoder.sourceSeedOf
    rw [if_neg hns.ne_sourceCentre]
  · exact R5StarTakeDecode.claim_sideOf context
  · refine ⟨by rw [R5StarRootOwnership.layout_entryCount]; exact hk, ⟨take.tile, ?_, ?_⟩, ?_⟩
    · rw [Blocks.extract_apply, R5StarRootOwnership.layout_station,
        ← R5StarTakeAddress.take_position hcode hseed context take hodd hframe htake k hk hcol]
      exact htakeX
    · rw [R5StarConstruction.take_iff, ← hsideIdx]
      exact R5StarTakeDecode.take_tile_prime take hodd htake k
    · intro j hj
      obtain ⟨hlt, hb, hbp⟩ := site_bits context hEnc take hw hodd htake k hk hcol j hj
      have h8 := slot_eight_lt take.side take.odd _ (prefixColumn take _ hlt).row.bp hodd hb
      obtain ⟨hpos, hpass⟩ := passStation_facts context take hrole j hlt hb hbp h8
      refine ⟨_, ?_, hpass⟩
      rw [Blocks.extract_apply, R5StarRootOwnership.layout_station, ← hpos]
      exact hpassX j hj hlt h8
  · rw [R5StarTakeDecode.layout_entry]; exact hcand

/-! ## 5. The binding-set candidate site (station-index arithmetic) -/

/-- The SELECT site of tile index `j` in the LIVE record `p` on segment `s`. -/
def bindingSite (n p : Nat) (s : Fin 4) (j : Nat) : Nat := 4 * n * (p - 1) + n * s.val + j

theorem bindingSite_lt {n p : Nat} (hp : 1 ≤ p ∧ p ≤ n) (s : Fin 4) {j : Nat} (hj : j < n) :
    bindingSite n p s j < R5SelectSites.siteCount n := by
  unfold bindingSite R5SelectSites.siteCount
  have hs := s.isLt
  have hp1 : p - 1 + 1 ≤ n := by omega
  nlinarith

theorem bindingSite_mod {n p : Nat} (s : Fin 4) {j : Nat} (hj : j < n) :
    bindingSite n p s j % n = j := by
  unfold bindingSite
  rw [show 4 * n * (p - 1) + n * s.val + j = j + n * (4 * (p - 1) + s.val) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- **Binding-set candidate theorem**: every tile of the code is the positional
candidate, on every decoder side, of its site in the LIVE record `p`, segment `s`. -/
theorem cand_bindingSite {p : Nat} (hp : 1 ≤ p ∧ p ≤ code.tiles.length) (s : Fin 4)
    (d : Fin 4) (j : Fin code.tiles.length) :
    R5SelectSites.cand code code.tiles.length d (bindingSite code.tiles.length p s j.val) =
      some (Tile.Section4.Paper.SideEncoder.tileAt code j) := by
  unfold R5SelectSites.cand
  rw [if_pos (bindingSite_lt hp s j.isLt), bindingSite_mod s j.isLt,
    List.getElem?_eq_getElem j.isLt]
  rfl

/-- Every tile of the binding set of the LIVE record is a positional candidate of an
in-range site. -/
theorem exists_site_of_mem_bindingSet {p : Nat} (hp : 1 ≤ p ∧ p ≤ code.tiles.length)
    (s : Fin 4) (d : Fin 4) {t : TileType 2 (GluePort code.Label)}
    (ht : t ∈ bindingSet code hcode (CarriedWordSelection.recTile code p hp)
      (CarriedWordSelection.segDir s)) :
    ∃ j : Fin code.tiles.length,
      Tile.Section4.Paper.SideEncoder.tileAt code j = t ∧
      bindingSite code.tiles.length p s j.val < R5SelectSites.siteCount code.tiles.length ∧
      R5SelectSites.cand code code.tiles.length d (bindingSite code.tiles.length p s j.val) =
        some t := by
  have hmem := ((Tile.Section4.Paper.SideEncoder.mem_bindingSet code hcode _ _ t).mp ht).1
  obtain ⟨j, rfl⟩ := (Tile.Section4.Paper.SideEncoder.mem_tileFinset_iff code _).mp hmem
  exact ⟨j, rfl, bindingSite_lt hp s j.isLt, cand_bindingSite hp s d j⟩

#print axioms outputPath_split
#print axioms prefixColumn_exists
#print axioms prefixColumn
#print axioms prefixColumn_bp
#print axioms prefixStation
#print axioms slot_eight_lt
#print axioms site_bits
#print axioms passStation_facts
#print axioms take_decodes_exact
#print axioms bindingSite_lt
#print axioms cand_bindingSite
#print axioms exists_site_of_mem_bindingSet

end
end Tile.Section4.Round3.R5StarSelectPrefixStations
