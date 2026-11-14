/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarProspectiveWordCoupling
import Tile.Section4.Round3.R5StarTakeDecode
import Tile.Section4.Round3.R5StarReturnTake
import Tile.Section4.Round3.R5StarStationTake
import Tile.Section4.Round3.R5StarSenderCommit

/-! # The actual TAKE of a decoded sender is unique

M3 §7.3 ("the recorded positional TAKE fixes the chosen record"). In an Adm₀
certificate every registered even semantic TAKE station of the sender `x` of a
source selection `sel` IS the selection's TAKE occurrence `sel.take`:

* both stations descend from claims of `x`, hence the same receiver context
  (`claim_context_unique_any`): same SELECT word, side and frame;
* a semantic TAKE on the encoded row sits at the station bit of a site of the
  LIVE segment, `siteBit n W (4n(p-1) + n s + j)` with `j < n` (`render_take`);
* each TAKE has an exact decoder witness at `x` for the positional candidate of
  its site (`take_commit`), so both decode `alpha x`; the record index `j` is
  fixed by `recTile_injective`, hence the column;
* a TAKE sits at choice slot 8 of a read-zero row, whose local position does not
  depend on the written bit (`take_slot`, `slot_eight`); equal positions give equal
  occurrences (`occurrence_eq_of_position`).
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarSelectTakeUnique
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarOutgoingSource
open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Round3.PassDriverSelect (render_eq_rowF)
open Tile.Section4.Round3.R5TakePrimeRecognition (HselTakePrefix CanonicalTakePrefix)
noncomputable section
attribute [local irreducible] Inventory.stock Family.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- **A semantic TAKE station of an encoded even row sits at a LIVE site.** -/
theorem take_live_site (role : SelectStationRole) (hodd : role.odd = false)
    (htake : role.IsTake) (W p : Nat) (s : Fin 4)
    (hEnc : R5SelectPayload.Encodes code hcode W role.word.bits p s) :
    ∃ j, j < code.tiles.length ∧
      role.column.val = R5SelectSites.siteBit code.tiles.length W
        (4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j) := by
  obtain ⟨d, hd⟩ : ∃ d : Fin 4, MacroSeedR5Lane.sideIdx d = role.side :=
    (Finite.surjective_of_injective R5StarFirstDecodeChronology.sideIdx_injective) role.side
  obtain ⟨out, events, hc⟩ :=
    R5StarStationTake.station_canonical_take code hcode role hodd htake d hd.symm W p s hEnc
  have hlen0 : (role.word.bits.take role.column.val ++ [role.trace.row.b]).length =
      role.column.val + 1 := by
    rw [List.length_append, List.length_take, List.length_singleton,
      Nat.min_eq_left (Nat.le_of_lt role.column.isLt)]
  generalize role.word.bits.take role.column.val ++ [role.trace.row.b] = input at hc hlen0
  obtain ⟨dig, cb, probe, hfr, hw, -, ht⟩ := hc
  have hp : 1 ≤ p ∧ p ≤ code.tiles.length := hEnc.1
  set c := CarriedWordSelection.codeContent code hcode dig cb probe with hcdef
  have hwf := CarriedWordSelection.codeContent_wf code hcode dig cb probe
  have hn : c.n = code.tiles.length := rfl
  cases ht with
  | header input' out' events' tail =>
      rw [← render_eq_rowF] at tail
      obtain ⟨j, hj, hlen, -⟩ := R5StarSelectTake.render_take c hwf W hfr.1 hw (selInMarks (p, s))
        p (by rw [hn]; exact hp) s rfl rfl rfl input' out' events' tail
      rw [hn] at hj hlen
      have hpos : 0 < code.tiles.length := by omega
      set k := 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j with hk
      have hk1 : k / code.tiles.length = 4 * (p - 1) + s.val := by
        rw [hk, show 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j =
            j + code.tiles.length * (4 * (p - 1) + s.val) by ring,
          Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hj, zero_add]
      have hk2 : k / (4 * code.tiles.length) = p - 1 := by
        have hs := s.isLt
        rw [hk, show 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j =
            (code.tiles.length * s.val + j) + 4 * code.tiles.length * (p - 1) by ring,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by nlinarith), zero_add]
      refine ⟨j, hj, ?_⟩
      rw [List.length_cons, hlen] at hlen0
      unfold R5SelectSites.siteBit
      rw [hk1, hk2]
      have hsv := s.isLt
      nlinarith

/-- The site index of a live site determines its record ordinal. -/
theorem live_site_mod (n p : Nat) (s : Fin 4) (j : Nat) (hj : j < n) :
    (4 * n * (p - 1) + n * s.val + j) % n = j := by
  rw [show 4 * n * (p - 1) + n * s.val + j = j + n * (4 * (p - 1) + s.val) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- **The decoded record of a registered TAKE station of an encoded row.** Its
column is the live site of the record decoded at the sender. -/
theorem take_decoded_site (cert : LineageCertificate code hcode hseed G alpha)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole}
    {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (htake : r.IsTake) (hodd : r.odd = false) (p : Nat) (s : Fin 4)
    (hEnc : R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
      r.word.bits p s) :
    ∃ j, ∃ hj : j < code.tiles.length,
      r.column.val = R5SelectSites.siteBit code.tiles.length (ScaleR5.widths code.tiles.length).1
        (4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j) ∧
      alpha.1 r.word.sender = some (CarriedWordSelection.recTile code (j + 1) ⟨by omega, by omega⟩) := by
  obtain ⟨j, hj, hcolj⟩ := take_live_site r hodd htake _ p s hEnc
  obtain ⟨ctx, hw, -, -, k, hk, t, hcol, hcand, -, w, -⟩ :=
    R5StarSenderCommit.take_commit cert.ancestry hreg htake hodd hEnc
  have hkk : k = 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j :=
    (R5SelectSites.siteBit_strictMono _ _).injective (hcol.symm.trans hcolj)
  obtain ⟨hr, htr⟩ := R5StarSenderCommit.cand_eq_recTile (code := code) rfl (2 + ctx.side) hk hcand
  have hmod : k % code.tiles.length = j := by rw [hkk]; exact live_site_mod _ p s j hj
  have hrecv : ctx.receiver = r.word.sender := by
    calc ctx.receiver = ctx.selectWord.sender := rfl
      _ = r.word.sender := (congrArg WordVersion.sender hw).symm
  have hd := w.represented_eq
  rw [cert.decode_eq, hrecv, htr] at hd
  refine ⟨j, hj, hcolj, ?_⟩
  simpa only [CarriedWordSelection.recTile, Paper.SideEncoder.tileAt, hmod] using hd

/-- The local position of a semantic TAKE station: choice slot 8 of read zero. -/
theorem take_localPosition (r : SelectStationRole) (hodd : r.odd = false) (htake : r.IsTake) :
    r.station.localPosition = PassDriverSelect.pos 0 (-1) 0 := by
  have h8 := R5StarTakeDecode.take_slot r hodd htake
  obtain ⟨-, -, -, -, hb, -, -⟩ := R5TakePrimeRecognition.namedTake_names r.trace.row.s
    r.trace.row.t r.trace.row.b r.trace.row.bp htake.2
  have hget := R5StarReturnTake.slot_eight r.side r.odd r.trace.row.b r.trace.row.bp hodd hb
  have h : ((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp)[r.slot.val]? =
      some ((PassDriverSelect.pos 0 (-1) 0,
        R5NativeSelectClassifier.commitKind r.side false r.trace.row.bp,
        PassDriverSelect.Mode.choice) : PassDriverSelect.Slot) := by
    rw [h8]; exact hget
  rw [List.getElem?_eq_getElem r.slot.isLt] at h
  have h' := congrArg Prod.fst (Option.some.inj h)
  exact h'

/-- **TAKE uniqueness.** Every registered even semantic TAKE station of the
selection's sender is the selection's own TAKE occurrence. -/
theorem take_eq (cert : LineageCertificate code hcode hseed G alpha) {x : Position 2}
    {u : TileType 2 (GluePort code.Label)} (sel : R5StarSourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (htake : r.IsTake) (hodd : r.odd = false) (hsender : r.word.sender = x) :
    o = sel.take := by
  -- the same receiver context, hence the same word, side and frame
  obtain ⟨cdA, ctxA, idxA, -, hcdA, hwordA, hsideA, -, hframeA⟩ :=
    R5StarSourceAncestry.select_station_ancestor cert.ancestry o r c hreg
  obtain ⟨claimA, -, hclaimA⟩ :=
    R5StarSourceAncestry.claim_ancestor cert.ancestry cdA ctxA (.cd idxA) hcdA trivial
  obtain ⟨cdP, ctxP, idxP, -, hcdP, hwordP, hsideP, -, hframeP⟩ :=
    R5StarSourceAncestry.select_station_ancestor cert.ancestry sel.take sel.role sel.choice
      sel.take_reg
  obtain ⟨claimP, -, hclaimP⟩ :=
    R5StarSourceAncestry.claim_ancestor cert.ancestry cdP ctxP (.cd idxP) hcdP trivial
  have hsenderP : sel.role.word.sender = x := by
    rw [sel.word_eq]; exact sel.receiver_eq
  have hrA : ctxA.receiver = x := by
    calc ctxA.receiver = ctxA.selectWord.sender := rfl
      _ = r.word.sender := (congrArg WordVersion.sender hwordA).symm
      _ = x := hsender
  have hrP : ctxP.receiver = x := by
    calc ctxP.receiver = ctxP.selectWord.sender := rfl
      _ = sel.role.word.sender := (congrArg WordVersion.sender hwordP).symm
      _ = x := hsenderP
  have hctx : ctxA = ctxP :=
    R5StarProspectiveWordCoupling.claim_context_unique_any cert.ancestry hclaimA hclaimP
      (hrA.trans hrP.symm)
  subst hctx
  have hword : r.word = sel.role.word := hwordA.trans hwordP.symm
  have hside : r.side = sel.role.side := hsideA.trans hsideP.symm
  have hframe : r.frame = sel.role.frame := hframeA.trans hframeP.symm
  -- the encoded row
  have hEncP : R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
      sel.role.word.bits sel.p sel.s :=
    ⟨sel.hp, sel.dig, MacroSeedR5Word.seedCB code.tiles.length,
      MacroSeedR5Word.seedProbe code.tiles.length,
      R5StarSenderPrime.framed_seed sel.dig, R5StarSenderPrime.seedCB_widths code.tiles.length,
      sel.input⟩
  have hEncA : R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
      r.word.bits sel.p sel.s := by rw [hword]; exact hEncP
  obtain ⟨jA, hjA, hcolA, hdA⟩ := take_decoded_site cert hreg htake hodd sel.p sel.s hEncA
  obtain ⟨jP, hjP, hcolP, hdP⟩ :=
    take_decoded_site cert sel.take_reg sel.is_take sel.even sel.p sel.s hEncP
  rw [hsender] at hdA
  rw [hsenderP] at hdP
  have hrec := Option.some.inj (hdA.symm.trans hdP)
  have hj : jA = jP := by
    have := R5StarForeignIntakeCoupling.recTile_injective (hcode := hcode) (jA + 1) (jP + 1)
      _ _ hrec
    omega
  have hcol : r.column.val = sel.role.column.val := by rw [hcolA, hcolP, hj]
  -- equal station positions
  have hloc : r.station.localPosition = sel.role.station.localPosition := by
    rw [take_localPosition r hodd htake, take_localPosition sel.role sel.even sel.is_take]
  have hlen : r.word.bits.length = sel.role.word.bits.length := by rw [hword]
  have hpos : r.position = sel.role.position := by
    unfold SelectStationRole.position SelectStationRole.localPosition
    rw [hframe, hloc, hside, hodd, sel.even, hcol, hlen]
  have nA := (cert.ancestry.registration o).node_eq
  have nP := (cert.ancestry.registration sel.take).node_eq
  rw [hreg] at nA
  rw [sel.take_reg] at nP
  have pA := congrArg Prod.fst nA
  have pP := congrArg Prod.fst nP
  change r.position = _ at pA
  change sel.role.position = _ at pP
  exact R5StarContextUnique.occurrence_eq_of_position cert.history
    (pA.symm.trans (hpos.trans pP))

/-- The registered role and choice of any such TAKE are the selection's. -/
theorem take_role_eq (cert : LineageCertificate code hcode hseed G alpha) {x : Position 2}
    {u : TileType 2 (GluePort code.Label)} (sel : R5StarSourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (htake : r.IsTake) (hodd : r.odd = false) (hsender : r.word.sender = x) :
    r = sel.role ∧ c = sel.choice := by
  have ho := take_eq cert sel hreg htake hodd hsender
  subst ho
  rw [sel.take_reg] at hreg
  cases hreg
  exact ⟨rfl, rfl⟩

end
end Tile.Section4.Round3.R5StarSelectTakeUnique

#print axioms Tile.Section4.Round3.R5StarSelectTakeUnique.take_live_site
#print axioms Tile.Section4.Round3.R5StarSelectTakeUnique.take_decoded_site
#print axioms Tile.Section4.Round3.R5StarSelectTakeUnique.take_localPosition
#print axioms Tile.Section4.Round3.R5StarSelectTakeUnique.take_eq
#print axioms Tile.Section4.Round3.R5StarSelectTakeUnique.take_role_eq
