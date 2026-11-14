/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarSelectContinuation
import Tile.Section4.Round3.R5StarDecodedTake
import Tile.Section4.Round3.R5StarCleanRoot

/-!
# The source selection of a decoded neighbour (transport proof §2.4, Steps A–D)

Fix an Adm₀ certificate `cert` and a decoded nonseed block `x` with value `u`.  The delivery list
toward an undecoded neighbour of `x` continues `x`'s own SELECT after its actual TAKE.  This module
assembles, from checked pieces only, the record `SourceSelection cert x u`:

* Step A: the actual TAKE (`R5StarDecodedTake.decodedTake`);
* Step B: its SELECT input is the pristine row word `rowWord dig (seedCB n) (seedProbe n) p s`
  (the sender induction's `SrcEnc` at the CD source, `R5StarSenderPrime.inv_all` with the
  unconditional `R5StarCleanRoot.chainFacts`), and the receiver context of the station
  (`R5StarSenderCommit.take_commit`);
* Step D: a live ALIGN exit extending the TAKE (`R5StarSelectContinuation.take_exit`), and the
  dispatch root `ρ` whose word is that exit's output; `ρ` is anchored and canonical, with LIVE
  `(p, s)`;
* the selected value: `u = recTile (ρ.chosen + 1)` (the TAKE's site `k` has `k % n = ρ.chosen`,
  `chosen_of_site`; the TAKE's own decoder witness decodes `x` to the positional candidate, which
  is `u` by `decode_eq`).

`sourceSelection` gives this record at every decoded nonseed block (the seed disjunct of
`decodedTake` is kept).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarSourceSelection

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0
open R5StarOutgoingSource.Dispatch (CbpExit Root)

noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **`SourceSelection cert x u`** (transport proof §2.4): the actual TAKE of `x`, its receiver
context and pristine input row, the live ALIGN exit extending it, and the anchored canonical
dispatch root whose chosen record is the decoded value `u`. -/
structure SourceSelection {G : (simulator code hcode hseed).State}
    {alpha : (code.system hcode).State}
    (cert : LineageCertificate code hcode hseed G alpha) (x : Position 2)
    (u : TileType 2 (GluePort code.Label)) where
  take : cert.history.NonseedOccurrence
  role : SelectStationRole
  choice : Option R5StarOutgoingSource.EntryRef
  take_reg : (cert.ancestry.registration take).source = .selectStation role choice
  is_take : role.IsTake
  even : role.odd = false
  context : ReceiverContext code
  word_eq : role.word = context.selectWord
  side_eq : role.side = context.selectSide
  frame_eq : role.frame = context.selectFrame hcode hseed
  receiver_eq : context.receiver = x
  dig : Bool × Bool
  p : ℕ
  s : Fin 4
  hp : 1 ≤ p ∧ p ≤ code.tiles.length
  input : role.word.bits = R5SelectPayload.rowWord code hcode dig
    (MacroSeedR5Word.seedCB code.tiles.length) (MacroSeedR5Word.seedProbe code.tiles.length) p s
  exit : CbpExit role.word role.side role.odd 3
  exit_key : exit.key = .align
  exit_prefix : role.trace.writtenPrefix ++ [role.trace.row.bp] <+: exit.output
  root : Root
  root_word : root.word.bits = exit.output
  root_sender : root.word.sender = x
  root_side : root.side = role.side
  root_parity : root.parity = role.odd
  root_frame : root.frame = role.frame
  anchored : R5StarDispatchAnchor.AnchoredRoot code hcode hseed root
  canonical : R5StarDispatchAnchor.CanonicalRoot code hcode root
  live : root.live = (p, s)
  chosen_lt : root.chosen.val < code.tiles.length
  value : ∃ h : 1 ≤ root.chosen.val + 1 ∧ root.chosen.val + 1 ≤ code.tiles.length,
    u = CarriedWordSelection.recTile code (root.chosen.val + 1) h

/-- The TAKE writes `1`. -/
theorem take_bp (role : SelectStationRole) (htake : role.IsTake) : role.trace.row.bp = true := by
  have h := htake.2
  unfold SelectPrefixEffect.namedTakeB at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2

/-- **Steps A–D.** Every decoded nonseed block of an Adm₀ certificate has a source selection;
otherwise it decodes by the native seed centre. -/
theorem sourceSelection {G : (simulator code hcode hseed).State}
    {alpha : (code.system hcode).State}
    (cert : LineageCertificate code hcode hseed G alpha) {x : Position 2}
    {u : TileType 2 (GluePort code.Label)} (hx : alpha.1 x = some u) :
    (∃ centerTile,
        (simulator code hcode hseed).seed
          (Blocks.cellOf (ReprR5.blockScale code.tiles.length) (Paper.GridLayout.slice.embed x)
            (ReprR5.centerOff code.tiles.length)) = some centerTile ∧
        (R5StarConstruction.layout code hcode hseed 0 []).seedOf centerTile = some u) ∨
      Nonempty (SourceSelection cert x u) := by
  rcases R5StarDecodedTake.decodedTake cert hx with hseedDecode | hdt
  · exact Or.inl hseedDecode
  right
  obtain ⟨dt⟩ := hdt
  -- Step B: the pristine input, from the sender induction at the CD source
  have hinv := R5StarSenderPrime.inv_all (R5StarCleanRoot.chainFacts code hcode hseed)
    cert.ancestry dt.cdSource
  rw [dt.cd_reg] at hinv
  obtain ⟨head, -, -, dig, p, s, hp, hEnc, hsel, -⟩ := hinv
  have hw : dt.role.word.bits = R5SelectPayload.rowWord code hcode dig
      (MacroSeedR5Word.seedCB code.tiles.length) (MacroSeedR5Word.seedProbe code.tiles.length)
      p s := by
    rw [dt.word_eq]; exact hsel
  have hEncSel : R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
      dt.role.word.bits p s := by
    rw [dt.word_eq]
    exact q6Run_head_encodes code hcode _ dt.context.original.bits p s hEnc
  -- the receiver context of the station and the TAKE's site
  obtain ⟨ctx, hwc, hsc, hfc, k, hk, t, hcol, hcand, -, wt, -⟩ :=
    R5StarSenderCommit.take_commit cert.ancestry dt.take_reg dt.is_take dt.even hEncSel
  have hrecv : ctx.receiver = x := by
    have h1 : dt.role.word.sender = ctx.receiver := by rw [hwc]; rfl
    have h2 : dt.role.word.sender = dt.context.receiver := by rw [dt.word_eq]; rfl
    rw [← h1, h2, dt.receiver_eq]
  -- Step D: the live exit and its canonical output
  obtain ⟨exit, hkey, hpre⟩ := R5StarSelectContinuation.take_exit dt.role dt.is_take dt.even hEncSel
  have hfr := R5SeedInput.seed_framed code hcode code.tiles.length
  have hfr' : PassDriverSelect.Framed (CarriedWordSelection.codeContent code hcode dig
      (MacroSeedR5Word.seedCB code.tiles.length) (MacroSeedR5Word.seedProbe code.tiles.length)) :=
    ⟨hfr.1, hfr.2.1, hfr.2.2⟩
  obtain ⟨j, hj, hout⟩ := R5StarSelectOutput.select_exit_output code hcode exit dt.even dig _ _ p s
    hp hfr' hw
  have hjn : j < code.tiles.length := by
    have hlen : ((CarriedWordSelection.codeContent code hcode dig
        (MacroSeedR5Word.seedCB code.tiles.length)
        (MacroSeedR5Word.seedProbe code.tiles.length)).tab p s).length = code.tiles.length := by
      change (CarriedWordSelection.codeTab code hcode p s).length = _
      rw [CarriedWordSelection.codeTab_eq code hcode p hp s, List.length_ofFn]
    omega
  let root : Root :=
    { selected := .birth (cert.history.rank dt.take)
      word := { dt.role.word with version := dt.role.word.version + 1, bits := exit.output }
      side := dt.role.side
      parity := dt.role.odd
      frame := dt.role.frame
      frame_eq := dt.role.frame_eq
      content := CarriedWordSelection.codeContent code hcode dig
        (MacroSeedR5Word.seedCB code.tiles.length) (MacroSeedR5Word.seedProbe code.tiles.length)
      live := (p, s)
      chosen := ⟨j, hjn⟩
      firstLive := hp.1
      lastLive := hp.2
      framed := hfr'
      wellFormed := CarriedWordSelection.codeContent_wf code hcode dig _ _
      word_eq := hout }
  have hcanon := R5StarSelectOutput.canonicalRoot_of_output code hcode root exit dt.even dig p s hp
    hw rfl
  -- the chosen record is the TAKE's site record
  have hbitTake : exit.output[dt.role.column.val]? = some true := by
    obtain ⟨tl, htl⟩ := hpre
    rw [← htl, List.getElem?_append_left (by simp [R5StarSelectTrace.writtenPrefix_length]),
      List.getElem?_append_right (by rw [R5StarSelectTrace.writtenPrefix_length]),
      R5StarSelectTrace.writtenPrefix_length, Nat.sub_self, take_bp dt.role dt.is_take]
    rfl
  have htie : k % code.tiles.length = j := by
    apply R5StarSenderPrime.chosen_of_site dig p s j k hk
    rw [← hout, ← hcol]
    exact hbitTake
  -- the decoded value is the positional candidate of the TAKE site
  obtain ⟨hr, ht⟩ := R5StarSenderCommit.cand_eq_recTile rfl (2 + ctx.side) hk hcand
  have htu : t = u := by
    have h1 := wt.decode
    rw [hrecv] at h1
    have h2 := R5StarDecodedTake.layout_decode cert hx
    rw [h1] at h2
    exact Option.some.inj h2
  refine ⟨⟨dt.take, dt.role, dt.choice, dt.take_reg, dt.is_take, dt.even, ctx, hwc, hsc, hfc,
    hrecv, dig, p, s, hp, hw, exit, hkey, hpre, root, rfl, ?_, rfl, rfl, rfl, ?_, hcanon.1, rfl,
    hjn, ?_⟩⟩
  · show dt.role.word.sender = x
    have h1 : dt.role.word.sender = ctx.receiver := by rw [hwc]; rfl
    rw [h1, hrecv]
  · let before : SelectReturnRole :=
      ⟨dt.role.word, dt.role.side, dt.role.odd, dt.role.frame, dt.role.frame_eq, exit, true,
        ⟨0, by simp [R5StarOutgoingSource.Dispatch.CbpExit.extraMoves]⟩⟩
    exact ⟨ctx, before, hwc, hsc, dt.even, hfc, rfl, rfl, rfl, rfl, rfl⟩
  · show ∃ h : 1 ≤ j + 1 ∧ j + 1 ≤ code.tiles.length, u = CarriedWordSelection.recTile code (j + 1) h
    rw [← htie, ← htu]
    exact ⟨hr, ht⟩

end

#print axioms take_bp
#print axioms SourceSelection
#print axioms sourceSelection

end Tile.Section4.Round3.R5StarSourceSelection
