/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.Continuation
import Tile.Construction.Progress.DecodedTake
import Tile.Construction.Invariant.CleanRoot

/-!
# The source selection of a decoded neighbour (transport proof §2.4, Steps A–D)

Fix an Adm₀ certificate `cert` and a decoded nonseed block `x` with value `u`.  The delivery list
toward an undecoded neighbour of `x` continues `x`'s own SELECT after its actual TAKE.  This module
assembles, from checked pieces only, the record `SourceSelection cert x u`:

* Step A: the actual TAKE (`Tile.Construction.Progress.DecodedTake.decodedTake`);
* Step B: its SELECT input is the pristine row word `rowWord dig (seedCB n) (seedProbe n) p s`
  (the sender induction's `SrcEnc` at the CD source,
  `Tile.Construction.Transport.SenderPrime.inv_all` with the unconditional
  `Tile.Construction.Invariant.CleanRoot.chainFacts`), and the receiver context of the station
  (`Tile.Construction.Transport.SenderCommit.take_commit`);
* Step D: a live ALIGN exit extending the TAKE (`Tile.Construction.Select.Continuation.take_exit`),
  and the dispatch root `ρ` whose word is that exit's output; `ρ` is anchored and canonical, with
  LIVE `(p, s)`;
* the selected value: `u = recTile (ρ.chosen + 1)` (the TAKE's site `k` has `k % n = ρ.chosen`,
  `chosen_of_site`; the TAKE's own decoder witness decodes `x` to the positional candidate, which
  is `u` by `decode_eq`).

`sourceSelection` gives this record at every decoded nonseed block (the seed disjunct of
`decodedTake` is kept).
-/

set_option autoImplicit false

namespace Tile.Construction.Intake.SourceSelection

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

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
  choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef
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
  input : role.word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig
    (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
        (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length) p s
  exit : CbpExit role.word role.side role.odd 3
  exit_key : exit.key = .align
  exit_prefix : role.trace.writtenPrefix ++ [role.trace.row.bp] <+: exit.output
  root : Root
  root_word : root.word.bits = exit.output
  root_sender : root.word.sender = x
  root_side : root.side = role.side
  root_parity : root.parity = role.odd
  root_frame : root.frame = role.frame
  anchored : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed root
  canonical : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode root
  live : root.live = (p, s)
  chosen_lt : root.chosen.val < code.tiles.length
  value : ∃ h : 1 ≤ root.chosen.val + 1 ∧ root.chosen.val + 1 ≤ code.tiles.length,
    u = Tile.Construction.Select.CarriedWordSelection.recTile code (root.chosen.val + 1) h

/-- The TAKE writes `1`. -/
theorem take_bp (role : SelectStationRole) (htake : role.IsTake) : role.trace.row.bp = true := by
  have h := htake.2
  unfold Tile.Construction.Select.PrefixEffect.namedTakeB at h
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
          (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
              (Tile.Construction.Encoding.GridLayout.slice.embed x)
            (Tile.Construction.Model.Repr.centerOff code.tiles.length)) = some centerTile ∧
        (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf centerTile =
            some u) ∨
      Nonempty (SourceSelection cert x u) := by
  rcases Tile.Construction.Progress.DecodedTake.decodedTake cert hx with hseedDecode | hdt
  · exact Or.inl hseedDecode
  right
  obtain ⟨dt⟩ := hdt
  -- Step B: the pristine input, from the sender induction at the CD source
  have hinv := Tile.Construction.Transport.SenderPrime.inv_all
      (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed)
    cert.ancestry dt.cdSource
  rw [dt.cd_reg] at hinv
  obtain ⟨head, -, -, dig, p, s, hp, hEnc, hsel, -⟩ := hinv
  have hw : dt.role.word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)
      p s := by
    rw [dt.word_eq]; exact hsel
  have hEncSel : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      dt.role.word.bits p s := by
    rw [dt.word_eq]
    exact Tile.Construction.Prefix.q6Run_head_encodes code hcode _ dt.context.original.bits p s hEnc
  -- the receiver context of the station and the TAKE's site
  obtain ⟨ctx, hwc, hsc, hfc, k, hk, t, hcol, hcand, -, wt, -⟩ :=
    Tile.Construction.Transport.SenderCommit.take_commit cert.ancestry dt.take_reg dt.is_take
        dt.even hEncSel
  have hrecv : ctx.receiver = x := by
    have h1 : dt.role.word.sender = ctx.receiver := by rw [hwc]; rfl
    have h2 : dt.role.word.sender = dt.context.receiver := by rw [dt.word_eq]; rfl
    rw [← h1, h2, dt.receiver_eq]
  -- Step D: the live exit and its canonical output
  obtain ⟨exit, hkey, hpre⟩ := Tile.Construction.Select.Continuation.take_exit dt.role dt.is_take
      dt.even hEncSel
  have hfr := Tile.Construction.Seed.Input.seed_framed code hcode code.tiles.length
  have hfr' : Tile.Construction.Select.Select.Framed
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)) :=
    ⟨hfr.1, hfr.2.1, hfr.2.2⟩
  obtain ⟨j, hj, hout⟩ := Tile.Construction.Select.Output.select_exit_output code hcode exit dt.even
      dig _ _ p s
    hp hfr' hw
  have hjn : j < code.tiles.length := by
    have hlen : ((Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
        (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
        (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)).tab p s).length =
            code.tiles.length := by
      change (Tile.Construction.Select.CarriedWordSelection.codeTab code hcode p s).length = _
      rw [Tile.Construction.Select.CarriedWordSelection.codeTab_eq code hcode p hp s,
          List.length_ofFn]
    omega
  let root : Root :=
    { selected := .birth (cert.history.rank dt.take)
      word := { dt.role.word with version := dt.role.word.version + 1, bits := exit.output }
      side := dt.role.side
      parity := dt.role.odd
      frame := dt.role.frame
      frame_eq := dt.role.frame_eq
      content := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
        (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
            (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)
      live := (p, s)
      chosen := ⟨j, hjn⟩
      firstLive := hp.1
      lastLive := hp.2
      framed := hfr'
      wellFormed := Tile.Construction.Select.CarriedWordSelection.codeContent_wf code hcode dig _ _
      word_eq := hout }
  have hcanon := Tile.Construction.Select.Output.canonicalRoot_of_output code hcode root exit
      dt.even dig p s hp
    hw rfl
  -- the chosen record is the TAKE's site record
  have hbitTake : exit.output[dt.role.column.val]? = some true := by
    obtain ⟨tl, htl⟩ := hpre
    rw [← htl,
        List.getElem?_append_left (by simp [Tile.Construction.Select.Trace.writtenPrefix_length]),
      List.getElem?_append_right (by rw [Tile.Construction.Select.Trace.writtenPrefix_length]),
      Tile.Construction.Select.Trace.writtenPrefix_length, Nat.sub_self, take_bp dt.role dt.is_take]
    rfl
  have htie : k % code.tiles.length = j := by
    apply Tile.Construction.Transport.SenderPrime.chosen_of_site dig p s j k hk
    rw [← hout, ← hcol]
    exact hbitTake
  -- the decoded value is the positional candidate of the TAKE site
  obtain ⟨hr, ht⟩ := Tile.Construction.Transport.SenderCommit.cand_eq_recTile rfl (2 + ctx.side) hk
      hcand
  have htu : t = u := by
    have h1 := wt.decode
    rw [hrecv] at h1
    have h2 := Tile.Construction.Progress.DecodedTake.layout_decode cert hx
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
        ⟨0, by simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves]⟩⟩
    exact ⟨ctx, before, hwc, hsc, dt.even, hfc, rfl, rfl, rfl, rfl, rfl⟩
  · show ∃ h : 1 ≤ j + 1 ∧ j + 1 ≤ code.tiles.length, u =
      Tile.Construction.Select.CarriedWordSelection.recTile code (j + 1) h
    rw [← htie, ← htu]
    exact ⟨hr, ht⟩

end

#print axioms take_bp
#print axioms SourceSelection
#print axioms sourceSelection

end Tile.Construction.Intake.SourceSelection
