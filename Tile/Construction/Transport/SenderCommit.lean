/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Take.Sites
import Tile.Construction.Return.Take
import Tile.Construction.Transport.WitnessTransport

/-!
# The sender's Commit from its actual SELECT TAKE, with raw-ancestor provenance

`docs/r5-transport-proof.md` §4.3 (CommitAssembly) and §4.2 (i).  At a registered semantic TAKE
station of an authenticated history (finite or omega), whose SELECT word encodes a row `(p, s)`,
the receiver block holds an exact prime witness (`ExactDecoderWitness.commit`) in the final
assembly: the context's own claim at the centre, the TAKE at the positional station of its site
`k`, and the earlier advertised PASS stores at the stations `j < k`.  Every cell is placed by a raw
ancestor of the TAKE (`Backed`), so the witness moves to any producible state in which those
ancestors are present (`Tile.Construction.Transport.WitnessTransport`).

* `Backed raw o w`: every cell of `w` is a seed cell or is placed by a raw ancestor of `o`;
* `take_commit`: the witness at a registered TAKE station, target the positional candidate of its
  site `k` (`cand`), backed by ancestors of the TAKE;
* `return_station_anc`, `return_take_anc`:
  `Tile.Construction.Return.Take.return_station`/`return_take` with the ancestor relation and the
  whole word kept (the proofs already walk raw ancestors);
* `cand_eq_recTile`: the positional candidate of site `k` is the record `k % n + 1`.

The finite-history versions without provenance are `Tile.Construction.Take.Decode.centre_present`,
`pass_present`, `noTakeBeforeDecode_of`; this module generalizes them and does not use them.
-/

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Encoding.SideEncoder (bindingSet)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry
open Tile.Construction.Prefix.DecoderWitness
  Tile.Construction.Transport.WitnessTransport
open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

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
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-! ## 1. Provenance of witness cells -/

/-- **Backed cells**: every cell of the witness is a native seed cell or is placed by a raw
ancestor of `o` (reflexive: `o` itself may be a cell). -/
def Backed (raw : RawSkeleton history) (o : history.NonseedOccurrence) {block : Position 2}
    {target : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed finish block target) : Prop :=
  ∀ cell ∈ w.cells,
    (simulator code hcode hseed).seed (cellPos block cell) ≠ none ∨
    ∃ a : history.NonseedOccurrence,
      (history.placement a).position = cellPos block cell ∧ Anc raw a o

/-- A proper ancestor is strictly earlier. -/
theorem rank_lt_of_anc_ne {a b : history.NonseedOccurrence} (h : Anc raw a b) (hne : a ≠ b) :
    history.rank a < history.rank b := by
  rcases h.cases_tail with heq | ⟨c, hac, hcb⟩
  · exact absurd heq.symm hne
  · exact lt_of_le_of_lt (anc_rank_le hac) (parentOf_rank_lt hcb)

/-! ## 2. The positional candidate -/

/-- The positional candidate of site `k` is the record `k % n + 1`. -/
theorem cand_eq_recTile {n : Nat} (hn : n = code.tiles.length) (d : Fin 4) {k : Nat}
    (hk : k < Tile.Construction.Select.Sites.siteCount n) {t : TileType 2 (GluePort code.Label)}
    (h : Tile.Construction.Select.Sites.cand code n d k = some t) :
    ∃ hr : 1 ≤ k % n + 1 ∧ k % n + 1 ≤ code.tiles.length,
      t = Tile.Construction.Select.CarriedWordSelection.recTile code (k % n + 1) hr := by
  subst hn
  have hn0 : 0 < code.tiles.length := by
    rcases Nat.eq_zero_or_pos code.tiles.length with h0 | h0
    · rw [h0] at hk; simp [Tile.Construction.Select.Sites.siteCount] at hk
    · exact h0
  have hmod : k % code.tiles.length < code.tiles.length := Nat.mod_lt _ hn0
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  unfold Tile.Construction.Select.Sites.cand at h
  rw [if_pos hk, List.getElem?_eq_getElem hmod] at h
  simp only [Option.map_some, Option.some.injEq] at h
  rw [← h]
  unfold Tile.Construction.Select.CarriedWordSelection.recTile
      Tile.Construction.Encoding.SideEncoder.tileAt
  simp only [Nat.add_sub_cancel]

/-! ## 3. The Commit at a registered TAKE station -/

/-- **CommitAssembly.** A registered semantic TAKE station whose word encodes the row `(p, s)`
gives an exact prime witness in the final assembly at its receiver's block, with target the
positional candidate of the TAKE's site `k`, every cell placed by a raw ancestor of the TAKE. -/
theorem take_commit (ancestry : AuthenticatedAncestry raw) {take : history.NonseedOccurrence}
    {role : SelectStationRole}
        {choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    (hreg : (ancestry.registration take).source = .selectStation role choice) (htake : role.IsTake)
    (hodd : role.odd = false) {p : Nat} {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      role.word.bits p s) :
    ∃ context : ReceiverContext code,
      role.word = context.selectWord ∧ role.side = context.selectSide ∧
      role.frame = context.selectFrame hcode hseed ∧
      ∃ (k : Nat) (_hk : k < Tile.Construction.Select.Sites.siteCount code.tiles.length)
        (t : TileType 2 (GluePort code.Label)),
        role.column.val =
          Tile.Construction.Select.Sites.siteBit code.tiles.length
              (Tile.Construction.Model.Scale.widths code.tiles.length).1 k ∧
        Tile.Construction.Select.Sites.cand code code.tiles.length (2 + context.side) k = some t ∧
        t ∈ bindingSet code hcode (Tile.Construction.Select.CarriedWordSelection.recTile code p
            hEnc.1)
          (Tile.Construction.Select.CarriedWordSelection.segDir s) ∧
        ∃ w : ExactDecoderWitness code hcode hseed finish context.receiver t,
            Backed raw take w := by
  classical
  obtain ⟨src, context, index, hancs, hsrc, hw, hs, -, hframe⟩ :=
    select_station_ancestor ancestry take role choice hreg
  have hsideIdx : role.side = Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side) := by
      rw [hs]; rfl
  obtain ⟨k, hk, hcol, t, hcand, hmem⟩ :=
    Tile.Construction.Invariant.StationTake.station_take_candidate code hcode role hodd htake
        (2 + context.side) hsideIdx
      _ p s hEnc (2 + context.side)
  refine ⟨context, hw, hs, hframe, k, hk, t, hcol, hcand, hmem, ?_⟩
  -- the SELECT word reads `0` at every advertised site bit
  have hz : Tile.Construction.Invariant.FirstDecodeChronology.SiteBitsZero context := by
    have hE := hEnc
    rw [hw] at hE
    intro j hj hlt
    exact Tile.Construction.Take.Auth.encodes_site_zero code hcode hE j hj hlt
  have hlenw : role.word.bits.length = Tile.Construction.Model.Scale.wordLengthR5
      code.tiles.length := by
    rw [hw]; exact Tile.Construction.Invariant.FirstDecodeChronology.selectWord_length context
  have hm : role.column.val < Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length := by
    rw [← hlenw]; exact role.column.isLt
  -- the centre: the context's own claim, a raw ancestor of the TAKE
  obtain ⟨canc, hcanc, hcreg⟩ := claim_ancestor ancestry src context (.cd index) hsrc trivial
  have hnc := (ancestry.registration canc).node_eq
  rw [hcreg] at hnc
  have hcpos : context.centre hcode hseed = (history.placement canc).position :=
    congrArg Prod.fst hnc
  have hctile : context.claimTile = (history.placement canc).tile := congrArg Prod.snd hnc
  have hcentre : Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) finish.1
      (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center =
          some context.claimTile := by
    rw [Blocks.extract_apply, Tile.Construction.Invariant.RootOwnership.layout_center,
      ← Tile.Construction.Intake.ReceiverCube.context_centre (hcode := hcode) (hseed := hseed)
          context, hcpos, hctile]
    exact history.nodeAtFinal canc
  have hnonseed : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf
      context.claimTile =
      none := by
    rw [Tile.Construction.Take.Decode.layout_seedOf, hctile]
    exact Tile.Construction.Take.Classification.noSeedCentreBirth code hcode hseed ancestry canc
  -- the TAKE at the positional station of site `k`
  have hbound : k < (Tile.Construction.Platform.Construction.layout code hcode hseed 0
      []).entryCount
      (2 + context.side) := by
    rw [Tile.Construction.Invariant.RootOwnership.layout_entryCount]; exact hk
  have htakePos := Tile.Construction.Take.Address.take_position hcode hseed context role hodd hframe
      htake k hk
    hcol
  have hnode := (ancestry.registration take).node_eq
  rw [hreg] at hnode
  have htpos : role.position = (history.placement take).position := congrArg Prod.fst hnode
  have httile : role.tile = (history.placement take).tile := congrArg Prod.snd hnode
  have htakePresent : Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      finish.1
      (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
      ((Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).station
          (2 + context.side) k) =
        some role.tile := by
    rw [Blocks.extract_apply, Tile.Construction.Invariant.RootOwnership.layout_station, ← htakePos,
        htpos, httile]
    exact history.nodeAtFinal take
  have htakeClass : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).IsTake
      (2 + context.side) k
      role.tile := by
    rw [Tile.Construction.Platform.Construction.take_iff, ← hsideIdx]
    exact Tile.Construction.Take.Decode.take_tile_prime role hodd htake k
  -- the PASS stations `j < k`: the slot-8 ancestors of the earlier site columns
  have hpass : ∀ j : Fin k, ∃ (τ : TileType 3 (GluePort String)) (a : history.NonseedOccurrence),
      Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) finish.1
          (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
          ((Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).station
              (2 + context.side) j.val) =
            some τ ∧
        (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).IsPass
            (2 + context.side) j.val τ ∧
        (history.placement a).position = cellPos context.receiver
          ((Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).station
              (2 + context.side) j.val) ∧
        Anc raw a take := by
    intro j
    have hjk := Tile.Construction.Select.Sites.siteBit_strictMono code.tiles.length
      (Tile.Construction.Model.Scale.widths code.tiles.length).1 j.isLt
    obtain ⟨a1, r1, c1, hanc1, hreg1, hcol1, hlast1, hw1, hs1, ho1, hf1, hpre1⟩ :=
      Tile.Construction.Select.Trace.column_ancestor_trace ancestry take role choice hreg _
        (by rw [hcol]; exact hjk)
    have hzj := hz j.val (lt_trans j.isLt hk)
      (by rw [Tile.Construction.Invariant.FirstDecodeChronology.selectWord_length]; omega)
    have hb1 : r1.trace.row.b = false := by
      have := Tile.Construction.Invariant.FirstDecodeChronology.station_read (role := r1)
          (w := context.selectWord.bits) _
        (congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits (hw1.trans hw)) hcol1
      rw [List.getElem?_eq_getElem
          (by rw [Tile.Construction.Invariant.FirstDecodeChronology.selectWord_length]; omega),
        hzj] at this
      exact (Option.some.inj this).symm
    have hodd1 : r1.odd = false := ho1.trans hodd
    have hlen8 : 8 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData r1.side r1.odd).slots
        r1.trace.row.b
        r1.trace.row.bp).length := by
      have key : ∀ (o b : Bool), o = false → b = false →
          8 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData r1.side o).slots b
              r1.trace.row.bp).length := by
        intro o b ho hb
        subst ho; subst hb
        exact (List.getElem?_eq_some_iff.mp
          (Tile.Construction.Native.SelectClassifier.even_commit_getElem r1.side r1.trace.row.bp)).1
      exact key _ _ hodd1 hb1
    obtain ⟨a2, r2, c2, hanc2, hreg2, hcol2, hslot2, hw2, hs2, ho2, hf2, -, hrow2⟩ :=
      Tile.Construction.Select.Trace.slot_ancestor_trace ancestry a1 r1 c1 hreg1 8 (by omega)
    have hb2 : r2.trace.row.b = false := by
      have := Tile.Construction.Invariant.FirstDecodeChronology.station_read (role := r2)
          (w := context.selectWord.bits) _
        (congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits
            (hw2.trans (hw1.trans hw)))
        (hcol2.trans hcol1)
      rw [List.getElem?_eq_getElem
          (by rw [Tile.Construction.Invariant.FirstDecodeChronology.selectWord_length]; omega),
        hzj] at this
      exact (Option.some.inj this).symm
    have hodd2 : r2.odd = false := ho2.trans hodd1
    have hloc2 := Tile.Construction.Invariant.StationCell.commit_slot_eight r2 hodd2 hb2 hslot2
    have hm2 : r2.column.val < Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length := by
      rw [hcol2, hcol1]; omega
    have hbp2 : r2.trace.row.bp = false := by
      have hwr := Tile.Construction.Select.Trace.written_of_column_ancestor hpre1
      rw [hcol1, Tile.Construction.Take.Sites.takeSitesPassed code hcode role hodd htake p s hEnc
          j.val
        (by rw [hcol]; exact hjk)] at hwr
      rw [hrow2 hodd1 hb1 (le_refl 8)]
      exact (Option.some.inj hwr).symm
    have hpos2 := Tile.Construction.Invariant.StationCell.commit_position hcode hseed context r2
      (hf2.trans (hf1.trans hframe)) hloc2 hm2
    rw [hcol2, hcol1] at hpos2
    have hnode2 := (ancestry.registration a2).node_eq
    rw [hreg2] at hnode2
    have hp2 : r2.position = (history.placement a2).position := congrArg Prod.fst hnode2
    have ht2 : r2.tile = (history.placement a2).tile := congrArg Prod.snd hnode2
    refine ⟨r2.tile, a2, ?_, ?_, ?_, hanc2.trans hanc1⟩
    · rw [Blocks.extract_apply, Tile.Construction.Invariant.RootOwnership.layout_station]
      change finish.1 (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
        (Tile.Construction.Model.Repr.blockOff code.tiles.length
          (Tile.Construction.Select.Sites.rotQn (2 + context.side : Fin 4)
            (Tile.Construction.Invariant.StationCell.commitCell code.tiles.length
              (Tile.Construction.Select.Sites.siteBit code.tiles.length
                  (Tile.Construction.Model.Scale.widths code.tiles.length).1
                j.val))))) = _
      rw [← hpos2, hp2, ht2]
      exact history.nodeAtFinal a2
    · rw [Tile.Construction.Platform.Construction.pass_iff]
      have hs2' : r2.side = Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side) :=
        hs2.trans (hs1.trans hsideIdx)
      rw [← hs2']
      exact Tile.Construction.Take.Decode.pass_tile r2 hodd2 hb2 hslot2 hbp2
    · rw [Tile.Construction.Invariant.RootOwnership.layout_station]
      change (history.placement a2).position = Blocks.cellOf
          (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
        (Tile.Construction.Model.Repr.blockOff code.tiles.length
          (Tile.Construction.Select.Sites.rotQn (2 + context.side : Fin 4)
            (Tile.Construction.Invariant.StationCell.commitCell code.tiles.length
              (Tile.Construction.Select.Sites.siteBit code.tiles.length
                  (Tile.Construction.Model.Scale.widths code.tiles.length).1
                j.val))))
      rw [← hpos2, hp2]
  have hentry : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).entry
      (2 + context.side) k
      (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) finish.1
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)) = some t := by
    rw [Tile.Construction.Take.Decode.layout_entry]; exact hcand
  refine ⟨.commit context.claimTile hcentre hnonseed (2 + context.side) k
    (Tile.Construction.Take.Decode.claim_sideOf context) hbound role.tile htakePresent htakeClass
    (fun j => Classical.choose (hpass j))
    (fun j => (Classical.choose_spec (Classical.choose_spec (hpass j))).1)
    (fun j => (Classical.choose_spec (Classical.choose_spec (hpass j))).2.1) hentry, ?_⟩
  intro cell hcell
  right
  simp only [ExactDecoderWitness.cells, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    at hcell
  rcases hcell with rfl | ⟨j, hj, rfl⟩
  · refine ⟨canc, ?_, hcanc.trans hancs⟩
    rw [← hcpos, Tile.Construction.Invariant.RootOwnership.layout_center]
    exact Tile.Construction.Intake.ReceiverCube.context_centre (hcode := hcode) (hseed := hseed)
        context
  · rcases Nat.lt_or_ge j k with hjk | hjk
    · exact ⟨Classical.choose (Classical.choose_spec (hpass ⟨j, hjk⟩)),
        (Classical.choose_spec (Classical.choose_spec (hpass ⟨j, hjk⟩))).2.2.1,
        (Classical.choose_spec (Classical.choose_spec (hpass ⟨j, hjk⟩))).2.2.2⟩
    · have hjk' : j = k := by omega
      subst hjk'
      refine ⟨take, ?_, Relation.ReflTransGen.refl⟩
      rw [← htpos, htakePos, Tile.Construction.Invariant.RootOwnership.layout_station]

/-! ## 4. The TAKE of a registered SELECT return, as a raw ancestor -/

/-- `Tile.Construction.Return.Take.return_station` with the ancestor relation. -/
theorem return_station_anc (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectReturnRole)
      (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectReturn role choice →
      ∃ (fin : history.NonseedOccurrence) (r : SelectStationRole)
        (c : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        Anc raw fin child ∧
        (ancestry.registration fin).source = .selectStation r c ∧
        r.word = role.word ∧ r.side = role.side ∧ r.odd = role.odd ∧
        r.column.val = role.exit.column.val ∧
        r.trace.writtenPrefix = role.exit.trace.writtenPrefix := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent child := href
    have hlt := parentOf_rank_lt hpc
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | selectReset before _ _ edge =>
        obtain ⟨hw, hs, ho, -, hcol, -, -, hwp, -⟩ := edge
        exact ⟨parent, before, _, Relation.ReflTransGen.single hpc, hps, hw, hs, ho, hcol, hwp⟩
    | selectReturn before _ _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, -, hcol, -, -, -, hwp, -⟩ := edge
        obtain ⟨fin, r, c, hanc, hreg, hw', hs', ho', hcol', hwp'⟩ :=
          ih _ hlt parent rfl before choice hps
        exact ⟨fin, r, c, hanc.tail hpc, hreg, hw'.trans hw, hs'.trans hs, ho'.trans ho,
          hcol'.trans hcol, hwp'.trans hwp⟩

/-- **`Tile.Construction.Return.Take.return_take` with the ancestor relation and the whole word**: a
registered SELECT return with an encoded even word has an actual semantic TAKE station of the
same word among its raw ancestors. -/
theorem return_take_anc (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (role : SelectReturnRole)
    (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hsrc : (ancestry.registration child).source = .selectReturn role choice)
    (hodd : role.odd = false) (W p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W role.word.bits p s) :
    ∃ (a : history.NonseedOccurrence) (sr : SelectStationRole)
      (c : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      Anc raw a child ∧ (ancestry.registration a).source = .selectStation sr c ∧ sr.IsTake ∧
        sr.word = role.word ∧ sr.odd = false ∧
        role.exit.output[sr.column.val]? = some true := by
  set D := Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd with hDdef
  have hD : D = Tile.Construction.Family.Select.evenData role.side :=
      Tile.Construction.Return.Take.cbpData_even hodd
  have hW : D.WF := by rw [hD]; exact Tile.Construction.Select.ExitTake.evenData_wf role.side
  set v := role.word.bits
  set L := role.exit.column.val
  set ex := role.exit.trace
  -- the exit's own option path and its named TAKE column
  obtain ⟨events, hev⟩ := Tile.Construction.Select.PrefixEffect.effectPath_of_outputPath namedTakeB
      ex.path
  have hL : L + 1 = v.length := role.exit.final
  have hbL : v[L]? = some ex.row.b := by
    rw [ex.read_eq]; exact List.getElem?_eq_getElem role.exit.column.isLt
  obtain ⟨c, hc⟩ : ∃ c : Nat, events[c]? = some true := by
    have hev' := hev
    rw [← hDdef, hD] at hev'
    have hr := ex.row_mem
    change ex.row ∈ D.rows at hr
    rw [hD] at hr
    have hlive := role.exit.live
    change D.keyOf ex.row.t = _ at hlive
    rw [hD] at hlive
    refine Tile.Construction.Select.ExitTake.exit_took code hcode role.side W v p s hEnc L hL _
        events
      ex.state hev' ex.row hr ex.source_eq hbL ?_
    rw [hlive]
    cases role.exit.key <;> decide
  have hclen : c < L := by
    have h1 := (List.getElem?_eq_some_iff.mp hc).1
    have h2 := hev.lengths.2
    rw [List.length_take, Nat.min_eq_left (by omega)] at h2
    omega
  -- split the exit path at column c
  have hsplit : v.take L = v.take c ++ (v.drop c).take (L - c) := by
    calc v.take L = v.take (c + (L - c)) := by rw [Nat.add_sub_cancel' (Nat.le_of_lt hclen)]
      _ = v.take c ++ (v.drop c).take (L - c) := List.take_add
  have hcv : c < v.length := by omega
  obtain ⟨m, hm⟩ : ∃ m, L - c = m + 1 := ⟨L - c - 1, by omega⟩
  have hrest : (v.drop c).take (L - c) = v[c] :: (v.drop (c+1)).take m := by
    rw [List.drop_eq_getElem_cons hcv, hm, List.take_succ_cons]
  rw [hsplit, hrest] at hev
  obtain ⟨u1, o₁, o₂, e₁, e₂, hout, hevs, h₁, h₂⟩ :=
    Tile.Construction.Take.PrimeRecognition.effectPath_split _ _ _ _ _ _ hev
  have hl₁ := h₁.lengths
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hcv)] at hl₁
  cases h₂ with
  | cons _ _ _ out2 ev2 _ r1 hr1 hs1 hb1 hk1 _ =>
  have hnamed : namedTakeB u1 v[c] r1.bp r1.t = true := by
    rw [hevs, List.getElem?_append_right (by omega), show c - e₁.length = 0 by omega] at hc
    exact Option.some.inj hc
  -- the final station and the last-slot station of column c
  obtain ⟨fin, rf, cf, hancf, hfin, hwf, hsf, hof, hcolf, hwpf⟩ :=
    return_station_anc ancestry child role choice hsrc
  obtain ⟨anc, r', c', hanc', hreg', hcol', hlast', hw', hs', ho', -, hpre⟩ :=
    Tile.Construction.Select.Trace.column_ancestor_trace ancestry fin rf cf hfin c
        (by rw [hcolf]; exact hclen)
  have hw : r'.word = role.word := hw'.trans hwf
  have hsd : r'.side = role.side := hs'.trans hsf
  have hod : r'.odd = role.odd := ho'.trans hof
  -- its written prefix and bit are those of the exit path at column c
  have hwplen : r'.trace.writtenPrefix.length = c := by
    rw [Tile.Construction.Select.Trace.writtenPrefix_length, hcol']
  -- the exit output carries the written bit of column `c`
  have hwr := Tile.Construction.Select.Trace.written_of_column_ancestor hpre
  rw [hcol', hwpf] at hwr
  have hexlen : ex.writtenPrefix.length = L := by
    rw [ex.path.length, List.length_take, Nat.min_eq_left (by omega)]
  have houtc : role.exit.output[c]? = some r'.trace.row.bp := by
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.output
    rw [List.getElem?_append_left (by rw [hexlen]; exact hclen)]
    exact hwr
  have hexwp : ex.writtenPrefix = o₁ ++ r1.bp :: out2 := hout
  rw [hwpf, hexwp] at hpre
  obtain ⟨tl, htl⟩ := hpre
  rw [List.append_assoc, List.singleton_append] at htl
  have hinj := List.append_inj htl (by rw [hwplen]; omega)
  have hwpo : r'.trace.writtenPrefix = o₁ := hinj.1
  have hbp : r'.trace.row.bp = r1.bp := (List.cons.inj hinj.2).1
  -- the station's own path ends where the exit path is at column c
  have hp' : OutputPath D 3 (v.take c) r'.trace.writtenPrefix r'.trace.state := by
    have h0 := r'.trace.path
    have hI : r'.word.bits.take r'.column.val = v.take c := by rw [hcol', hw]
    have hDD : Tile.Construction.Passes.Out.OutgoingSource.cbpData r'.side r'.odd = D := by
        rw [hsd, hod]
    rw [hI, hDD] at h0
    exact h0
  have hu1 : u1 = r'.trace.state :=
    Tile.Construction.Return.Take.outputPath_unique hW h₁.output hp' hwpo.symm
  have hr'mem : r'.trace.row ∈ D.rows := by
    have h0 := r'.trace.row_mem
    have hDD : Tile.Construction.Passes.Out.OutgoingSource.cbpData r'.side r'.odd = D := by
        rw [hsd, hod]
    rw [hDD] at h0
    exact h0
  have hbit : v[c]? = some r'.trace.row.b :=
    Tile.Construction.Select.Trace.read_at (r := r') (congrArg
        Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits hw) hcol'
  have hbit' : r1.b = r'.trace.row.b := by
    rw [hb1]
    rw [List.getElem?_eq_getElem hcv] at hbit
    exact Option.some.inj hbit
  have hrow : r1 = r'.trace.row :=
    Tile.Construction.Select.Select.Data.row_eq_of_opts _ hW.optsFun_prop r'.trace.row r1 hr'mem hr1
      (by rw [hs1, hu1, r'.trace.source_eq]) hbit' hbp.symm
  have htake : namedTakeB r'.trace.row.s r'.trace.row.b r'.trace.row.bp r'.trace.row.t = true := by
    have h1 : namedTakeB r1.s r1.b r1.bp r1.t = true := by rw [hs1, hb1]; exact hnamed
    rw [← hrow]; exact h1
  obtain ⟨-, -, -, -, hb0, hbp0, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names _ _ _
      _ htake
  have hodd' : r'.odd = false := hod.trans hodd
  -- its slot-8 ancestor is the TAKE station
  have h8len : 8 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData r'.side r'.odd).slots
      r'.trace.row.b
      r'.trace.row.bp).length :=
    (List.getElem?_eq_some_iff.mp (Tile.Construction.Return.Take.slot_eight _ _ _ _ hodd' hb0)).1
  obtain ⟨a8, r'', c'', hanc8, hreg8, hcol8, hslot8, hw8, -, ho8, -, -, hrow8⟩ :=
    Tile.Construction.Select.Trace.slot_ancestor_trace ancestry anc r' c' hreg' 8 (by omega)
  have hrow'' : r''.trace.row = r'.trace.row := hrow8 hodd' hb0 le_rfl
  have ho'' : r''.odd = false := ho8.trans hodd'
  have hb'' : r''.trace.row.b = false := by rw [hrow'']; exact hb0
  refine ⟨a8, r'', c'', (hanc8.trans hanc').trans hancf, hreg8, ⟨?_, ?_⟩, by rw [hw8, hw], ho'',
    ?_⟩
  rotate_left 2
  · rw [hcol8, hcol', houtc, hbp0]
  · have h := Tile.Construction.Return.Take.slot_eight r''.side r''.odd r''.trace.row.b
      r''.trace.row.bp ho'' hb''
    rw [← hslot8] at h
    rw [List.get_eq_getElem, (List.getElem_eq_iff r''.slot.isLt).mpr h]
  · rw [hrow'']; exact htake

end

#print axioms Backed
#print axioms rank_lt_of_anc_ne
#print axioms cand_eq_recTile
#print axioms take_commit
#print axioms return_station_anc
#print axioms return_take_anc

end Tile.Construction.Transport.SenderCommit
