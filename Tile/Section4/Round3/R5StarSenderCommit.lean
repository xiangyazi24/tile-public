/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTakeSites
import Tile.Section4.Round3.R5StarReturnTake
import Tile.Section4.Round3.R5StarWitnessTransport

/-!
# The sender's Commit from its actual SELECT TAKE, with raw-ancestor provenance

`docs/r5-transport-proof.md` §4.3 (CommitAssembly) and §4.2 (i).  At a registered semantic TAKE
station of an authenticated history (finite or omega), whose SELECT word encodes a row `(p, s)`,
the receiver block holds an exact prime witness (`ExactDecoderWitness.commit`) in the final
assembly: the context's own claim at the centre, the TAKE at the positional station of its site
`k`, and the earlier advertised PASS stores at the stations `j < k`.  Every cell is placed by a raw
ancestor of the TAKE (`Backed`), so the witness moves to any producible state in which those
ancestors are present (`R5StarWitnessTransport`).

* `Backed raw o w`: every cell of `w` is a seed cell or is placed by a raw ancestor of `o`;
* `take_commit`: the witness at a registered TAKE station, target the positional candidate of its
  site `k` (`cand`), backed by ancestors of the TAKE;
* `return_station_anc`, `return_take_anc`: `R5StarReturnTake.return_station`/`return_take` with the
  ancestor relation and the whole word kept (the proofs already walk raw ancestors);
* `cand_eq_recTile`: the positional candidate of site `k` is the record `k % n + 1`.

The finite-history versions without provenance are `R5StarTakeDecode.centre_present`,
`pass_present`, `noTakeBeforeDecode_of`; this module generalizes them and does not use them.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarSenderCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open Tile.Section4.Paper.SideEncoder (bindingSet)
open R5StarHistory R5StarSource R5StarParentPresent R5StarSourceAncestry R5StarDecoderWitness
  R5StarWitnessTransport
open SelectPrefixEffect (EffectPath OutputPath namedTakeB)

noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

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

/-- Provenance moves up the ancestor relation. -/
theorem Backed.mono {o o' : history.NonseedOccurrence} {block : Position 2}
    {target : TileType 2 (GluePort code.Label)}
    {w : ExactDecoderWitness code hcode hseed finish block target}
    (h : Backed raw o w) (hanc : Anc raw o o') : Backed raw o' w := by
  intro cell hcell
  rcases h cell hcell with hs | ⟨a, hpos, ha⟩
  · exact Or.inl hs
  · exact Or.inr ⟨a, hpos, ha.trans hanc⟩

/-- A proper ancestor is strictly earlier. -/
theorem rank_lt_of_anc_ne {a b : history.NonseedOccurrence} (h : Anc raw a b) (hne : a ≠ b) :
    history.rank a < history.rank b := by
  rcases h.cases_tail with heq | ⟨c, hac, hcb⟩
  · exact absurd heq.symm hne
  · exact lt_of_le_of_lt (anc_rank_le hac) (parentOf_rank_lt hcb)

/-! ## 2. The positional candidate -/

/-- The positional candidate of site `k` is the record `k % n + 1`. -/
theorem cand_eq_recTile {n : Nat} (hn : n = code.tiles.length) (d : Fin 4) {k : Nat}
    (hk : k < R5SelectSites.siteCount n) {t : TileType 2 (GluePort code.Label)}
    (h : R5SelectSites.cand code n d k = some t) :
    ∃ hr : 1 ≤ k % n + 1 ∧ k % n + 1 ≤ code.tiles.length,
      t = CarriedWordSelection.recTile code (k % n + 1) hr := by
  subst hn
  have hn0 : 0 < code.tiles.length := by
    rcases Nat.eq_zero_or_pos code.tiles.length with h0 | h0
    · rw [h0] at hk; simp [R5SelectSites.siteCount] at hk
    · exact h0
  have hmod : k % code.tiles.length < code.tiles.length := Nat.mod_lt _ hn0
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  unfold R5SelectSites.cand at h
  rw [if_pos hk, List.getElem?_eq_getElem hmod] at h
  simp only [Option.map_some, Option.some.injEq] at h
  rw [← h]
  unfold CarriedWordSelection.recTile Tile.Section4.Paper.SideEncoder.tileAt
  simp only [Nat.add_sub_cancel]

/-! ## 3. The Commit at a registered TAKE station -/

/-- **CommitAssembly.** A registered semantic TAKE station whose word encodes the row `(p, s)`
gives an exact prime witness in the final assembly at its receiver's block, with target the
positional candidate of the TAKE's site `k`, every cell placed by a raw ancestor of the TAKE. -/
theorem take_commit (ancestry : AuthenticatedAncestry raw) {take : history.NonseedOccurrence}
    {role : SelectStationRole} {choice : Option R5StarOutgoingSource.EntryRef}
    (hreg : (ancestry.registration take).source = .selectStation role choice) (htake : role.IsTake)
    (hodd : role.odd = false) {p : Nat} {s : Fin 4}
    (hEnc : R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
      role.word.bits p s) :
    ∃ context : ReceiverContext code,
      role.word = context.selectWord ∧ role.side = context.selectSide ∧
      role.frame = context.selectFrame hcode hseed ∧
      ∃ (k : Nat) (_hk : k < R5SelectSites.siteCount code.tiles.length)
        (t : TileType 2 (GluePort code.Label)),
        role.column.val =
          R5SelectSites.siteBit code.tiles.length (ScaleR5.widths code.tiles.length).1 k ∧
        R5SelectSites.cand code code.tiles.length (2 + context.side) k = some t ∧
        t ∈ bindingSet code hcode (CarriedWordSelection.recTile code p hEnc.1)
          (CarriedWordSelection.segDir s) ∧
        ∃ w : ExactDecoderWitness code hcode hseed finish context.receiver t, Backed raw take w := by
  classical
  obtain ⟨src, context, index, hancs, hsrc, hw, hs, -, hframe⟩ :=
    select_station_ancestor ancestry take role choice hreg
  have hsideIdx : role.side = MacroSeedR5Lane.sideIdx (2 + context.side) := by rw [hs]; rfl
  obtain ⟨k, hk, hcol, t, hcand, hmem⟩ :=
    R5StarStationTake.station_take_candidate code hcode role hodd htake (2 + context.side) hsideIdx
      _ p s hEnc (2 + context.side)
  refine ⟨context, hw, hs, hframe, k, hk, t, hcol, hcand, hmem, ?_⟩
  -- the SELECT word reads `0` at every advertised site bit
  have hz : R5StarFirstDecodeChronology.SiteBitsZero context := by
    have hE := hEnc
    rw [hw] at hE
    intro j hj hlt
    exact R5StarTakeAuth.encodes_site_zero code hcode hE j hj hlt
  have hlenw : role.word.bits.length = ScaleR5.wordLengthR5 code.tiles.length := by
    rw [hw]; exact R5StarFirstDecodeChronology.selectWord_length context
  have hm : role.column.val < ScaleR5.wordLengthR5 code.tiles.length := by
    rw [← hlenw]; exact role.column.isLt
  -- the centre: the context's own claim, a raw ancestor of the TAKE
  obtain ⟨canc, hcanc, hcreg⟩ := claim_ancestor ancestry src context (.cd index) hsrc trivial
  have hnc := (ancestry.registration canc).node_eq
  rw [hcreg] at hnc
  have hcpos : context.centre hcode hseed = (history.placement canc).position :=
    congrArg Prod.fst hnc
  have hctile : context.claimTile = (history.placement canc).tile := congrArg Prod.snd hnc
  have hcentre : Blocks.extract (ReprR5.blockScale code.tiles.length) finish.1
      (Paper.GridLayout.slice.embed context.receiver)
      (R5StarConstruction.layout code hcode hseed 0 []).center = some context.claimTile := by
    rw [Blocks.extract_apply, R5StarRootOwnership.layout_center,
      ← R5StarReceiverCube.context_centre (hcode := hcode) (hseed := hseed) context, hcpos, hctile]
    exact history.nodeAtFinal canc
  have hnonseed : (R5StarConstruction.layout code hcode hseed 0 []).seedOf context.claimTile =
      none := by
    rw [R5StarTakeDecode.layout_seedOf, hctile]
    exact R5StarTakeClassification.noSeedCentreBirth code hcode hseed ancestry canc
  -- the TAKE at the positional station of site `k`
  have hbound : k < (R5StarConstruction.layout code hcode hseed 0 []).entryCount
      (2 + context.side) := by
    rw [R5StarRootOwnership.layout_entryCount]; exact hk
  have htakePos := R5StarTakeAddress.take_position hcode hseed context role hodd hframe htake k hk
    hcol
  have hnode := (ancestry.registration take).node_eq
  rw [hreg] at hnode
  have htpos : role.position = (history.placement take).position := congrArg Prod.fst hnode
  have httile : role.tile = (history.placement take).tile := congrArg Prod.snd hnode
  have htakePresent : Blocks.extract (ReprR5.blockScale code.tiles.length) finish.1
      (Paper.GridLayout.slice.embed context.receiver)
      ((R5StarConstruction.layout code hcode hseed 0 []).station (2 + context.side) k) =
        some role.tile := by
    rw [Blocks.extract_apply, R5StarRootOwnership.layout_station, ← htakePos, htpos, httile]
    exact history.nodeAtFinal take
  have htakeClass : (R5StarConstruction.layout code hcode hseed 0 []).IsTake (2 + context.side) k
      role.tile := by
    rw [R5StarConstruction.take_iff, ← hsideIdx]
    exact R5StarTakeDecode.take_tile_prime role hodd htake k
  -- the PASS stations `j < k`: the slot-8 ancestors of the earlier site columns
  have hpass : ∀ j : Fin k, ∃ (τ : TileType 3 (GluePort String)) (a : history.NonseedOccurrence),
      Blocks.extract (ReprR5.blockScale code.tiles.length) finish.1
          (Paper.GridLayout.slice.embed context.receiver)
          ((R5StarConstruction.layout code hcode hseed 0 []).station (2 + context.side) j.val) =
            some τ ∧
        (R5StarConstruction.layout code hcode hseed 0 []).IsPass (2 + context.side) j.val τ ∧
        (history.placement a).position = cellPos context.receiver
          ((R5StarConstruction.layout code hcode hseed 0 []).station (2 + context.side) j.val) ∧
        Anc raw a take := by
    intro j
    have hjk := R5SelectSites.siteBit_strictMono code.tiles.length
      (ScaleR5.widths code.tiles.length).1 j.isLt
    obtain ⟨a1, r1, c1, hanc1, hreg1, hcol1, hlast1, hw1, hs1, ho1, hf1, hpre1⟩ :=
      R5StarSelectTrace.column_ancestor_trace ancestry take role choice hreg _
        (by rw [hcol]; exact hjk)
    have hzj := hz j.val (lt_trans j.isLt hk)
      (by rw [R5StarFirstDecodeChronology.selectWord_length]; omega)
    have hb1 : r1.trace.row.b = false := by
      have := R5StarFirstDecodeChronology.station_read (role := r1) (w := context.selectWord.bits) _
        (congrArg R5StarOutgoingSource.WordVersion.bits (hw1.trans hw)) hcol1
      rw [List.getElem?_eq_getElem (by rw [R5StarFirstDecodeChronology.selectWord_length]; omega),
        hzj] at this
      exact (Option.some.inj this).symm
    have hodd1 : r1.odd = false := ho1.trans hodd
    have hlen8 : 8 < ((R5StarOutgoingSource.cbpData r1.side r1.odd).slots r1.trace.row.b
        r1.trace.row.bp).length := by
      have key : ∀ (o b : Bool), o = false → b = false →
          8 < ((R5StarOutgoingSource.cbpData r1.side o).slots b r1.trace.row.bp).length := by
        intro o b ho hb
        subst ho; subst hb
        exact (List.getElem?_eq_some_iff.mp
          (R5NativeSelectClassifier.even_commit_getElem r1.side r1.trace.row.bp)).1
      exact key _ _ hodd1 hb1
    obtain ⟨a2, r2, c2, hanc2, hreg2, hcol2, hslot2, hw2, hs2, ho2, hf2, -, hrow2⟩ :=
      R5StarSelectTrace.slot_ancestor_trace ancestry a1 r1 c1 hreg1 8 (by omega)
    have hb2 : r2.trace.row.b = false := by
      have := R5StarFirstDecodeChronology.station_read (role := r2) (w := context.selectWord.bits) _
        (congrArg R5StarOutgoingSource.WordVersion.bits (hw2.trans (hw1.trans hw)))
        (hcol2.trans hcol1)
      rw [List.getElem?_eq_getElem (by rw [R5StarFirstDecodeChronology.selectWord_length]; omega),
        hzj] at this
      exact (Option.some.inj this).symm
    have hodd2 : r2.odd = false := ho2.trans hodd1
    have hloc2 := R5StarStationCell.commit_slot_eight r2 hodd2 hb2 hslot2
    have hm2 : r2.column.val < ScaleR5.wordLengthR5 code.tiles.length := by
      rw [hcol2, hcol1]; omega
    have hbp2 : r2.trace.row.bp = false := by
      have hwr := R5StarSelectTrace.written_of_column_ancestor hpre1
      rw [hcol1, R5StarTakeSites.takeSitesPassed code hcode role hodd htake p s hEnc j.val
        (by rw [hcol]; exact hjk)] at hwr
      rw [hrow2 hodd1 hb1 (le_refl 8)]
      exact (Option.some.inj hwr).symm
    have hpos2 := R5StarStationCell.commit_position hcode hseed context r2
      (hf2.trans (hf1.trans hframe)) hloc2 hm2
    rw [hcol2, hcol1] at hpos2
    have hnode2 := (ancestry.registration a2).node_eq
    rw [hreg2] at hnode2
    have hp2 : r2.position = (history.placement a2).position := congrArg Prod.fst hnode2
    have ht2 : r2.tile = (history.placement a2).tile := congrArg Prod.snd hnode2
    refine ⟨r2.tile, a2, ?_, ?_, ?_, hanc2.trans hanc1⟩
    · rw [Blocks.extract_apply, R5StarRootOwnership.layout_station]
      change finish.1 (Blocks.cellOf (ReprR5.blockScale code.tiles.length)
        (Paper.GridLayout.slice.embed context.receiver)
        (ReprR5.blockOff code.tiles.length
          (R5SelectSites.rotQn (2 + context.side : Fin 4)
            (R5StarStationCell.commitCell code.tiles.length
              (R5SelectSites.siteBit code.tiles.length (ScaleR5.widths code.tiles.length).1
                j.val))))) = _
      rw [← hpos2, hp2, ht2]
      exact history.nodeAtFinal a2
    · rw [R5StarConstruction.pass_iff]
      have hs2' : r2.side = MacroSeedR5Lane.sideIdx (2 + context.side) :=
        hs2.trans (hs1.trans hsideIdx)
      rw [← hs2']
      exact R5StarTakeDecode.pass_tile r2 hodd2 hb2 hslot2 hbp2
    · rw [R5StarRootOwnership.layout_station]
      change (history.placement a2).position = Blocks.cellOf (ReprR5.blockScale code.tiles.length)
        (Paper.GridLayout.slice.embed context.receiver)
        (ReprR5.blockOff code.tiles.length
          (R5SelectSites.rotQn (2 + context.side : Fin 4)
            (R5StarStationCell.commitCell code.tiles.length
              (R5SelectSites.siteBit code.tiles.length (ScaleR5.widths code.tiles.length).1
                j.val))))
      rw [← hpos2, hp2]
  have hentry : (R5StarConstruction.layout code hcode hseed 0 []).entry (2 + context.side) k
      (Blocks.extract (ReprR5.blockScale code.tiles.length) finish.1
        (Paper.GridLayout.slice.embed context.receiver)) = some t := by
    rw [R5StarTakeDecode.layout_entry]; exact hcand
  refine ⟨.commit context.claimTile hcentre hnonseed (2 + context.side) k
    (R5StarTakeDecode.claim_sideOf context) hbound role.tile htakePresent htakeClass
    (fun j => Classical.choose (hpass j))
    (fun j => (Classical.choose_spec (Classical.choose_spec (hpass j))).1)
    (fun j => (Classical.choose_spec (Classical.choose_spec (hpass j))).2.1) hentry, ?_⟩
  intro cell hcell
  right
  simp only [ExactDecoderWitness.cells, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    at hcell
  rcases hcell with rfl | ⟨j, hj, rfl⟩
  · refine ⟨canc, ?_, hcanc.trans hancs⟩
    rw [← hcpos, R5StarRootOwnership.layout_center]
    exact R5StarReceiverCube.context_centre (hcode := hcode) (hseed := hseed) context
  · rcases Nat.lt_or_ge j k with hjk | hjk
    · exact ⟨Classical.choose (Classical.choose_spec (hpass ⟨j, hjk⟩)),
        (Classical.choose_spec (Classical.choose_spec (hpass ⟨j, hjk⟩))).2.2.1,
        (Classical.choose_spec (Classical.choose_spec (hpass ⟨j, hjk⟩))).2.2.2⟩
    · have hjk' : j = k := by omega
      subst hjk'
      refine ⟨take, ?_, Relation.ReflTransGen.refl⟩
      rw [← htpos, htakePos, R5StarRootOwnership.layout_station]

/-! ## 4. The TAKE of a registered SELECT return, as a raw ancestor -/

/-- `R5StarReturnTake.return_station` with the ancestor relation. -/
theorem return_station_anc (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectReturnRole)
      (choice : R5StarOutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectReturn role choice →
      ∃ (fin : history.NonseedOccurrence) (r : SelectStationRole)
        (c : Option R5StarOutgoingSource.EntryRef),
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

/-- **`R5StarReturnTake.return_take` with the ancestor relation and the whole word**: a
registered SELECT return with an encoded even word has an actual semantic TAKE station of the
same word among its raw ancestors. -/
theorem return_take_anc (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (role : SelectReturnRole)
    (choice : R5StarOutgoingSource.EntryRef)
    (hsrc : (ancestry.registration child).source = .selectReturn role choice)
    (hodd : role.odd = false) (W p : Nat) (s : Fin 4)
    (hEnc : R5SelectPayload.Encodes code hcode W role.word.bits p s) :
    ∃ (a : history.NonseedOccurrence) (sr : SelectStationRole)
      (c : Option R5StarOutgoingSource.EntryRef),
      Anc raw a child ∧ (ancestry.registration a).source = .selectStation sr c ∧ sr.IsTake ∧
        sr.word = role.word ∧ sr.odd = false ∧
        role.exit.output[sr.column.val]? = some true := by
  set D := R5StarOutgoingSource.cbpData role.side role.odd with hDdef
  have hD : D = FamilySelect.evenData role.side := R5StarReturnTake.cbpData_even hodd
  have hW : D.WF := by rw [hD]; exact R5StarSelectExitTake.evenData_wf role.side
  set v := role.word.bits
  set L := role.exit.column.val
  set ex := role.exit.trace
  -- the exit's own option path and its named TAKE column
  obtain ⟨events, hev⟩ := SelectPrefixEffect.effectPath_of_outputPath namedTakeB ex.path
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
    refine R5StarSelectExitTake.exit_took code hcode role.side W v p s hEnc L hL _ events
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
    R5TakePrimeRecognition.effectPath_split _ _ _ _ _ _ hev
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
    R5StarSelectTrace.column_ancestor_trace ancestry fin rf cf hfin c (by rw [hcolf]; exact hclen)
  have hw : r'.word = role.word := hw'.trans hwf
  have hsd : r'.side = role.side := hs'.trans hsf
  have hod : r'.odd = role.odd := ho'.trans hof
  -- its written prefix and bit are those of the exit path at column c
  have hwplen : r'.trace.writtenPrefix.length = c := by
    rw [R5StarSelectTrace.writtenPrefix_length, hcol']
  -- the exit output carries the written bit of column `c`
  have hwr := R5StarSelectTrace.written_of_column_ancestor hpre
  rw [hcol', hwpf] at hwr
  have hexlen : ex.writtenPrefix.length = L := by
    rw [ex.path.length, List.length_take, Nat.min_eq_left (by omega)]
  have houtc : role.exit.output[c]? = some r'.trace.row.bp := by
    unfold R5StarOutgoingSource.Dispatch.CbpExit.output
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
    have hDD : R5StarOutgoingSource.cbpData r'.side r'.odd = D := by rw [hsd, hod]
    rw [hI, hDD] at h0
    exact h0
  have hu1 : u1 = r'.trace.state :=
    R5StarReturnTake.outputPath_unique hW h₁.output hp' hwpo.symm
  have hr'mem : r'.trace.row ∈ D.rows := by
    have h0 := r'.trace.row_mem
    have hDD : R5StarOutgoingSource.cbpData r'.side r'.odd = D := by rw [hsd, hod]
    rw [hDD] at h0
    exact h0
  have hbit : v[c]? = some r'.trace.row.b :=
    R5StarSelectTrace.read_at (r := r') (congrArg R5StarOutgoingSource.WordVersion.bits hw) hcol'
  have hbit' : r1.b = r'.trace.row.b := by
    rw [hb1]
    rw [List.getElem?_eq_getElem hcv] at hbit
    exact Option.some.inj hbit
  have hrow : r1 = r'.trace.row :=
    PassDriverSelect.Data.row_eq_of_opts _ hW.optsFun_prop r'.trace.row r1 hr'mem hr1
      (by rw [hs1, hu1, r'.trace.source_eq]) hbit' hbp.symm
  have htake : namedTakeB r'.trace.row.s r'.trace.row.b r'.trace.row.bp r'.trace.row.t = true := by
    have h1 : namedTakeB r1.s r1.b r1.bp r1.t = true := by rw [hs1, hb1]; exact hnamed
    rw [← hrow]; exact h1
  obtain ⟨-, -, -, -, hb0, hbp0, -⟩ := R5TakePrimeRecognition.namedTake_names _ _ _ _ htake
  have hodd' : r'.odd = false := hod.trans hodd
  -- its slot-8 ancestor is the TAKE station
  have h8len : 8 < ((R5StarOutgoingSource.cbpData r'.side r'.odd).slots r'.trace.row.b
      r'.trace.row.bp).length :=
    (List.getElem?_eq_some_iff.mp (R5StarReturnTake.slot_eight _ _ _ _ hodd' hb0)).1
  obtain ⟨a8, r'', c'', hanc8, hreg8, hcol8, hslot8, hw8, -, ho8, -, -, hrow8⟩ :=
    R5StarSelectTrace.slot_ancestor_trace ancestry anc r' c' hreg' 8 (by omega)
  have hrow'' : r''.trace.row = r'.trace.row := hrow8 hodd' hb0 le_rfl
  have ho'' : r''.odd = false := ho8.trans hodd'
  have hb'' : r''.trace.row.b = false := by rw [hrow'']; exact hb0
  refine ⟨a8, r'', c'', (hanc8.trans hanc').trans hancf, hreg8, ⟨?_, ?_⟩, by rw [hw8, hw], ho'',
    ?_⟩
  rotate_left 2
  · rw [hcol8, hcol', houtc, hbp0]
  · have h := R5StarReturnTake.slot_eight r''.side r''.odd r''.trace.row.b r''.trace.row.bp ho'' hb''
    rw [← hslot8] at h
    rw [List.get_eq_getElem, (List.getElem_eq_iff r''.slot.isLt).mpr h]
  · rw [hrow'']; exact htake

end

#print axioms Backed
#print axioms Backed.mono
#print axioms rank_lt_of_anc_ne
#print axioms cand_eq_recTile
#print axioms take_commit
#print axioms return_station_anc
#print axioms return_take_anc

end Tile.Section4.Round3.R5StarSenderCommit
