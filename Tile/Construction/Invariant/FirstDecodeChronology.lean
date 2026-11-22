/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Invariant.FirstDecodeLocal
import Tile.Construction.Invariant.SourceAncestry
import Tile.Construction.Invariant.StationCell

/-!
# The BEFORE-state chronology of the first-decode cases

`docs/r5-m1m2-proof.md` §3.3 and an earlier draft FIRST-DECODE §2: every occupied in-range prime
TAKE has its claim and every earlier advertised station already occupied.  This file discharges
the hypotheses `SeedCentreFresh` and `TakeLastPositionalAt before` of
`Tile.Construction.Invariant.FirstDecodeLocal.first_decode_of_event` from

* an authenticated ancestry of a history of the AFTER state and a valid orientation
  certificate (`Tile.Construction.Invariant.ParentPresent.ancestor_present_producible` carries
  ancestors into the BEFORE state);
* the classification statements of lane C: `TakeClassification`, `NoSeedCentreBirth` and
  `SeedNoTakePrime` (named hypotheses until `Tile.Construction.Take.Classification.lean` lands);
* `SiteBitsZero`, for the receivers of the history: the Q6-normalized word reads `0` at
  every advertised site bit.  This is **not** structural.  The receiver's delivered shape
  fixes only lengths: its BODY is an arbitrary list of `4n² + 5n + 1` six-bit symbols, so
  an advertised site bit may fall on a `SEG` LIVE bit or a `D` bit, which Q6 (`pfxSym`)
  keeps.  The fact follows from the SELECT-row encoding of the receiver's input (seed branch:
  `Tile.Construction.Seed.Input.seedWord_encodes`; nonseed branch: lane (A)).

Results:
* `seedCentreFresh_of`: the event places no seed-classified centre tile;
* `takeLastAt_before`: `TakeLastPositionalAt (layoutStar) before`;
* `first_decode_of_take_auth`: the field's conclusion from authentication at the event's
  SELECT take (`TakeAuthAt`), with the two other event-local hypotheses discharged.
-/

set_option autoImplicit false

namespace Tile.Construction.Invariant.FirstDecodeChronology

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Native.CommitDecoder
open Tile.Construction.Native.CommitLegal
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry
open Tile.Construction.Invariant.FirstDecodeLocal
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

/-- **(C) The native seed has no prime TAKE tile.** -/
def SeedNoTakePrime (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (p : Position 3) (τ : TileType 3 (GluePort String)) (d : Fin 4) (k : Nat),
    (simulator code hcode hseed).seed p = some τ →
    ¬ Tile.Construction.Take.Prime.TakePrime (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k τ

/-- **Residual for lane (A):** the receiver's normalized SELECT word reads `0` at every
advertised site bit. -/
def SiteBitsZero {code : CanonicalTargetCode 2} (context : ReceiverContext code) : Prop :=
  ∀ j, j < Tile.Construction.Select.Sites.siteCount code.tiles.length →
    ∀ h : Tile.Construction.Select.Sites.siteBit code.tiles.length
        (Tile.Construction.Model.Scale.widths code.tiles.length).1 j <
        context.selectWord.bits.length,
      context.selectWord.bits[Tile.Construction.Select.Sites.siteBit code.tiles.length
        (Tile.Construction.Model.Scale.widths code.tiles.length).1 j]'h = false

theorem sideIdx_injective : Function.Injective Tile.Construction.Seed.MacroSeedLane.sideIdx := by
  intro a b h
  revert h
  fin_cases a <;> fin_cases b <;> decide

theorem q6Run_length (state : Tile.Construction.Prefix.State.State) (v : List Bool) :
    (q6Run state v).1.length = v.length := by
  induction v generalizing state with
  | nil => rfl
  | cons b v ih => simp [q6Run, ih]

/-- The receiver's original input has the native word length. -/
theorem original_length {code : CanonicalTargetCode 2} (context : ReceiverContext code) :
    context.original.bits.length = Tile.Construction.Model.Scale.wordLengthR5
        code.tiles.length := by
  rw [context.word_eq]
  have h := context.fields.full_length
  change context.fields.word.length = _ at h
  rw [h]
  have hC : receiverC code.tiles.length = Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length := by
    unfold receiverC; rfl
  rw [hC]
  exact Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length

theorem selectWord_length {code : CanonicalTargetCode 2} (context : ReceiverContext code) :
    context.selectWord.bits.length = Tile.Construction.Model.Scale.wordLengthR5
        code.tiles.length := by
  change (q6Run .head context.original.bits).1.length = _
  rw [q6Run_length, original_length]

/-- The commit slot of an even TAKE station role. -/
theorem take_station_local (role : SelectStationRole) (hodd : role.odd = false)
    (htake : role.IsTake) :
    role.station.localPosition = Tile.Construction.Select.Select.pos 0 (-1) 0 := by
  obtain ⟨-, -, -, -, hb, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names
      role.trace.row.s
    role.trace.row.t role.trace.row.b role.trace.row.bp htake.2
  apply Tile.Construction.Take.Address.choice_slot_pos role.side role.odd role.trace.row.b
      role.trace.row.bp
    hodd hb
  · exact List.getElem_mem _
  · have := htake.1
    simpa [Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,
        SelectStationRole.station] using this

/-- The read bit of a station is its word bit at its column. -/
theorem station_read {role : SelectStationRole} {w : List Bool} (c : Nat)
    (hw : role.word.bits = w) (hc : role.column.val = c) :
    w[c]? = some role.trace.row.b := by
  have key : ∀ (l : List Bool) (i : Fin l.length) (b : Bool), l[i.val]'i.isLt = b → l = w →
      i.val = c → w[c]? = some b := by
    intro l i b h hl hi
    subst hl; subst hi
    rw [List.getElem?_eq_getElem i.isLt, h]
  exact key role.word.bits role.column role.trace.row.b role.trace.read_eq.symm hw hc

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

/-- The station cell of a registered SELECT station with the commit slot, in its receiver's
block, and its presence before an event. -/
theorem station_present (htemp : code.temperature = 1)
    {certificate : Certificate} (valid : Valid certificate)
    {before after : (simulator code hcode hseed).State}
    (hbefore : (simulator code hcode hseed).Producible before)
    (hsub : Configuration.IsSubconfiguration before.1 after.1)
    {history : SourceHistory code hcode hseed after} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw)
    {anc child : history.NonseedOccurrence} (hanc : Anc raw anc child)
    (hchild : before.1 (history.placement child).position = some (history.placement child).tile)
    (context : ReceiverContext code) {role : SelectStationRole}
    {choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    (hreg : (ancestry.registration anc).source = .selectStation role choice)
    (hframe : role.frame = context.selectFrame hcode hseed)
    (hloc : role.station.localPosition = Tile.Construction.Select.Select.pos 0 (-1) 0)
    (hm : role.column.val < Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length) :
    ∃ ρ, before.1 (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
      (Tile.Construction.Model.Repr.blockOff code.tiles.length
        (Tile.Construction.Select.Sites.rotQn (2 + context.side : Fin 4)
          (Tile.Construction.Invariant.StationCell.commitCell code.tiles.length
              role.column.val)))) = some ρ := by
  have h := ancestor_present_producible htemp valid raw before hbefore hsub hanc hchild
  have hnode := (ancestry.registration anc).node_eq
  rw [hreg] at hnode
  have hpos : role.position = (history.placement anc).position := congrArg Prod.fst hnode
  rw [← Tile.Construction.Invariant.StationCell.commit_position hcode hseed context role hframe hloc
      hm, hpos]
  exact ⟨_, h⟩

/-- **The event places no seed-classified centre tile.** -/
theorem seedCentreFresh_of (hnoSeed : NoSeedCentreBirth code hcode hseed)
    {before after : (simulator code hcode hseed).State}
    (hbefore : (simulator code hcode hseed).Producible before)
    (event : (simulator code hcode hseed).OneStepEvent before after)
    {history : SourceHistory code hcode hseed after} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) :
    SeedCentreFresh (simulator code hcode hseed) (layoutStar code hcode hseed) event := by
  intro _
  have hafter : after.1 event.position = some event.tile := by
    rw [Tile.Blocks.event_after_raw_eq_place event]
    exact Configuration.place_same _ _ _
  have hseedp : (simulator code hcode hseed).seed event.position = none := by
    cases hs : (simulator code hcode hseed).seed event.position with
    | none => rfl
    | some τ =>
      have := System.Produces.isSubconfiguration (simulator code hcode hseed) hbefore
        event.position τ hs
      rw [event.canAttach.2.1] at this
      exact absurd this (by simp)
  obtain ⟨o, hpos, htile⟩ := exists_occurrence (history := history) hafter hseedp
  have := hnoSeed ancestry o
  rw [htile] at this
  rw [layoutStar, Tile.Construction.Platform.Construction.layout_eq_positional]
  exact this

/-- **Every occupied in-range prime TAKE of the BEFORE state has its claim and all earlier
advertised stations occupied in the BEFORE state.** -/
theorem takeLastAt_before (htemp : code.temperature = 1)
    {certificate : Certificate} (valid : Valid certificate)
    (hclass : TakeClassification code hcode hseed) (hseedNo : SeedNoTakePrime code hcode hseed)
    {before after : (simulator code hcode hseed).State}
    (hbefore : (simulator code hcode hseed).Producible before)
    (event : (simulator code hcode hseed).OneStepEvent before after)
    {history : SourceHistory code hcode hseed after} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw)
    (hread0 : ∀ (src : history.NonseedOccurrence) (context : ReceiverContext code)
      (index : Fin (context.cdMoves hcode hseed).length),
      (ancestry.registration src).source = .receiver context (.cd index) →
      SiteBitsZero context) :
    TakeLastPositionalAt (simulator code hcode hseed) (layoutStar code hcode hseed) before := by
  have hsub : Configuration.IsSubconfiguration before.1 after.1 := by
    intro p t h
    rw [Tile.Blocks.event_after_raw_eq_place event]
    by_cases hp : p = event.position
    · subst hp; rw [event.canAttach.2.1] at h; exact absurd h (by simp)
    · rw [Configuration.place_of_ne _ _ hp]; exact h
  rw [layoutStar, Tile.Construction.Platform.Construction.layout_eq_positional]
  intro b d k τ hk hτ htake
  change k < Tile.Construction.Select.Sites.siteCount code.tiles.length at hk
  change before.1 (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length) b
    (Tile.Construction.Select.Sites.station code.tiles.length d k)) = some τ at hτ
  change Tile.Construction.Take.Prime.TakePrime (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k τ
      at htake
  set P := Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length) b
    (Tile.Construction.Select.Sites.station code.tiles.length d k) with hP
  -- the TAKE is an occurrence of the AFTER history
  have hseedP : (simulator code hcode hseed).seed P = none := by
    cases hs : (simulator code hcode hseed).seed P with
    | none => rfl
    | some τ' =>
      have := System.Produces.isSubconfiguration (simulator code hcode hseed) hbefore P τ' hs
      rw [hτ] at this
      cases Option.some.inj this
      exact (hseedNo P τ d k hs htake).elim
  obtain ⟨o, hopos, hotile⟩ := exists_occurrence (history := history) (hsub P τ hτ) hseedP
  have hchild : before.1 (history.placement o).position = some (history.placement o).tile := by
    rw [hopos, hotile]; exact hτ
  obtain ⟨role, choice, hreg, hIsTake, hodd, hside⟩ :=
    hclass ancestry o d k (by rw [hotile]; exact htake)
  obtain ⟨src, context, index, hanc, hsrc, hw, hs, hodd', hframe⟩ :=
    select_station_ancestor ancestry o role choice hreg
  have hd : d = 2 + context.side := by
    apply sideIdx_injective
    rw [← hside, hs]; rfl
  have hlenw : role.word.bits.length = Tile.Construction.Model.Scale.wordLengthR5
      code.tiles.length := by
    rw [hw]; exact selectWord_length context
  have hm : role.column.val < Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length := by
    rw [← hlenw]; exact role.column.isLt
  -- the block and the column of the TAKE
  have hpos := Tile.Construction.Invariant.StationCell.commit_position hcode hseed context role
      hframe
    (take_station_local role hodd hIsTake) hm
  have hnode := (ancestry.registration o).node_eq
  rw [hreg] at hnode
  have hposo : role.position = P := (congrArg Prod.fst hnode).trans hopos
  rw [hposo] at hpos
  have hPd : P = Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length) b
      (Tile.Construction.Select.Sites.station code.tiles.length (2 + context.side) k) := by
    rw [hP, hd]
  obtain ⟨hb, hcol⟩ := Tile.Construction.Invariant.StationCell.commitCell_station_eq
      code.tiles.length _ b
    (2 + context.side) _ k hm hk (hpos.symm.trans hPd)
  subst hb
  refine ⟨?_, fun σ _ _ j hj => ?_⟩
  · -- the claim
    obtain ⟨canc, hcanc, hcreg⟩ := claim_ancestor ancestry src context (.cd index) hsrc trivial
    have h := ancestor_present_producible htemp valid raw before hbefore hsub
      (hcanc.trans hanc) hchild
    have hnc := (ancestry.registration canc).node_eq
    rw [hcreg] at hnc
    have hcpos : context.centre hcode hseed = (history.placement canc).position :=
      congrArg Prod.fst hnc
    refine ⟨(history.placement canc).tile, ?_⟩
    change before.1 (context.centre hcode hseed) = _
    rw [hcpos]; exact h
  · -- the earlier station `j`
    have hjk := Tile.Construction.Select.Sites.siteBit_strictMono code.tiles.length
      (Tile.Construction.Model.Scale.widths code.tiles.length).1 hj
    obtain ⟨a1, r1, c1, hanc1, hreg1, hcol1, hlast1, hw1, hs1, ho1, hf1⟩ :=
      station_column_ancestor ancestry o role choice hreg _ (by rw [hcol]; exact hjk)
    have hz := hread0 src context index hsrc j (by omega)
      (by rw [selectWord_length]; omega)
    have hb1 : r1.trace.row.b = false := by
      have := station_read (role := r1) (w := context.selectWord.bits) _
        (congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits (hw1.trans hw)) hcol1
      rw [List.getElem?_eq_getElem (by rw [selectWord_length]; omega), hz] at this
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
    obtain ⟨a2, r2, c2, hanc2, hreg2, hcol2, hslot2, hw2, hs2, ho2, hf2⟩ :=
      station_slot_ancestor ancestry a1 r1 c1 hreg1 8 (by omega)
    have hb2 : r2.trace.row.b = false := by
      have := station_read (role := r2) (w := context.selectWord.bits) _
        (congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits
            (hw2.trans (hw1.trans hw)))
        (hcol2.trans hcol1)
      rw [List.getElem?_eq_getElem (by rw [selectWord_length]; omega), hz] at this
      exact (Option.some.inj this).symm
    have hodd2 : r2.odd = false := ho2.trans hodd1
    have hloc2 := Tile.Construction.Invariant.StationCell.commit_slot_eight r2 hodd2 hb2 hslot2
    have hm2 : r2.column.val < Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length := by
      rw [hcol2, hcol1]; omega
    obtain ⟨ρ, hρ⟩ := station_present code hcode hseed htemp valid hbefore hsub ancestry
      (hanc2.trans hanc1) hchild context hreg2 (hf2.trans (hf1.trans hframe)) hloc2 hm2
    refine ⟨ρ, ?_⟩
    rw [hd, Blocks.extract_apply]
    rw [hcol2, hcol1] at hρ
    exact hρ

/-- **First-decode legality for one event of S***, with the seed-centre and take-last
hypotheses discharged: only authentication at the event's SELECT take remains, plus the
classification statements of lane C and the site-bit residual of lane (A). -/
theorem first_decode_of_take_auth (htemp : code.temperature = 1)
    {certificate : Certificate} (valid : Valid certificate)
    (hclass : TakeClassification code hcode hseed) (hseedNo : SeedNoTakePrime code hcode hseed)
    (hnoSeed : NoSeedCentreBirth code hcode hseed)
    {before after : (simulator code hcode hseed).State}
    (event : (simulator code hcode hseed).OneStepEvent before after)
    (hbefore : (simulator code hcode hseed).Producible before)
    {history : SourceHistory code hcode hseed after} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw)
    (hread0 : ∀ (src : history.NonseedOccurrence) (context : ReceiverContext code)
      (index : Fin (context.cdMoves hcode hseed).length),
      (ancestry.registration src).source = .receiver context (.cd index) →
      SiteBitsZero context)
    (hauth : TakeAuthAt hcode (simulator code hcode hseed) (layoutStar code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice event)
    (x : Position 2) (tile : TileType 2 (GluePort code.Label))
    (h0 : (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        before.1 x = none)
    (h1 : (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        after.1 x =
      some tile)
    (alpha : (code.system hcode).State)
    (hα : alpha.1 =
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
          before.1) :
    (code.system hcode).CanAttach alpha x tile :=
  first_decode_of_event code hcode hseed htemp event
    (seedCentreFresh_of code hcode hseed hnoSeed hbefore event ancestry)
    (takeLastAt_before code hcode hseed htemp valid hclass hseedNo hbefore event ancestry hread0)
    hauth x tile h0 h1 alpha hα

#print axioms sideIdx_injective
#print axioms q6Run_length
#print axioms original_length
#print axioms selectWord_length
#print axioms take_station_local
#print axioms station_read
#print axioms station_present
#print axioms seedCentreFresh_of
#print axioms takeLastAt_before
#print axioms first_decode_of_take_auth

end Tile.Construction.Invariant.FirstDecodeChronology
