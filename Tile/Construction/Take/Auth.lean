/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Invariant.FirstDecodeChronology
import Tile.Construction.Seed.Receiver

/-!
# Authentication at the event's SELECT take, and the field conclusion from one residual

`docs/r5-m1m2-proof.md` §§3.1–3.3 (TAKE case) and an earlier draft FIRST-DECODE §§3–4.  The TAKE
placed by the event is classified (lane C) as an even SELECT station of some receiver; O3
identifies its column with a site `k'` and its candidate with a binding-set member of the
receiver's encoded source; O1 places it at the station cell of `k'` in the receiver's
block, which by injectivity is the advertised `(q, d, k)` of the classifier.

The receiver's encoded, already represented source is `SourceEncoded`.  For a receiver
anchored at an exposed seed branch it is proved here (`seed_sourceEncoded`).  For a
receiver fed by an earlier TRAVEL route it is the sender bridge of lane (A), the single
residual `hTravel` below.  The site-bit residual `SiteBitsZero` of
`Tile.Construction.Invariant.FirstDecodeChronology` follows from the same encoding
(`siteBitsZero_of_encodes`).

* `encodes_site_zero`: an encoded SELECT row reads `0` at every advertised site bit;
* `takeAuthAt_of`: `TakeAuthAt` at the event;
* `first_decode_of_residuals`: the conclusion of `first_decode_legality` for one event from
  the lane-C classification statements and the lane-(A) residual `hTravel` alone.
-/

set_option autoImplicit false

namespace Tile.Construction.Take.Auth

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Native.CommitDecoder
open Tile.Construction.Native.CommitLegal
open Tile.Construction.Encoding.SideEncoder (bindingSet)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry
open Tile.Construction.Invariant.FirstDecodeLocal
  Tile.Construction.Invariant.FirstDecodeChronology Tile.Construction.Invariant.ReceiverInput
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

/-- **An encoded SELECT row reads `0` at every advertised site bit.** -/
theorem encodes_site_zero {W : Nat} {v : List Bool} {p : Nat} {s : Fin 4}
    (h : Tile.Construction.Select.Payload.Encodes code hcode W v p s) (k : Nat)
    (hk : k < Tile.Construction.Select.Sites.siteCount code.tiles.length)
    (hlt : Tile.Construction.Select.Sites.siteBit code.tiles.length W k < v.length) :
    v[Tile.Construction.Select.Sites.siteBit code.tiles.length W k]'hlt = false := by
  obtain ⟨-, dig, cb, probe, hF, hw, rfl⟩ := h
  set n := code.tiles.length with hn
  have hn0 : 0 < n := by
    unfold Tile.Construction.Select.Sites.siteCount at hk
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0] at hk; simp at hk
    · exact h0
  set a := k / n / 4 with ha
  set b := k / n % 4 with hb
  set j := k % n with hj
  have h1 : k = n * (k / n) + j := (Nat.div_add_mod k n).symm
  have h2 : k / n = 4 * a + b := (Nat.div_add_mod (k / n) 4).symm
  have h3 : k / (4 * n) = a := by
    rw [ha, Nat.div_div_eq_div_mul, mul_comm]
  have hb4 : b < 4 := Nat.mod_lt _ (by norm_num)
  have hjn : j < n := Nat.mod_lt _ hn0
  have han : a < n := by
    rw [← h3]
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    unfold Tile.Construction.Select.Sites.siteCount at hk
    calc k < 4 * n * n := hk
      _ = n * (4 * n) := by ring
  have hkey : 4 * n * (a + 1 - 1) + n * (⟨b, hb4⟩ : Fin 4).val + j = k := by
    simp only [Nat.add_sub_cancel]
    rw [h1, h2]; ring
  have hW := Tile.Construction.Select.SiteIndex.written_site
    (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
    (Tile.Construction.Select.CarriedWordSelection.codeContent_wf code hcode dig cb probe) W hF.1 hw
    (Tile.Construction.Passes.Out.CarriedWord.selInMarks (p, s)) (a + 1) ⟨by omega, by
      show a + 1 ≤ code.tiles.length; omega⟩ ⟨b, hb4⟩ j hjn
  have hcn : (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe).n =
      n := rfl
  rw [hcn, hkey] at hW
  simp only [Tile.Construction.Passes.Out.CarriedWord.selInMarks, reduceCtorEq, decide_false,
      Bool.and_false] at hW
  exact (List.getElem_eq_iff hlt).mpr hW

/-- The encoding of a receiver's input gives `SiteBitsZero` for its normalized word. -/
theorem siteBitsZero_of_encodes (context : ReceiverContext code) {p : Nat} {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      context.original.bits p s) :
    SiteBitsZero context := by
  intro j hj hlt
  have h := Tile.Construction.Prefix.q6Run_head_encodes code hcode _ context.original.bits p s hEnc
  exact encodes_site_zero code hcode h j hj hlt

/-- The receiver's input encodes a SELECT row whose source tile is represented, in the
BEFORE state, one `segDir` step from the receiving block. -/
def SourceEncoded (before : (simulator code hcode hseed).State)
    (context : ReceiverContext code) : Prop :=
  ∃ (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      context.original.bits p s),
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        before.1
      (Position.translate (Tile.Construction.Select.CarriedWordSelection.segDir s).step
          context.receiver) =
        some (Tile.Construction.Select.CarriedWordSelection.recTile code p hEnc.1)

/-- **The seed branch supplies its source.** -/
theorem seed_sourceEncoded (before : (simulator code hcode hseed).State)
    (hbefore : (simulator code hcode hseed).Producible before)
    (context : ReceiverContext code)
    (hanch : SeedAnchored (hcode := hcode) (hseed := hseed) context) :
    SourceEncoded code hcode hseed before context := by
  obtain ⟨anchor, hword, hrecv, -⟩ := hanch
  have hEnc : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      context.original.bits ((nativeSeedInput code hseed).tileId + 1)
      (Tile.Construction.Seed.MacroSeedLane.sideIdx anchor.branch) := by
    rw [hword]; exact Tile.Construction.Seed.Receiver.seed_word_encodes code hcode hseed
        anchor.branch
  refine ⟨_, _, hEnc, ?_⟩
  rw [hrecv, Tile.Construction.Seed.Receiver.seed_recTile code hcode hseed hEnc.1]
  exact Tile.Construction.Seed.Receiver.seed_source_represented code hcode hseed anchor.branch
      before hbefore

/-- Every registered receiver of an authenticated history has an encoded source, given the
lane-(A) residual for the receivers fed by an earlier TRAVEL route. -/
theorem sourceEncoded_of {before after : (simulator code hcode hseed).State}
    (hbefore : (simulator code hcode hseed).Producible before)
    {history : SourceHistory code hcode hseed after} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw)
    (hTravel : ∀ (src : history.NonseedOccurrence) (context : ReceiverContext code)
      (index : Fin (context.cdMoves hcode hseed).length),
      (ancestry.registration src).source = .receiver context (.cd index) →
      TravelOrigin ancestry src context.original.bits →
      SourceEncoded code hcode hseed before context)
    (src : history.NonseedOccurrence) (context : ReceiverContext code)
    (index : Fin (context.cdMoves hcode hseed).length)
    (hsrc : (ancestry.registration src).source = .receiver context (.cd index)) :
    SourceEncoded code hcode hseed before context := by
  rcases receiver_input ancestry src context (.cd index) hsrc with hs | ht
  · exact seed_sourceEncoded code hcode hseed before hbefore context hs
  · exact hTravel src context index hsrc ht

/-- **Authentication at the event's SELECT take.** -/
theorem takeAuthAt_of (hclass : TakeClassification code hcode hseed)
    {before after : (simulator code hcode hseed).State}
    (hbefore : (simulator code hcode hseed).Producible before)
    (event : (simulator code hcode hseed).OneStepEvent before after)
    {history : SourceHistory code hcode hseed after} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw)
    (hsource : ∀ (src : history.NonseedOccurrence) (context : ReceiverContext code)
      (index : Fin (context.cdMoves hcode hseed).length),
      (ancestry.registration src).source = .receiver context (.cd index) →
      SourceEncoded code hcode hseed before context) :
    TakeAuthAt hcode (simulator code hcode hseed) (layoutStar code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice event := by
  intro q d k t howner hbirth hentry
  have hL := Tile.Construction.Platform.Construction.layout_eq_positional code hcode hseed 0 []
  have hst : (layoutStar code hcode hseed).station =
      Tile.Construction.Select.Sites.station code.tiles.length := by
    rw [layoutStar, hL]; rfl
  have hcount : (layoutStar code hcode hseed).entryCount d =
      Tile.Construction.Select.Sites.siteCount code.tiles.length := by
    rw [layoutStar, hL]; rfl
  have htk : (layoutStar code hcode hseed).IsTake d k event.tile =
      Tile.Construction.Take.Prime.TakePrime (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k
          event.tile := by
    rw [layoutStar, hL]; rfl
  have hent : (layoutStar code hcode hseed).entry d k
      (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) before.1
        (Tile.Construction.Encoding.GridLayout.slice.embed q)) =
            Tile.Construction.Select.Sites.cand code code.tiles.length d k := by
    rw [layoutStar, hL]; rfl
  have hat : Blocks.offset (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      event.position =
      Tile.Construction.Select.Sites.station code.tiles.length d k := by
    rw [← hst]; exact hbirth.at_station
  have hk : k < Tile.Construction.Select.Sites.siteCount code.tiles.length := by
    rw [← hcount]; exact hbirth.in_range
  have htake : Tile.Construction.Take.Prime.TakePrime
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k event.tile := by
    rw [← htk]; exact hbirth.take
  have hcand : Tile.Construction.Select.Sites.cand code code.tiles.length d k = some t := by
    rw [← hent]; exact hentry
  -- the event's TAKE is an occurrence of the AFTER history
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
  obtain ⟨o, hopos, hotile⟩ := exists_occurrence (history := history) hafter hseedp
  obtain ⟨role, choice, hreg, hIsTake, hodd, hside⟩ :=
    hclass ancestry o d k (by rw [hotile]; exact htake)
  obtain ⟨src, context, index, -, hsrc, hw, hside', hodd', hframe⟩ :=
    Tile.Construction.Select.Input.select_station_input ancestry o role choice hreg
  obtain ⟨p, s, hEnc, hrep⟩ := hsource src context index hsrc
  have hEnc' : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      role.word.bits p s := by
    rw [hw]
    exact Tile.Construction.Prefix.q6Run_head_encodes code hcode _ context.original.bits p s hEnc
  obtain ⟨k', hk', hcol, t', hcand', hmem⟩ :=
    Tile.Construction.Invariant.StationTake.station_take_candidate code hcode role hodd hIsTake
        (2 + context.side)
      (by rw [hside']; rfl) _ p s hEnc' d
  have hpos := Tile.Construction.Take.Address.take_position hcode hseed context role hodd hframe
      hIsTake k'
    hk' hcol
  have hd : d = 2 + context.side := by
    apply sideIdx_injective
    rw [← hside, hside']; rfl
  have hnode := (ancestry.registration o).node_eq
  rw [hreg] at hnode
  have hposo : role.position = event.position := (congrArg Prod.fst hnode).trans hopos
  have hevent : event.position = Blocks.cellOf (Tile.Construction.Model.Repr.blockScale
      code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed q)
          (Tile.Construction.Select.Sites.station code.tiles.length d k) := by
    rw [← hat, ← howner]
    exact (Blocks.cellOf_address _ _).symm
  rw [hposo, hevent, ← hd] at hpos
  have hq : Tile.Construction.Encoding.GridLayout.slice.embed q =
      Tile.Construction.Encoding.GridLayout.slice.embed context.receiver := by
    have := congrArg (Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length))
        hpos
    simpa using this
  have hrq : context.receiver = q := (Tile.Construction.Encoding.GridLayout.slice.embed_injective
      hq).symm
  rw [hq] at hpos
  have hkk : k' = k := by
    have h2 := (Blocks.cellOf_injective _ _ hpos).symm
    rcases lt_trichotomy k' k with hlt | heq | hgt
    · exact absurd h2 (Tile.Construction.Select.Sites.station_ne_station code.tiles.length d hlt hk)
    · exact heq
    · exact absurd h2.symm (Tile.Construction.Select.Sites.station_ne_station code.tiles.length d
        hgt hk')
  subst hkk
  rw [hcand] at hcand'
  cases Option.some.inj hcand'
  refine ⟨Tile.Construction.Select.CarriedWordSelection.segDir s,
      Tile.Construction.Select.CarriedWordSelection.recTile code p hEnc.1, ?_, hmem⟩
  rw [← hrq]
  have hR : representation code hcode hseed =
      (layoutStar code hcode hseed).toRepresentation (targetDim := 2) :=
    Tile.Construction.Platform.Construction.representation_eq code hcode hseed 0 []
  rw [← hR]
  exact hrep

/-- **The conclusion of `first_decode_legality` for one event** from the lane-C
classification statements and the single lane-(A) residual `hTravel`: every receiver fed by
an earlier TRAVEL route has an encoded source already represented before the event. -/
theorem first_decode_of_residuals (htemp : code.temperature = 1)
    {certificate : Certificate} (valid : Valid certificate)
    (hclass : TakeClassification code hcode hseed) (hseedNo : SeedNoTakePrime code hcode hseed)
    (hnoSeed : NoSeedCentreBirth code hcode hseed)
    {before after : (simulator code hcode hseed).State}
    (event : (simulator code hcode hseed).OneStepEvent before after)
    (hbefore : (simulator code hcode hseed).Producible before)
    {history : SourceHistory code hcode hseed after} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw)
    (hTravel : ∀ (src : history.NonseedOccurrence) (context : ReceiverContext code)
      (index : Fin (context.cdMoves hcode hseed).length),
      (ancestry.registration src).source = .receiver context (.cd index) →
      TravelOrigin ancestry src context.original.bits →
      SourceEncoded code hcode hseed before context)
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
    (code.system hcode).CanAttach alpha x tile := by
  have hsource := sourceEncoded_of code hcode hseed hbefore ancestry hTravel
  refine first_decode_of_take_auth code hcode hseed htemp valid hclass hseedNo hnoSeed event
    hbefore ancestry (fun src context index hsrc => ?_)
    (takeAuthAt_of code hcode hseed hclass hbefore event ancestry hsource) x tile h0 h1 alpha hα
  obtain ⟨p, s, hEnc, -⟩ := hsource src context index hsrc
  exact siteBitsZero_of_encodes code hcode context hEnc

#print axioms encodes_site_zero
#print axioms siteBitsZero_of_encodes
#print axioms seed_sourceEncoded
#print axioms sourceEncoded_of
#print axioms takeAuthAt_of
#print axioms first_decode_of_residuals

end Tile.Construction.Take.Auth
