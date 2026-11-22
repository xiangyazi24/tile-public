/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Take.Address
import Tile.Construction.Invariant.ParentPresent
import Tile.Construction.Select.Sites

/-!
# First-decode legality for one event, from three event-local hypotheses

`docs/r5-m1m2-proof.md` §3.3 and an earlier draft FIRST-DECODE §§3–4.  The generic theorem
`Tile.Construction.Native.CommitLegal.commitLegal_of_layout` assumes its seed, take-last and
authentication premises for **every** producible state and event.  The field `first_decode_legality`
fixes one event `before → after` and supplies an authenticated ancestry of a history of `after`
only.  This file localizes the generic argument to that one event:

* `SeedCentreFresh L event`: the event does not newly place a seed-classified tile at the
  centre offset of its block (seed-centre case);
* `TakeLastAt L before`: in the BEFORE state, every in-range TAKE has an occupied centre and,
  under a centre gating its side, occupied earlier stations and a ready entry (claim-centre,
  late-pass and late-entry cases);
* `TakeAuthAt L slice event`: authentication at this event's SELECT take (TAKE case).

`canAttach_of_event` (generic) and `first_decode_of_event` (for S*, R′ in the exact form of
the field's conclusion) derive the legal target attachment from these three hypotheses.
For the positional layout `TakeLastAt` reduces to `TakeLastPositionalAt` (no entry clause).

## Statements requested from the classification lane (C)

`TakeClassification` and `NoSeedCentreBirth` below are the exact statements the remaining
cases consume from `Tile.Construction.Take.Classification.lean`.  They are definitions here, not
assumptions of any theorem in this file.
-/

set_option autoImplicit false

namespace Tile.Construction.Invariant.FirstDecodeLocal

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Native.CommitDecoder
open Tile.Construction.Native.CommitLegal
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-! ## 0. The statements requested from the classification lane -/

/-- **(C) TAKE classification.**  In every authenticated history, a nonseed occurrence whose
tile is a prime TAKE tile of decoder side `d` is registered as an even SELECT station on the
installed side `sideIdx d` whose current row is the semantic TAKE. -/
def TakeClassification (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) (child : history.NonseedOccurrence)
    (d : Fin 4) (k : Nat),
    Tile.Construction.Take.Prime.TakePrime (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k
        (history.placement child).tile →
    ∃ (role : SelectStationRole)
        (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice ∧
      role.IsTake ∧ role.odd = false ∧ role.side = Tile.Construction.Seed.MacroSeedLane.sideIdx d

/-- **(C) No seed-centre birth.**  No nonseed occurrence of an authenticated history carries
a tile that the prime decoder's seed table classifies. -/
def NoSeedCentreBirth (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}
    (_ancestry : AuthenticatedAncestry raw) (child : history.NonseedOccurrence),
    (Tile.Construction.Take.PrimeLayout.primeDecodeTables code hcode hseed).seedOf
        (history.placement child).tile =
      none

/-! ## 1. The generic event-local argument -/

section Generic

variable {SL : Type} [DecidableEq SL] {scale : ℕ+} {Side : Type}
  {code : CanonicalTargetCode 2} (hcode : code.Valid)
  (S : System 3 SL)
  (L : CommitLayout (Blocks.Offset 3 scale) (TileType 3 (GluePort SL)) Side
    (TileType 2 (GluePort code.Label)))

/-- The event places no seed-classified tile at the centre offset of its block. -/
def SeedCentreFresh {before after : S.State} (event : S.OneStepEvent before after) : Prop :=
  Blocks.offset scale event.position = L.center → L.seedOf event.tile = none

/-- `TakeLast` at the one state `st`. -/
def TakeLastAt (st : S.State) : Prop :=
  ∀ (b : Position 3) (d : Side) (k : ℕ) (τ : TileType 3 (GluePort SL)),
    k < L.entryCount d →
    Blocks.extract scale st.1 b (L.station d k) = some τ → L.IsTake d k τ →
      (∃ σ, Blocks.extract scale st.1 b L.center = some σ) ∧
      ∀ σ, Blocks.extract scale st.1 b L.center = some σ → L.sideOf σ = some d →
        (∀ j < k, ∃ ρ, Blocks.extract scale st.1 b (L.station d j) = some ρ) ∧
        EntryReady L d k (Blocks.extract scale st.1 b)

/-- `TakeLastPositional` at the one state `st`. -/
def TakeLastPositionalAt (st : S.State) : Prop :=
  ∀ (b : Position 3) (d : Side) (k : ℕ) (τ : TileType 3 (GluePort SL)),
    k < L.entryCount d →
    Blocks.extract scale st.1 b (L.station d k) = some τ → L.IsTake d k τ →
      (∃ σ, Blocks.extract scale st.1 b L.center = some σ) ∧
      ∀ σ, Blocks.extract scale st.1 b L.center = some σ → L.sideOf σ = some d →
        ∀ j < k, ∃ ρ, Blocks.extract scale st.1 b (L.station d j) = some ρ

/-- `TakeAuthenticated` at the one event `event`. -/
def TakeAuthAt (slice : Blocks.SliceEmbedding 2 3) {before after : S.State}
    (event : S.OneStepEvent before after) : Prop :=
  ∀ (q : Position 2) (d : Side) (k : ℕ) (t : TileType 2 (GluePort code.Label)),
    Tile.Blocks.ownerBlock scale event = slice.embed q →
    SelectBirth L (Blocks.extract scale before.1 (slice.embed q))
      (Blocks.offset scale event.position) event.tile d k →
    L.entry d k (Blocks.extract scale before.1 (slice.embed q)) = some t →
      ∃ (e : Direction 2) (u : TileType 2 (GluePort code.Label)),
        (L.toRepresentation (targetDim := 2)).represented slice before.1
          (Position.translate e.step q) = some u ∧
          t ∈ Tile.Construction.Encoding.SideEncoder.bindingSet code hcode u e

/-- **The first-decode classifier for one event.**  Separation, entry stability at the
take station and the three event-local hypotheses give a legal target attachment of the
newly decoded tile.  This is `commitLegal_of_layout` with every premise used only at the
given event and its BEFORE state. -/
theorem canAttach_of_event (slice : Blocks.SliceEmbedding 2 3)
    (hsep : Separated L) (hstable : EntryStableAtStation L)
    {before after : S.State} (event : S.OneStepEvent before after)
    (hseed : SeedCentreFresh S L event) (hframe : TakeLastAt S L before)
    (hauth : TakeAuthAt hcode S L slice event)
    (htemp : code.temperature = 1)
    (alpha : (code.system hcode).State)
    (hα : alpha.1 = (L.toRepresentation (targetDim := 2)).represented slice before.1)
    (q : Position 2) (tile : TileType 2 (GluePort code.Label))
    (howner : Tile.Blocks.ownerBlock scale event = slice.embed q)
    (h0 : L.decode (Blocks.extract scale before.1 (Tile.Blocks.ownerBlock scale event)) = none)
    (h1 : L.decode (Blocks.extract scale after.1 (Tile.Blocks.ownerBlock scale event)) =
        some tile) :
    (code.system hcode).CanAttach alpha q tile := by
  classical
  set b := Tile.Blocks.ownerBlock scale event with hb
  set c := Blocks.extract scale before.1 b with hc
  set x := Blocks.offset scale event.position with hx
  have hvac : c x = none := by
    simpa only [hc, hx, hb, Tile.Blocks.ownerBlock] using
      (Blocks.extract_address scale before.1 event.position).trans event.canAttach.2.1
  have hext : Blocks.extract scale after.1 b = c.place x event.tile :=
    Tile.Blocks.extract_ownerBlock scale event
  have h1' : L.decode (c.place x event.tile) = some tile := by
    rw [← hext]; exact h1
  rcases FirstDecode.firstDecode_cases L hvac h0 h1' with
    ⟨hxc, hs⟩ | ⟨hxc, _hs, d, k, _hd, hk, _he⟩ | ⟨hxc, σ, d, k, hcen, hs, hd, hk, he, hcase⟩
  · -- seed centre: excluded at this event
    exfalso
    rw [hseed hxc] at hs
    exact absurd hs (by simp)
  · -- claim centre: the take at station `k` predates the centre
    exfalso
    obtain ⟨hlt, ⟨ρ, hρ, htake⟩, _⟩ := hk
    have hne : L.station d k ≠ x := by
      rw [hxc]; exact hsep.station_ne_center d k hlt
    rw [Configuration.place_of_ne _ _ hne] at hρ
    obtain ⟨⟨σ, hσ⟩, _⟩ := hframe b d k ρ hlt hρ htake
    have : c L.center = some σ := hσ
    rw [show L.center = x from hxc.symm, hvac] at this
    exact absurd this (by simp)
  · have hlt : k < L.entryCount d := hk.1
    rcases hcase with ⟨hxs, htake⟩ | ⟨⟨ρ, hρ, htake⟩, j, hj, hxj⟩ | ⟨hkc, hec⟩
    · -- the SELECT take
      have hbirth : SelectBirth L (Blocks.extract scale before.1 (slice.embed q))
          (Blocks.offset scale event.position) event.tile d k := by
        rw [← howner]
        refine ⟨⟨σ, hcen, hs, hd⟩, hxs, hlt, htake, fun j hj => ?_⟩
        obtain ⟨σj, hσj, hp⟩ := hk.2.2 j hj
        have hne : L.station d j ≠ x := by
          rw [hxs]; exact hsep.station_ne_station d j k hj hlt
        rw [Configuration.place_of_ne _ _ hne] at hσj
        exact ⟨σj, hσj, hp⟩
      have hentry : L.entry d k (Blocks.extract scale before.1 (slice.embed q)) =
          some tile := by
        rw [← howner, ← he, hxs]
        exact (hstable d k c event.tile hlt).symm
      obtain ⟨e, u, hu, hmem⟩ := hauth q d k tile howner hbirth hentry
      obtain ⟨hstock, hbond⟩ := Tile.Construction.Encoding.SideEncoder.bindingSet_spec code hcode u
          e tile hmem
      refine canAttach_of_neighbour alpha q tile u e hstock htemp ?_ ?_ hbond
      · show alpha.1 q = none
        rw [hα]
        show L.decode (Blocks.extract scale before.1 (slice.embed q)) = none
        rw [← howner]; exact h0
      · rw [hα]; exact hu
    · -- late pass: the take at `k` was there while station `j < k` was vacant
      exfalso
      obtain ⟨_, hrest⟩ := hframe b d k ρ hlt hρ htake
      obtain ⟨hρj, _⟩ := hrest σ hcen hd
      obtain ⟨ρj', hρj'⟩ := hρj j hj
      have : c (L.station d j) = some ρj' := hρj'
      rw [← hxj, hvac] at this
      exact absurd this (by simp)
    · -- late entry: the entry was ready at the take, so it cannot change now
      exfalso
      obtain ⟨_, ⟨ρ, hρ, htake⟩, _⟩ := hkc
      obtain ⟨_, hrest⟩ := hframe b d k ρ hlt hρ htake
      obtain ⟨_, hready⟩ := hrest σ hcen hd
      have := hready x event.tile hvac
      rw [he, hec] at this
      exact absurd this (by simp)

/-- The positional take-last chronology at one state gives `TakeLastAt` when every entry
ignores the block content. -/
theorem takeLastAt_of_positional (hentry : ∀ d k c c', L.entry d k c = L.entry d k c')
    (st : S.State) (h : TakeLastPositionalAt S L st) : TakeLastAt S L st := by
  intro b d k τ hk hτ htake
  obtain ⟨hc, hrest⟩ := h b d k τ hk hτ htake
  exact ⟨hc, fun σ hσ hd => ⟨hrest σ hσ hd, fun _ _ _ => hentry _ _ _ _⟩⟩

end Generic

/-! ## 2. The field's conclusion for one event of S* -/

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

/-- The prime positional layout L′ of S*. -/
noncomputable abbrev layoutStar := Tile.Construction.Platform.Construction.layout code hcode hseed 0
    []

/-- L′ is separated. -/
theorem layoutStar_separated : Separated (layoutStar code hcode hseed) := by
  rw [layoutStar, Tile.Construction.Platform.Construction.layout_eq_positional]
  exact Tile.Construction.Select.Sites.layoutSeparated code code.tiles.length _ _ _ _ _

/-- L′'s entry ignores the block content. -/
theorem layoutStar_entry (d : Fin 4) (k : Nat)
    (c c' : Configuration (Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale
        code.tiles.length))
      (TileType 3 (GluePort String))) :
    (layoutStar code hcode hseed).entry d k c = (layoutStar code hcode hseed).entry d k c' := by
  rw [layoutStar, Tile.Construction.Platform.Construction.entry_eq,
      Tile.Construction.Platform.Construction.entry_eq]

/-- **First-decode legality for one event of S***, in the exact form of the conclusion of
`first_decode_legality`, from the three event-local hypotheses. -/
theorem first_decode_of_event (htemp : code.temperature = 1)
    {before after : (simulator code hcode hseed).State}
    (event : (simulator code hcode hseed).OneStepEvent before after)
    (hseedc : SeedCentreFresh (simulator code hcode hseed) (layoutStar code hcode hseed) event)
    (hframe : TakeLastPositionalAt (simulator code hcode hseed) (layoutStar code hcode hseed)
      before)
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
    (code.system hcode).CanAttach alpha x tile := by
  have hR : representation code hcode hseed =
      (layoutStar code hcode hseed).toRepresentation (targetDim := 2) :=
    Tile.Construction.Platform.Construction.representation_eq code hcode hseed 0 []
  rw [hR] at h0 h1 hα
  have howner : Tile.Blocks.ownerBlock (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      event =
      Tile.Construction.Encoding.GridLayout.slice.embed x := by
    refine (Tile.Blocks.changed_represented_maps_to_ownerBlock
        (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      ((layoutStar code hcode hseed).toRepresentation (targetDim := 2))
          Tile.Construction.Encoding.GridLayout.slice
      event x ?_).symm
    rw [h0, h1]; simp
  have h0' : (layoutStar code hcode hseed).decode
      (Blocks.extract _ before.1 (Tile.Blocks.ownerBlock
          (Tile.Construction.Model.Repr.blockScale code.tiles.length) event)) =
        none := by
    rw [howner]; exact h0
  have h1' : (layoutStar code hcode hseed).decode
      (Blocks.extract _ after.1 (Tile.Blocks.ownerBlock (Tile.Construction.Model.Repr.blockScale
          code.tiles.length) event)) =
        some tile := by
    rw [howner]; exact h1
  exact canAttach_of_event hcode (simulator code hcode hseed) (layoutStar code hcode hseed)
    Tile.Construction.Encoding.GridLayout.slice (layoutStar_separated code hcode hseed)
    (fun d k c τ _ => layoutStar_entry code hcode hseed d k _ _) event hseedc
    (takeLastAt_of_positional (simulator code hcode hseed) (layoutStar code hcode hseed)
      (layoutStar_entry code hcode hseed) before hframe)
    hauth htemp alpha hα x tile howner h0' h1'

#print axioms canAttach_of_event
#print axioms takeLastAt_of_positional
#print axioms layoutStar_separated
#print axioms layoutStar_entry
#print axioms first_decode_of_event

end Tile.Construction.Invariant.FirstDecodeLocal
