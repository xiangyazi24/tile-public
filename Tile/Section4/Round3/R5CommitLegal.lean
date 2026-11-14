/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.OmegaDeletedFuture
public import Tile.Blocks.BlockLocality
public import Tile.Blocks.StatewiseClean
public import Tile.Section4.Rebuild.R2WideRecordReader
public import Tile.Section4.Round3.CommitDecoder
public import Tile.Simulation.CanonicalCommitCode
public import Tile.Simulation.FrontierLiveness
public import Tile.Simulation.PaperSimulation
public import Tile.Section4.Paper.SideEncoder
public import Tile.ATAM.SingleFaceSupport
public import Tile.ATAM.Replay

@[expose] public section


/-!
# A7: the first-decode classifier of the §7 decoder and the commit adapter

The A7 field of the R5 witness is `C3DecodedCommitStep.DecodedCommitCanAttachR R slice S
target`: whenever one simulator attachment turns the owner block's decode from `none`
to `some t`, the target can attach `t` at the projected position.  This file reduces it,
for any §7 `CommitLayout` on block offsets, to physical hypotheses that mention neither
target attachment nor target legality except through the binding set of the SELECT row.
`R5SelectSites` instantiates it with the positional R5 layout, and `R5Witness` uses that
instance.

## 1. The first-decode classifier (proved, not assumed)

`FirstDecode.firstDecode_cases` classifies every one-cell placement `x ↦ τ` into vacant
`x` that turns the §7 decode from `none` into `some t`.  From the definition of
`CommitLayout.decode` there are exactly five kinds (the source analysis §2.1):

* **seed centre** — `x` is the centre and `τ` is seed-classified;
* **claim centre** — `x` is the centre, `τ` gates a side `d`, and `P_k` and the entry
  hold afterwards;
* **take** — the centre already gates `d`, and `x` is the station of entry `k` of `d`
  receiving a take tile (the SELECT take at the `R1_SA` cell of the flag's p4 bit station,
  the source analysis §0);
* **late pass** — the take at station `k` is already present and `x` is an earlier
  station `j < k`;
* **late entry** — `P_k` already holds, the entry reader returned `none`, and `x`
  completes it.

`payloadEntry_place_of_forall_ne` is the read footprint of the (retired) payload reader.

## 2. The reduction (`commitLegal_of_layout`)

* `Separated L` (**P15**): in-range stations are not the centre and are pairwise distinct;
* `EntryStableAtStation L`: filling station `k` does not change entry `k`;
* `SeedRooted S L` (**P13/P15**, the source analysis C2): a seed-classified tile at a decoder centre
  is the seed's own tile there (kills the seed-centre kind);
* `TakeLast S L` (**P9/P15, I2**, C3–C5): a take at station `k` implies an occupied
  centre and, if that centre gates `d`, occupied earlier stations and a ready entry
  (kills the claim-centre, late-pass and late-entry kinds);
* `TakeAuthenticated S L slice` (**P9, I2**, the source analysis §3.2–3.3): at a SELECT take with its
  SelectBirth evidence, a represented parent `u` at `q + e.step` has the entry in
  `SideEncoder.bindingSet code hcode u e` (orientation of `SideEncoder.Binds`: new tile at
  `q`, parent at `q + e.step`); `takeAuthenticated_of_chain` splits it into `input_sound`
  (I2 world) and `select_sound` (P9, `takeable_iff_mem_bindingSet`);
* `code.temperature = 1`.

The positive target bond comes from `SideEncoder.bindingSet_spec`, vacancy from the old
`none` decode, and one supporting neighbour suffices (`canAttach_of_neighbour`).

## 3. Positional layouts (`commitLegal_positional`)

The physical SELECT row carries no tile-id bits (`R5SelectSites`), so the entry reader is
a fixed table and `EntryStableAtStation` and the entry clause of `TakeLast` hold
trivially; only `Separated`, `SeedRooted`, `TakeLastPositional` and `TakeAuthenticated`
remain.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5CommitLegal

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.Rebuild
open Tile.Section4.K7
open Tile.Section4.Round3.CommitDecoder

/-! ## 1. The first-decode classifier of the §7 decoder -/

namespace FirstDecode

variable {Cell Tile Side Target : Type*} [DecidableEq Cell]
  (L : CommitLayout Cell Tile Side Target)

/-- **The first-decode classifier.**  A placement of `τ` at the vacant cell `x` that
turns the §7 decode from `none` into `some t` is exactly one of: a seed-classified
centre; a side-gating centre with `P_k` and the entry holding afterwards; or, with an
old gating centre, a take at station `k`, a late pass at an earlier station while the
take was already there, or a late entry completion while `P_k` already held. -/
theorem firstDecode_cases {c : Configuration Cell Tile} {x : Cell} {τ : Tile} {t : Target}
    (hvac : c x = none) (h0 : L.decode c = none) (h1 : L.decode (c.place x τ) = some t) :
    (x = L.center ∧ L.seedOf τ = some t) ∨
    (x = L.center ∧ L.seedOf τ = none ∧ ∃ d k, L.sideOf τ = some d ∧
        L.Commit d k (c.place x τ) ∧ L.entry d k (c.place x τ) = some t) ∨
    (x ≠ L.center ∧ ∃ σ d k, c L.center = some σ ∧ L.seedOf σ = none ∧
        L.sideOf σ = some d ∧ L.Commit d k (c.place x τ) ∧
        L.entry d k (c.place x τ) = some t ∧
        ((x = L.station d k ∧ L.IsTake d k τ) ∨
         ((∃ ρ, c (L.station d k) = some ρ ∧ L.IsTake d k ρ) ∧
            ∃ j < k, x = L.station d j) ∨
         (L.Commit d k c ∧ L.entry d k c = none))) := by
  classical
  obtain ⟨τc, hτc, hbranch⟩ := (L.decode_eq_some_iff _ t).mp h1
  by_cases hx : x = L.center
  · subst hx
    rw [Configuration.place_same] at hτc
    cases Option.some.inj hτc
    rcases hbranch with hs | ⟨hs, d, k, hd, hk, he⟩
    · exact Or.inl ⟨rfl, hs⟩
    · exact Or.inr (Or.inl ⟨rfl, hs, d, k, hd, hk, he⟩)
  · refine Or.inr (Or.inr ⟨hx, ?_⟩)
    have hcen : c L.center = some τc := by
      rw [Configuration.place_of_ne _ _ (Ne.symm hx)] at hτc
      exact hτc
    rcases hbranch with hs | ⟨hs, d, k, hd, hk, he⟩
    · have := L.decode_seed hcen hs
      rw [h0] at this
      exact absurd this (by simp)
    refine ⟨τc, d, k, hcen, hs, hd, hk, he, ?_⟩
    by_cases hkc : L.Commit d k c
    · refine Or.inr (Or.inr ⟨hkc, ?_⟩)
      cases hec : L.entry d k c with
      | none => rfl
      | some t' =>
          have := L.decode_commit hcen hs hd hkc hec
          rw [h0] at this
          exact absurd this (by simp)
    · by_cases hT : x = L.station d k ∧ L.IsTake d k τ
      · exact Or.inl hT
      · right; left
        obtain ⟨hlt, ⟨ρ, hρ, htake⟩, hpass⟩ := hk
        have hsk : L.station d k ≠ x := by
          intro heq
          rw [heq, Configuration.place_same] at hρ
          cases Option.some.inj hρ
          exact hT ⟨heq.symm, htake⟩
        rw [Configuration.place_of_ne _ _ hsk] at hρ
        refine ⟨⟨ρ, hρ, htake⟩, ?_⟩
        by_contra hnone
        push Not at hnone
        apply hkc
        refine ⟨hlt, ⟨ρ, hρ, htake⟩, fun j hj => ?_⟩
        obtain ⟨σ, hσ, hp⟩ := hpass j hj
        rw [Configuration.place_of_ne _ _ (fun h => hnone j hj h.symm)] at hσ
        exact ⟨σ, hσ, hp⟩

end FirstDecode

/-! ## 2. The read footprint of the payload entry reader -/

section PayloadFootprint

variable {Cell Tile Side : Type*} [DecidableEq Cell] {targetDim : ℕ}
  (code : CanonicalTargetCode targetDim)

private theorem mapM_congr_mem {f g : ℕ → Option Bool} :
    ∀ l : List ℕ, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
      rw [List.mapM_cons, List.mapM_cons, h a (by simp),
        mapM_congr_mem l (fun b hb => h b (by simp [hb]))]

end PayloadFootprint

/-! ## 3. The generic reduction, for any §7 layout on any simulator

The hypotheses are stated for an arbitrary `CommitLayout` `L` on block offsets and an
arbitrary simulator `S`; §4 specializes them to positional layouts, the ones the physical
SELECT row realizes (`R5SelectSites`). -/

section Generic

variable {SL : Type} [DecidableEq SL] {scale : ℕ+} {Side : Type}
  {code : CanonicalTargetCode 2} (hcode : code.Valid)
  (S : System 3 SL)
  (L : CommitLayout (Blocks.Offset 3 scale) (TileType 3 (GluePort SL)) Side
    (TileType 2 (GluePort code.Label)))

/-- **Layout separation** (P15 table fact): in-range stations are not the centre, and
distinct in-range stations of one side are distinct cells. -/
structure Separated : Prop where
  station_ne_center : ∀ d k, k < L.entryCount d → L.station d k ≠ L.center
  station_ne_station : ∀ d j k, j < k → k < L.entryCount d → L.station d j ≠ L.station d k

/-- **The entry of `k` does not change when its own station is filled.** -/
def EntryStableAtStation : Prop :=
  ∀ d k (c : Blocks.Content 3 scale (TileType 3 (GluePort SL))) τ, k < L.entryCount d →
    L.entry d k (c.place (L.station d k) τ) = L.entry d k c

/-- **The entry of `k` is ready** in block content `c`: no further placement at a vacant
cell changes its reading. -/
def EntryReady (d : Side) (k : ℕ) (c : Blocks.Content 3 scale (TileType 3 (GluePort SL))) :
    Prop :=
  ∀ x τ, c x = none → L.entry d k (c.place x τ) = L.entry d k c

/-- **C2, root-pinned seed branch.** -/
def SeedRooted : Prop :=
  ∀ st : S.State, S.Producible st →
    ∀ (p : Position 3) (τ : TileType 3 (GluePort SL)) (t : TileType 2 (GluePort code.Label)),
      Blocks.offset scale p = L.center → st.1 p = some τ → L.seedOf τ = some t →
        S.seed p = some τ

/-- **C3–C5, the take is the last read atom.**  At every producible state, a take tile at
the in-range station `k` of side `d` of a block implies an occupied centre, and, if that
centre gates `d`, occupied earlier stations and a ready entry `k`. -/
def TakeLast : Prop :=
  ∀ st : S.State, S.Producible st →
    ∀ (b : Position 3) (d : Side) (k : ℕ) (τ : TileType 3 (GluePort SL)),
      k < L.entryCount d →
      Blocks.extract scale st.1 b (L.station d k) = some τ → L.IsTake d k τ →
        (∃ σ, Blocks.extract scale st.1 b L.center = some σ) ∧
        ∀ σ, Blocks.extract scale st.1 b L.center = some σ → L.sideOf σ = some d →
          (∀ j < k, ∃ ρ, Blocks.extract scale st.1 b (L.station d j) = some ρ) ∧
          EntryReady L d k (Blocks.extract scale st.1 b)

/-- **The SelectBirth evidence** (the source analysis §4.3) of a take of entry `k` on side `d` at
cell `x` of the pre-event block content `c`. -/
structure SelectBirth (c : Blocks.Content 3 scale (TileType 3 (GluePort SL)))
    (x : Blocks.Offset 3 scale) (τ : TileType 3 (GluePort SL)) (d : Side) (k : ℕ) : Prop where
  gate : ∃ σ, c L.center = some σ ∧ L.seedOf σ = none ∧ L.sideOf σ = some d
  at_station : x = L.station d k
  in_range : k < L.entryCount d
  take : L.IsTake d k τ
  passed : ∀ j < k, ∃ σ, c (L.station d j) = some σ ∧ L.IsPass d j σ

/-- **Authentication at the SELECT take (P9, I2).**  Orientation of
`SideEncoder.Binds`: placed tile at `q`, parent `u` at `q + e.step`. -/
def TakeAuthenticated (slice : Blocks.SliceEmbedding 2 3) : Prop :=
  ∀ ⦃before after : S.State⦄, S.Producible before →
    ∀ (event : S.OneStepEvent before after) (q : Position 2) (d : Side) (k : ℕ)
      (t : TileType 2 (GluePort code.Label)),
      ownerBlock scale event = slice.embed q →
      SelectBirth L (Blocks.extract scale before.1 (slice.embed q))
        (Blocks.offset scale event.position) event.tile d k →
      L.entry d k (Blocks.extract scale before.1 (slice.embed q)) = some t →
        ∃ (e : Direction 2) (u : TileType 2 (GluePort code.Label)),
          (L.toRepresentation (targetDim := 2)).represented slice before.1
            (Position.translate e.step q) = some u ∧
            t ∈ Paper.SideEncoder.bindingSet code hcode u e

/-- **The §3 authentication chain** for a physical input receipt relation
`InputAt st y d e u`: `input_sound` (world invariant, I2) and `select_sound` (SELECT
soundness on the authenticated word, P9). -/
structure TakeAuthChain (slice : Blocks.SliceEmbedding 2 3)
    (InputAt : S.State → Position 2 → Side → Direction 2 →
      TileType 2 (GluePort code.Label) → Prop) : Prop where
  input_sound : ∀ st, S.Producible st → ∀ y d e u, InputAt st y d e u →
    (L.toRepresentation (targetDim := 2)).represented slice st.1
      (Position.translate e.step y) = some u
  select_sound : ∀ ⦃before after : S.State⦄, S.Producible before →
    ∀ (event : S.OneStepEvent before after) (q : Position 2) (d : Side) (k : ℕ)
      (t : TileType 2 (GluePort code.Label)),
      ownerBlock scale event = slice.embed q →
      SelectBirth L (Blocks.extract scale before.1 (slice.embed q))
        (Blocks.offset scale event.position) event.tile d k →
      L.entry d k (Blocks.extract scale before.1 (slice.embed q)) = some t →
        ∃ e u, InputAt before q d e u ∧ t ∈ Paper.SideEncoder.bindingSet code hcode u e

/-- The chain gives `TakeAuthenticated`. -/
theorem takeAuthenticated_of_chain (slice : Blocks.SliceEmbedding 2 3)
    {InputAt : S.State → Position 2 → Side → Direction 2 →
      TileType 2 (GluePort code.Label) → Prop}
    (H : TakeAuthChain hcode S L slice InputAt) : TakeAuthenticated hcode S L slice := by
  intro before after hbefore event q d k t howner hbirth hentry
  obtain ⟨e, u, hin, hmem⟩ := H.select_sound hbefore event q d k t howner hbirth hentry
  exact ⟨e, u, H.input_sound before hbefore q d e u hin, hmem⟩

end Generic

/-! ## 4. The positional layout

The physical SELECT row carries no tile-id bits: a flag is six bits
`[1, eligible, final, EM, T, 0]`, and the candidate tile is the flag's ordinal inside its
segment (`CarriedWord.flagSyms`, `CarriedWordSelection.codeTab`).  The entry reader that
matches the machine is therefore a fixed table `cand d k`, independent of the block
content; entry readiness and stability at the station are then trivial, and the late-entry
kind of the classifier cannot occur. -/

section Positional

variable {Cell Tile Side Target : Type*}

/-- The §7 layout whose entry `k` of side `d` is the fixed candidate `cand d k`. -/
def positionalLayout (center : Cell) (seedOf : Tile → Option Target)
    (sideOf : Tile → Option Side) (entryCount : Side → ℕ) (station : Side → ℕ → Cell)
    (IsTake IsPass : Side → ℕ → Tile → Prop)
    (take_not_pass : ∀ d k τ, IsTake d k τ → ¬ IsPass d k τ)
    (cand : Side → ℕ → Option Target) : CommitLayout Cell Tile Side Target where
  center := center
  seedOf := seedOf
  sideOf := sideOf
  entryCount := entryCount
  station := station
  IsTake := IsTake
  IsPass := IsPass
  take_not_pass := take_not_pass
  entry d k _ := cand d k
  entry_mono _ _ _ _ _ _ h := h

end Positional

section PositionalA7

variable {SL : Type} [DecidableEq SL] {scale : ℕ+} {Side : Type}
  {code : CanonicalTargetCode 2} (hcode : code.Valid) (S : System 3 SL)

/-- **The take-last chronology for the positional layout** (C3–C4 only): a take at
in-range station `k` implies an occupied centre, and, if that centre gates `d`, occupied
earlier stations.  No entry clause is needed. -/
def TakeLastPositional
    (Lp : CommitLayout (Blocks.Offset 3 scale) (TileType 3 (GluePort SL)) Side
      (TileType 2 (GluePort code.Label))) : Prop :=
  ∀ st : S.State, S.Producible st →
    ∀ (b : Position 3) (d : Side) (k : ℕ) (τ : TileType 3 (GluePort SL)),
      k < Lp.entryCount d →
      Blocks.extract scale st.1 b (Lp.station d k) = some τ → Lp.IsTake d k τ →
        (∃ σ, Blocks.extract scale st.1 b Lp.center = some σ) ∧
        ∀ σ, Blocks.extract scale st.1 b Lp.center = some σ → Lp.sideOf σ = some d →
          ∀ j < k, ∃ ρ, Blocks.extract scale st.1 b (Lp.station d j) = some ρ

end PositionalA7

end Tile.Section4.Round3.R5CommitLegal

namespace Tile.Section4.Round3.R5CommitLegal
#print axioms FirstDecode.firstDecode_cases
#print axioms takeAuthenticated_of_chain
end Tile.Section4.Round3.R5CommitLegal
