/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SelectSites
public import Tile.Section4.Round3.CarriedWordSelection
public import Tile.Section4.Round3.MacroSeedR5Program
public import Tile.Section4.Round3.R5CodeBuilderSeedDecoder
public import Tile.Section4.Round3.R5NativeSeedFieldsAllCode

@[expose] public section


/-!
# `take_authenticated` for the native all-code R5 data (A7 authentication; BOARD P9, I2)

The field

  `take_authenticated : R5CommitLegal.TakeAuthenticated hcode data.simulator data.layout
    Paper.GridLayout.slice`

of `R5Witness.R5Residuals` is worked here top-down for the concrete native data

  `ND code hcode hseed scalePred decoder = R5NativeSeedFieldsAllCode.nativeSeedData …`

(every valid singleton-seed code, every scale predecessor and decoder list), following the
field-6 analogue `R5TakeLastNative`.  The native layout is positional
(`R5CommitLegal.positionalLayout`): entry `k` of every side is the fixed candidate
`R5SelectSites.cand code n d k`, i.e. tile `k % n` of the code for an in-range site
`k < 4n²` (`n = |T|`).  Site `k` is flag `j = k % n` of segment `s = ⌊k/n⌋ mod 4` of record
`r = ⌊k/4n⌋ + 1` of the carried word (`R5SelectSites`, *The site formula*).

## The chain

```
TakeAuthenticated (all producible `before`, omega limits included)
  ⇔ TakeAuthenticatedFinite                       [takeAuthenticated_iff_finite, generic]
  ⇔ TakeAuthenticatedCore  (finitely produced `before ≠ seed`, target cell `q ≠ y₀`)
                                                  [takeAuthenticated_native_iff, native]
  ⇐ FlagTakeable ∧ LiveParent                     [core_of_site, generic positional]
```

* The omega step is `R5OmegaAdapters.takeAuthenticated_of_finite` (proved, generic); the
  converse is immediate, so the finite form is *equivalent* to the field.
* **Seed case** (proved here for every valid code and every `n`): no SELECT take is ever
  born in the seed block `y₀`, at any producible state (its centre holds the `SEEDC` tile
  for ever, and `seedOf SEEDC = some t₀`, while `SelectBirth` demands a centre with
  `seedOf = none`); and no SELECT take is born out of the seed state itself in any block
  (every other block's centre is vacant in the seed: the centre census
  `MacroSeedR5Decode.SeedCentreCensus`, built here for the native data from
  `MacroSeedR5Program.census_r5`).  Hence the field is exactly its *core*: finitely
  produced `before` other than the seed, and target cells other than `y₀`.
* **Site reduction** (`core_of_site`): for a positional layout with entry table `cand`,
  the core follows from two event-local premises with the same hypotheses
  (finitely produced `before ≠ seed`, `q ≠ y₀`, a `SelectBirth` of site `k` on side `d`,
  `k < 4n²`):
  1. `FlagTakeable` — flag `k` of the code's carried word is takeable:
     `(codeTab code hcode (k/4n + 1) (siteSeg n k))[k % n]? = some m` with `m ≠ Mark.n`;
  2. `LiveParent` — the parent of `q` across the segment's direction is the record's tile:
     `represented before (q + segDir (siteSeg n k)) = some u` with
     `u = decodeTile code.tiles[k/4n]`.
  Then `CarriedWordSelection.takeable_iff_mem_bindingSet` puts the entry `tile (k % n)`
  in `bindingSet u (segDir s)`, which is the conclusion of the field with
  `e = segDir s`.  This is a tight reduction, not an iff: the field lets `e` and `u` be
  chosen freely, the premises name them.

## What is proved here (unconditional)

* `takeAuthenticated_iff_finite` (generic): field ⇔ finite form.
* `core_of_takeAuthenticated`, `takeAuthenticatedFinite_of_core` (generic, given the two
  seed facts): field ⇔ core.
* `native_census`: the centre census of the native seed, every valid code, every `n`.
* `native_seedBlock_noBirth`, `native_seedState_noBirth`: the two seed facts for `ND`.
* `takeAuthenticated_native_iff`: for `ND`, the field is exactly `TakeAuthenticatedCore`.
* `core_of_site` (generic positional) and `takeAuthenticated_native`: the field for `ND`
  from `FlagTakeable ∧ LiveParent`.

## Open (exact statements: `FlagTakeable`, `LiveParent` at `ND`)

1. **`FlagTakeable` — SELECT ABI lane (an earlier draft; stock label classification).**  Why true:
   along a declared physical SELECT run on a delivered code word with LIVE segment
   `(p, s)` and a schedule selecting `j`, the commit cell of site `(r, s', j')` holds a take
   tile iff `(r, s', j') = (p, s, j)`, and flag `j` of the LIVE segment is takeable
   (`R5SelectTakeAll.select_take_sites_T`, all eight BF tables; `selRun_taken`).  What is
   missing is that every `SourceWrite d true` tile born at a station cell of a finitely
   produced native state *is* the commit tile of such a run: the converse of
   `R5NativeSelectClassifier.commitTile_mem_source` (every platform tile with the frame-`d`
   store label and written bit `1` is a SELECT commit tile of a BF table of side `d`), plus
   the window transport of `R5SelectTakeAll.SelectJobFact` to `(b, d)`.  The flag's
   takeability then is a property of the *code word* (`codeTab`), once the delivered word
   is the code's word (`CarriedWordSelection.codeContent`).
2. **`LiveParent` — world / native program transport lane (I2).**  Why true: the LIVE
   segment `(p, s)` of the word delivered to the block of `q` is written by the parent's
   OUT on its exit side (`R5WordCodec.outSide_neg_exit`), the parent's record is `p`, and
   the parent sits one `segDir s` step from `q` (orientation fixed 2026-09-29 in
   `CarriedWordSelection`); the parent's decode is committed before its OUT runs, hence
   `represented before (q + segDir s) = some (recTile p)` (`input_sound` of
   `R5CommitLegal.TakeAuthChain`).  Combined with (1) at `p = ⌊k/4n⌋ + 1`, `s = siteSeg n k`.

Neither premise is known to be false for the native data: the only concrete
counter-candidates (a take born in the seed block, or out of the seed state) are excluded
by the proved seed facts, and the site arithmetic is exact for every `k < 4n²`.

No `sorry`, `axiom` or `native_decide`; no `decide` over stock or generated tables.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5TakeAuthNative

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.Round3.CommitDecoder
open Tile.Section4.Round3.CarriedWordSelection (codeTab recTile segDir takeable_iff_mem_bindingSet)
open Tile.Section4.Paper.SideEncoder (Mark bindingSet)
open Tile.Section4.U4

/-! ## 1. Generic: the omega step and the core -/

section Generic

variable {SL : Type} [DecidableEq SL] {scale : ℕ+} {Side : Type}
  {code : CanonicalTargetCode 2}
  (S : System 3 SL)
  (L : CommitLayout (Blocks.Offset 3 scale) (TileType 3 (GluePort SL)) Side
    (TileType 2 (GluePort code.Label)))
  (hcode : code.Valid) (slice : Blocks.SliceEmbedding 2 3)

/-- **The core of authentication**: `TakeAuthenticatedFinite` restricted to `before`
other than the seed state and target cells `q` other than the seed cell `y₀`. -/
def TakeAuthenticatedCore (y₀ : Position 2) : Prop :=
  ∀ ⦃before after : S.State⦄, S.FiniteProduces S.seedState before → before ≠ S.seedState →
    ∀ (event : S.OneStepEvent before after) (q : Position 2) (d : Side) (k : ℕ)
      (t : TileType 2 (GluePort code.Label)), q ≠ y₀ →
      Tile.Section4.K7.ownerBlock scale event = slice.embed q →
      R5CommitLegal.SelectBirth L (Blocks.extract scale before.1 (slice.embed q))
        (Blocks.offset scale event.position) event.tile d k →
      L.entry d k (Blocks.extract scale before.1 (slice.embed q)) = some t →
        ∃ (e : Direction 2) (u : TileType 2 (GluePort code.Label)),
          (L.toRepresentation (targetDim := 2)).represented slice before.1
            (Position.translate e.step q) = some u ∧
            t ∈ bindingSet code hcode u e

/-- The field implies its core (restriction). -/
theorem core_of_takeAuthenticated (y₀ : Position 2)
    (h : R5CommitLegal.TakeAuthenticated hcode S L slice) :
    TakeAuthenticatedCore S L hcode slice y₀ := by
  intro before after hb _ event q d k t _ how hbirth hent
  exact h (System.FiniteProduces.toProduces S hb) event q d k t how hbirth hent

end Generic

/-! ## 2. Generic positional: the site reduction

Site `k` of a word with `n` records is flag `k % n` of segment `siteSeg n k` of record
`k / (4n) + 1`. -/

section Site

/-- The segment of flag site `k` (records of `n` tiles): `⌊k/n⌋ mod 4`. -/
def siteSeg (n k : ℕ) : Fin 4 := ⟨k / n % 4, Nat.mod_lt _ (by norm_num)⟩

variable {SL : Type} [DecidableEq SL] {scale : ℕ+}
  {code : CanonicalTargetCode 2}
  (S : System 3 SL)
  (L : CommitLayout (Blocks.Offset 3 scale) (TileType 3 (GluePort SL)) (Fin 4)
    (TileType 2 (GluePort code.Label)))
  (hcode : code.Valid) (slice : Blocks.SliceEmbedding 2 3) (y₀ : Position 2)

/-- **SELECT ABI premise**: a SELECT take of in-range site `k` (in the core's situation)
is at a takeable flag of the code's carried word: flag `k % n` of segment `siteSeg n k`
of record `k/(4n) + 1` is a mark other than `n`. -/
def FlagTakeable : Prop :=
  ∀ ⦃before after : S.State⦄, S.FiniteProduces S.seedState before → before ≠ S.seedState →
    ∀ (event : S.OneStepEvent before after) (q : Position 2) (d : Fin 4) (k : ℕ), q ≠ y₀ →
      Tile.Section4.K7.ownerBlock scale event = slice.embed q →
      R5CommitLegal.SelectBirth L (Blocks.extract scale before.1 (slice.embed q))
        (Blocks.offset scale event.position) event.tile d k →
      k < R5SelectSites.siteCount code.tiles.length →
        ∃ m, (codeTab code hcode (k / (4 * code.tiles.length) + 1)
            (siteSeg code.tiles.length k))[k % code.tiles.length]? = some m ∧ m ≠ Mark.n

/-- **World premise**: in the same situation, the block one `segDir (siteSeg n k)` step
from `q` decodes, in `before`, to the record's tile `code.tiles[k/(4n)]`. -/
def LiveParent : Prop :=
  ∀ ⦃before after : S.State⦄, S.FiniteProduces S.seedState before → before ≠ S.seedState →
    ∀ (event : S.OneStepEvent before after) (q : Position 2) (d : Fin 4) (k : ℕ), q ≠ y₀ →
      Tile.Section4.K7.ownerBlock scale event = slice.embed q →
      R5CommitLegal.SelectBirth L (Blocks.extract scale before.1 (slice.embed q))
        (Blocks.offset scale event.position) event.tile d k →
      k < R5SelectSites.siteCount code.tiles.length →
        ∃ u, (L.toRepresentation (targetDim := 2)).represented slice before.1
            (Position.translate (segDir (siteSeg code.tiles.length k)).step q) = some u ∧
          (code.tiles[k / (4 * code.tiles.length)]?).map code.decodeTile = some u

/-- **The core from the site premises** for a layout whose entry table is `cand`.  The
entry pins `t = tile (k % n)` and `k < 4n²`; `takeable_iff_mem_bindingSet` turns the
takeable flag into `t ∈ bindingSet (recTile (k/4n + 1)) (segDir s)`, and `LiveParent`
identifies that record tile with the represented parent across `segDir s`. -/
theorem core_of_site
    (hent : ∀ d k c, L.entry d k c = R5SelectSites.cand code code.tiles.length d k)
    (hflag : FlagTakeable S L hcode slice y₀) (hpar : LiveParent S L slice y₀) :
    TakeAuthenticatedCore S L hcode slice y₀ := by
  intro before after hb hne event q d k t hq how hbirth hentry
  rw [hent] at hentry
  unfold R5SelectSites.cand at hentry
  split_ifs at hentry with hk
  obtain ⟨m, hm, hmn⟩ := hflag hb hne event q d k hq how hbirth hk
  obtain ⟨u, hu, hu'⟩ := hpar hb hne event q d k hq how hbirth hk
  have hn : 0 < code.tiles.length := by
    rcases Nat.eq_zero_or_pos code.tiles.length with h | h
    · simp [R5SelectSites.siteCount, h] at hk
    · exact h
  have hj : k % code.tiles.length < code.tiles.length := Nat.mod_lt _ hn
  have hr : k / (4 * code.tiles.length) < code.tiles.length :=
    Nat.div_lt_of_lt_mul (by unfold R5SelectSites.siteCount at hk; exact hk)
  rw [List.getElem?_eq_getElem hj, Option.map_some] at hentry
  rw [List.getElem?_eq_getElem hr, Option.map_some] at hu'
  obtain rfl := Option.some.inj hentry
  obtain rfl := Option.some.inj hu'
  have hrr : 1 ≤ k / (4 * code.tiles.length) + 1 ∧
      k / (4 * code.tiles.length) + 1 ≤ code.tiles.length := ⟨Nat.le_add_left 1 _, Nat.succ_le_of_lt hr⟩
  have hmem := (takeable_iff_mem_bindingSet code hcode (k / (4 * code.tiles.length) + 1) hrr
    (siteSeg code.tiles.length k) ⟨k % code.tiles.length, hj⟩).1 (by
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hm
      intro hc
      apply hmn
      rw [← hget]
      exact hc)
  have hrec : recTile code (k / (4 * code.tiles.length) + 1) hrr =
      code.decodeTile (code.tiles[k / (4 * code.tiles.length)]'hr) := by
    simp only [CarriedWordSelection.recTile, Tile.Section4.Paper.SideEncoder.tileAt]
    congr 1
  rw [hrec] at hmem
  exact ⟨segDir (siteSeg code.tiles.length k), _, hu, hmem⟩

end Site

/-! ## 3. The native all-code data -/

section Native

-- Transport through installed witnesses without enumerating the inventory.
attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

/-- The native all-code R5 data (`R5NativeSeedFieldsAllCode.nativeSeedData`). -/
noncomputable abbrev ND : R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode :=
  R5NativeSeedFieldsAllCode.nativeSeedData code hcode hseed scalePred decoder

/-- The seed cell `y₀` of the singleton target seed. -/
def seedPos : Position 2 := (R5CodeBuilderSeedInput.ofSingleton code hseed).entry.1.decode 2

/-- The native program's seed list is the emitted R5 seed list of the singleton input. -/
theorem native_program_seed :
    (ND code hcode hseed scalePred decoder).program.seed =
      MacroSeedR5Program.r5SeedList code.tiles.length
        ((R5CodeBuilderSeedInput.ofSingleton code hseed).entry.1.decode 2)
        ((R5CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
        ((R5CodeBuilderSeedInput.ofSingleton code hseed).words hcode)
        (MacroSeedR5Valid.r5Tid R5Platform.tileIndex R5SeedInventory.runtimeLabel
          code.tiles.length ((R5CodeBuilderSeedInput.ofSingleton code hseed).entry.1.decode 2)
          ((R5CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
          ((R5CodeBuilderSeedInput.ofSingleton code hseed).words hcode)
          MacroSeedR5Program.centreRel)
        (MacroSeedR5Valid.r5Tid R5Platform.tileIndex R5SeedInventory.runtimeLabel
          code.tiles.length ((R5CodeBuilderSeedInput.ofSingleton code hseed).entry.1.decode 2)
          ((R5CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
          ((R5CodeBuilderSeedInput.ofSingleton code hseed).words hcode)) :=
  rfl

/-- **The centre census of the native seed**, every valid code and every `n`: the centre
of the seed block holds the `SEEDC` tile, named `t₀ = code.tileOfId i` by the seed table,
and every other block's centre is vacant (`MacroSeedR5Program.census_r5`; the centre id
round trip `decodeTileId_r5Tid_centre` with the installed centre stock). -/
theorem native_census :
    MacroSeedR5Decode.SeedCentreCensus (ND code hcode hseed scalePred decoder)
      Paper.GridLayout.slice (seedPos code hseed)
      (code.tileOfId (R5CodeBuilderSeedInput.ofSingleton code hseed).entry.2) := by
  refine MacroSeedR5Program.census_r5 (ND code hcode hseed scalePred decoder) (fun _ => rfl)
    (native_program_seed code hcode hseed scalePred decoder) ?_
  rw [R5CodeBuilderSeedDecoder.decodeTileId_r5Tid_centre R5Platform.tileIndex
    R5SeedInventory.runtimeLabel _ _ _ _
    ((R5CodeBuilderSeedInput.ofSingleton code hseed).words_length hcode)
    ((R5AllCodeSeedStockCentre.hstockC_input _).mpr (R5AllCodeSeedStockCentre.hstockC _))]
  exact R5NativeSeedFields.seed_names_input code hcode hseed

/-- **Seed block: no SELECT take is ever born there.**  At every producible state the
centre of the seed block still holds the seed's `SEEDC` tile, which the seed table
classifies (`seedOf = some t₀`); `SelectBirth` needs a centre with `seedOf = none`. -/
theorem native_seedBlock_noBirth (before : (ND code hcode hseed scalePred decoder).simulator.State)
    (hb : (ND code hcode hseed scalePred decoder).simulator.Producible before)
    (x : Blocks.Offset 3 (ND code hcode hseed scalePred decoder).scale)
    (τ : TileType 3 (GluePort String)) (d : Fin 4) (k : ℕ) :
    ¬ R5CommitLegal.SelectBirth (ND code hcode hseed scalePred decoder).layout
      (Blocks.extract (ND code hcode hseed scalePred decoder).scale before.1
        (Paper.GridLayout.slice.embed (seedPos code hseed))) x τ d k := by
  intro hbirth
  obtain ⟨σ, hσ, hs, -⟩ := hbirth.gate
  obtain ⟨τ₀, hτ₀, hs₀⟩ := (native_census code hcode hseed scalePred decoder).centre
  have h1 : before.1 (MacroSeedR5Decode.centreCell (ND code hcode hseed scalePred decoder)
      Paper.GridLayout.slice (seedPos code hseed)) = some τ₀ :=
    System.Produces.isSubconfiguration _ hb _ _ hτ₀
  have h2 : before.1 (MacroSeedR5Decode.centreCell (ND code hcode hseed scalePred decoder)
      Paper.GridLayout.slice (seedPos code hseed)) = some σ := hσ
  rw [h1] at h2
  obtain rfl := Option.some.inj h2
  have hs' : (ND code hcode hseed scalePred decoder).seedOf τ₀ = none := hs
  rw [hs'] at hs₀
  exact absurd hs₀ (by simp)

/-- **Seed state: no SELECT take is born out of the seed**, in any block: the seed block
by `native_seedBlock_noBirth`, every other block because its centre is vacant in the seed
(the census). -/
theorem native_seedState_noBirth (q : Position 2)
    (x : Blocks.Offset 3 (ND code hcode hseed scalePred decoder).scale)
    (τ : TileType 3 (GluePort String)) (d : Fin 4) (k : ℕ) :
    ¬ R5CommitLegal.SelectBirth (ND code hcode hseed scalePred decoder).layout
      (Blocks.extract (ND code hcode hseed scalePred decoder).scale
        (ND code hcode hseed scalePred decoder).simulator.seedState.1
        (Paper.GridLayout.slice.embed q)) x τ d k := by
  intro hbirth
  by_cases hq : q = seedPos code hseed
  · subst hq
    exact native_seedBlock_noBirth code hcode hseed scalePred decoder _
      (System.FiniteProduces.toProduces _ (by exact Relation.ReflTransGen.refl)) x τ d k hbirth
  · obtain ⟨σ, hσ, -⟩ := hbirth.gate
    have h2 : (ND code hcode hseed scalePred decoder).simulator.seed
        (MacroSeedR5Decode.centreCell (ND code hcode hseed scalePred decoder)
          Paper.GridLayout.slice q) = some σ := hσ
    rw [(native_census code hcode hseed scalePred decoder).vacant q hq] at h2
    exact absurd h2 (by simp)

/-- The native entry table is `cand` at `n = |T|`. -/
theorem native_entry (d : Fin 4) (k : ℕ)
    (c : Blocks.Content 3 (ND code hcode hseed scalePred decoder).scale
      (TileType 3 (GluePort String))) :
    (ND code hcode hseed scalePred decoder).layout.entry d k c =
      R5SelectSites.cand code code.tiles.length d k :=
  rfl

end Native

end Tile.Section4.Round3.R5TakeAuthNative

#print axioms Tile.Section4.Round3.R5TakeAuthNative.core_of_site
#print axioms Tile.Section4.Round3.R5TakeAuthNative.native_census
#print axioms Tile.Section4.Round3.R5TakeAuthNative.native_seedBlock_noBirth
#print axioms Tile.Section4.Round3.R5TakeAuthNative.native_seedState_noBirth