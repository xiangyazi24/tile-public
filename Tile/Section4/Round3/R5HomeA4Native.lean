/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5TakeLastNative
public import Tile.Section4.Round3.R5NativeWritersFull
public import Tile.Blocks.RepresentedPlace

@[expose] public section


/-!
# `home_interfaces` (A6) and `r5_blockNearRepresented_step` (A4) for the native all-code data

Two fields of `R5Witness.R5Residuals` are worked here top-down for the concrete native data

  `ND code hcode hseed scalePred decoder = R5NativeSeedFieldsAllCode.nativeSeedData …`

(every valid singleton-seed code, every scale predecessor and decoder list; the model is the
finished field-6 analogue `R5TakeLastNative`).  Throughout `n = code.tiles.length = ND.n`,
`home = RetentionR5Home.r5Home n (R5ChainCrossSplit.passTemplates n)`, and
`origin = (R5CodeBuilderSeedInput.ofSingleton code hseed).entry.1.decode 2` is the target seed
position (the seed block is `slice.embed origin`).

## A6: the chain

```
HomeInterfaces ND home
  ⇔ anchor_agree ∧ TransitSeed ∧ TransitPlacementFinite ∧ ParentSafe      [homeInterfaces_iff, generic]
anchor_agree for ND                                     [proved: RetentionR5Home.r5Home_anchor_agree]
TransitSeed for ND                                      [proved here: native_transitSeed]
```

so (`homeInterfaces_native_iff`)

  `home_interfaces  ↔  TransitPlacementFinite ∧ ParentSafe`   (for `ND`).

`TransitAuthorizedFinite ⇔ TransitSeed ∧ TransitPlacementFinite` is exact
(`transitAuthorizedFinite_of_split`, `split_of_transitAuthorized`): a placement at a cell whose
home is not its geometric block leaves the home block's decoding unchanged
(`Representation.represented_place_of_block_ne`), so "home decodes after the attachment" and
"home decodes before it" are the same statement.  `ParentSafe` is the `parent_safe` field
verbatim; `homeInterfaces_native_of_birthParents` derives it from the finite birth-parent
certificate (`R5OmegaAdapters.BirthParentsFinite`), which is strictly stronger.

## A4: the chain

```
r5_blockNearRepresented_step for ND  (= BlockNearStep)
  ⇔ BlockOpeningNear              [blockNearStep_iff, generic: only block-opening attachments matter]
  ⇔ BlockOpeningNearOff origin    [blockOpeningNear_iff_off, generic given the seed decodes at origin;
                                   native_origin_represented]
```

so (`blockNearStep_native_iff`) the field is exactly `BlockOpeningNearOff` for `ND`.  The
existing sufficient condition `R5BlockNear.WriterAttributed` (POST-home / PRE-home /
POST-transit attribution) implies it through `R5BlockNear.r5_blockNearRepresented_step_of_attributed`.

## What is proved here (unconditional, every `n`, every valid singleton code)

* `transitAuthorizedFinite_of_split`, `split_of_transitAuthorized`, `homeInterfaces_iff`:
  the exact generic decomposition of `HomeInterfaces`.
* `native_seedC`, `native_seedTransitDecoded`, `native_transitSeed`: every occupied macroseed
  cell that is an R5 transit cell (for `passTemplates n`) has a decoded home in the seed
  (through `MacroSeedR5Transit.seedTransitDecoded_emitted`; the four premises of that
  theorem, which `ROUND5-R5-EMITTED-SEED-TRANSIT-DECODED` left as producer obligations, are
  discharged here for `ND`).
* `native_anchor_agree`: the first interface.
* `homeInterfaces_native`, `homeInterfaces_native_iff`, `homeInterfaces_native_of_birthParents`.
* `blockNearStep_iff`: the A4 step holds iff it holds at block-opening attachments (the
  attached cell's block holds no tile of `before`): any other attachment lands in a block
  that was already sponsored at `before` (statewise hypothesis), and sponsorship is monotone.
* `blockOpeningNear_iff_off`: block-opening attachments within one macro-face of a block
  decoded in the seed are automatic.
* `decodeSeed_origin_ne_none`, `native_origin_represented`: the native seed decodes at
  `origin` (from A2 `seed_decodes` and the singleton seed list).
* `blockNearStep_native`, `blockNearStep_native_iff`: the A4 headline for `ND`.
* `collision_home`, `collision_sender_decoded`: the parity collision of
  `R5NativeWritersFull.passTemplates_q6_collision`, as it bears on `HomeInterfaces`.

## The parity collision and `HomeInterfaces` (literal cell)

For every `n` and edge `e = (b, s)`, let `x = laneCell n e (collQ n)` (chain-frame point
`(32 (r5C n + 1) − 1, −1, 2)`, the last odd-Q6SER column, geometry `0`).  `collision_home`
proves

  `home x = slice.embed b`,  `blockIndex x = slice.embed (destination e) ≠ slice.embed b`.

So the collision **does** enter `HomeInterfaces`: with `tpl = passTemplates n` the home is
position-only and assigns the receiver's odd-Q6SER lane cell `x` to the **sender** `b`, although
under the selector design (`TDN_12` at even parity) the only writer of `x` is the receiver's
odd Q6SER intake in `destination e`.  Consequences, exactly:

1. `transit_authorized` at `x` (`collision_sender_decoded`): whenever `x` is occupied in a
   producible state, `b` decodes there.  This is not refuted: the odd Q6SER intake at
   `destination e` consumes the `TDN_12` input published by `b`, and `b` publishes only
   after its commit (case B of `RetentionR5Commit.TransitServedAfterCommit`, the receiver
   whose input edge from the sender carries a publication).  It is one instance of
   `TransitPlacementFinite` below.
2. `parent_safe` (and the stronger `BirthParentsFinite`) at `x`: the receiver's tile at `x`
   needs a positive-strength neighbour present in `before` whose home is `b`, or a seed
   cell, or whose home decodes in `before`.  The receiver `destination e` has not committed
   while its Q6SER intake runs, so a parent whose home is `destination e` does **not**
   qualify; the premise at `x` is therefore exactly that the intake tile at `x` binds to a
   cell that is itself an R5 transit cell of `b` (a `passTemplates n` crossing cell of `b`)
   or a seed cell.  Whether this holds is a fact about the odd Q6SER row's bonding order
   against the odd `TDN_12` station table (generated stock); it is not decided here.  If it
   fails, the repair is the template choice of `R5NativeWritersFull` (`evenTemplates n`,
   which drops the odd final-pass cells and makes `x` a non-transit cell of
   `destination e`) — but the field `home_interfaces` is fixed to `passTemplates n`, so
   that repair changes the `R5Residuals` field type.
3. `anchor_agree`, `TransitSeed` and the A4 step are unaffected (`x` is not an anchor; the
   proof of `native_transitSeed` covers every transit cell; for A4 `x` lies in
   `destination e`, a face neighbour of the sender, and in `outCells` of the sender).

## Open premises (exact statements; 1 and 3 range over finitely produced states of `ND`, 2 over producible checkpoints and continuations)

1. **`TransitPlacementFinite ND.simulator ND.representation slice home`** (A6, P12 commit
   before transit).  Every legal attachment at a cell `p` with `home p ≠ blockIndex p`
   (i.e. `p` is an R5 transit cell of its unique sender `home p`,
   `RetentionR5Commit.r5Home_eq_of_transit`) from a finitely produced state happens when
   `home p` already decodes.  Why true: crossing legs (chain 0/1 TDN, chain 3 TRAVEL/TDN)
   run post-commit, and the receiver writes inside a transit envelope only after the
   sender's publication.  Owner: native program transport (I2 chronology,
   `RetentionR5Commit.TransitServedAfterCommit` → `r5CommitBeforeTransit_of_service`).
2. **`ParentSafe ND.simulator ND.representation slice home ND.anchor`** (A6; quantifies general
   producible checkpoints `s` and continuations, not only finite states — an earlier analysis §4), sufficient:
   `R5OmegaAdapters.BirthParentsFinite` (every legal attachment from a finitely produced
   state has a good parent for `home`).  Owner: P4 finite bundle
   (`R5FiniteSafety.At.birthParents`; from `ServedParents` + `DispatchExact`).  Literal risk:
   the collision cell `x` above.
3. **`BlockOpeningNearOff ND.simulator ND.representation slice origin`** (A4).  Every
   attachment from a finitely produced, fully sponsored state that is the first tile of its
   block, in a block not within one macro-face of the seed block, puts that block within one
   macro-face of a block represented after the attachment.  Why true: a block is opened
   only by a crossing leg of a committed (represented) face neighbour (pre-commit families
   do not cross, boundary census) or by the seed.  Owner: P4 finite bundle / I2 event
   classification (`R5FiniteSafety.At.writerAttributed`, `R5BlockNear.WriterAttributed`).

No premise was found false for the native data; no literal counterexample is claimed.

No `sorry`, `axiom` or `native_decide`; no `decide` over stock or generated tables.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5HomeA4Native

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.Round3.CommitDecoder
open Tile.Section4.U4
open Tile.Section4.Rebuild

-- Transport through installed witnesses without enumerating the inventory.
attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory

/-- The seed state's configuration is the seed (stated for a variable system, so that
rewriting never asks the unifier to evaluate a concrete seed). -/
private theorem seedState_val {d : ℕ} {Label : Type*} [DecidableEq Label] (S : System d Label) :
    S.seedState.1 = S.seed :=
  rfl

/-! ## 1. A6: the exact generic decomposition of `HomeInterfaces` -/

section A6Generic

variable {simulatorDim targetDim : ℕ} {scale : ℕ+} {SL TL : Type*}
  [DecidableEq SL] [DecidableEq TL]
  (S : System simulatorDim SL)
  (R : Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SL)) (TileType targetDim (GluePort TL)))
  (slice : SliceEmbedding targetDim simulatorDim)
  (home : Position simulatorDim → Position simulatorDim)

/-- **Seed clause of transit authorization**: an occupied seed cell whose home is not its
geometric block has a home that decodes in the seed. -/
def TransitSeed : Prop :=
  ∀ p : Position simulatorDim, S.seedState.1 p ≠ none → home p ≠ blockIndex scale p →
    DecodedOnSlice R slice S.seedState.1 (home p)

/-- **Placement clause of transit authorization (P12, commit before transit)**: every
legal attachment, from a finitely produced state, at a cell whose home is not its
geometric block happens when that home already decodes. -/
def TransitPlacementFinite : Prop :=
  ∀ before : S.State, S.FiniteProduces S.seedState before →
    ∀ (p : Position simulatorDim) (t : TileType simulatorDim (GluePort SL)),
      S.CanAttach before p t → home p ≠ blockIndex scale p →
        DecodedOnSlice R slice before.1 (home p)

/-- **`parent_safe`, verbatim** (the third field of `RetentionHome.HomeInterfaces`). -/
def ParentSafe (anchor : Offset simulatorDim scale) : Prop :=
  ∀ (s before : S.State), S.Producible s →
    R.AnchorDecoded slice anchor s.1 → S.Produces s before →
    ∀ (p : Position simulatorDim) (t : TileType simulatorDim (GluePort SL))
      (ha : S.CanAttach before p t) (r : S.State),
      S.Produces (S.attachState before p t ha) r →
      DecodedOnSlice R slice r.1 (home p) →
      ∃ (e : Direction simulatorDim) (u : TileType simulatorDim (GluePort SL)),
        before.1 (Position.translate e.step p) = some u ∧
        0 < bondStrength S.glue.interactionLaw t u e ∧
        (home (Position.translate e.step p) = home p ∨
          Position.translate e.step p ∈ s.1.support ∨
          DecodedOnSlice R slice before.1 (home (Position.translate e.step p)))

omit [DecidableEq TL] in
/-- **The converse**: transit authorization on producible states gives both clauses.  For
the placement clause, attach the tile: the home decodes in the resulting state, and since
the attached cell lies outside the home block, that block's decoding was already there
(`Representation.represented_place_of_block_ne`). -/
theorem split_of_transitAuthorized
    (h : ∀ st : S.State, S.Producible st →
      ∀ p : Position simulatorDim, st.1 p ≠ none → home p ≠ blockIndex scale p →
        DecodedOnSlice R slice st.1 (home p)) :
    TransitSeed S R slice home ∧ TransitPlacementFinite S R slice home := by
  refine ⟨fun p hp hne => h _
    (System.FiniteProduces.toProduces S (System.seed_finitelyProduces_self S)) p hp hne, ?_⟩
  intro before hb p t hcan hne
  have hocc : (S.attachState before p t hcan).1 p ≠ none := by
    rw [S.attachState_val, Configuration.place_same]
    exact Option.some_ne_none _
  obtain ⟨y, hy, hsome⟩ :=
    h _ (producible_attachState hcan (System.FiniteProduces.toProduces S hb)) p hocc hne
  refine ⟨y, hy, ?_⟩
  have hblk : blockIndex scale p ≠ slice.embed y := fun h' => hne (hy.symm.trans h'.symm)
  rw [S.attachState_val, R.represented_place_of_block_ne slice before.1 p t y hblk] at hsome
  exact hsome

end A6Generic

/-! ## 2. A4: the exact generic reduction to block-opening attachments -/

section A4Generic

variable {simulatorDim targetDim : ℕ} {scale : ℕ+} {SL TL : Type*} [DecidableEq SL]
  (S : System simulatorDim SL)
  (R : Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SL)) (TileType targetDim (GluePort TL)))
  (slice : SliceEmbedding targetDim simulatorDim)

/-- **The A4 step, verbatim** (`R5Residuals.r5_blockNearRepresented_step`). -/
def BlockNearStep : Prop :=
  ∀ before : S.State, S.FiniteProduces S.seedState before →
    ∀ (p : Position simulatorDim) (tile : TileType simulatorDim (GluePort SL))
      (hattach : S.CanAttach before p tile),
      System.StatewiseHolds S (DynamicalObligations.BlockNearRepresented R slice S) before →
      DynamicalObligations.BlockNearRepresented R slice S (S.attachState before p tile hattach)
        p tile

/-- **The A4 step at block-opening attachments**: an attachment from a finitely produced,
fully sponsored state whose block holds no tile of `before` puts that block within one
macro-face of a block represented after the attachment. -/
def BlockOpeningNear : Prop :=
  ∀ before : S.State, S.FiniteProduces S.seedState before →
    ∀ (p : Position simulatorDim) (tile : TileType simulatorDim (GluePort SL))
      (hattach : S.CanAttach before p tile),
      System.StatewiseHolds S (DynamicalObligations.BlockNearRepresented R slice S) before →
      (∀ x, blockIndex scale x = blockIndex scale p → before.1 x = none) →
      NearRepresented slice (R.represented slice (S.attachState before p tile hattach).1)
        (blockIndex scale p)

/-- **`BlockOpeningNear` away from a block `slice.embed o`**: the same, only for opened
blocks not within one macro-face of `slice.embed o`. -/
def BlockOpeningNearOff (o : Position targetDim) : Prop :=
  ∀ before : S.State, S.FiniteProduces S.seedState before →
    ∀ (p : Position simulatorDim) (tile : TileType simulatorDim (GluePort SL))
      (hattach : S.CanAttach before p tile),
      System.StatewiseHolds S (DynamicalObligations.BlockNearRepresented R slice S) before →
      (∀ x, blockIndex scale x = blockIndex scale p → before.1 x = none) →
      ¬ WithinOneFace (blockIndex scale p) (slice.embed o) →
      NearRepresented slice (R.represented slice (S.attachState before p tile hattach).1)
        (blockIndex scale p)

/-- **Only block-opening attachments matter for A4.**  If the attached cell's block already
holds a tile `x` of `before`, the statewise hypothesis at `x` says that block is near a
represented block at `before`, and representation only grows. -/
theorem blockNearStep_iff : BlockNearStep S R slice ↔ BlockOpeningNear S R slice := by
  constructor
  · intro h before hb p tile hatt hsp _
    exact h before hb p tile hatt hsp (blockIndex scale p) ((mem_cells_iff scale _ p).2 rfl)
  · intro h before hb p tile hatt hsp P hP
    have hPi : blockIndex scale p = P := (mem_cells_iff scale P p).1 hP
    subst hPi
    by_cases hocc : ∃ x, blockIndex scale x = blockIndex scale p ∧ before.1 x ≠ none
    · obtain ⟨x, hx, hne⟩ := hocc
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hne
      have hnear := hsp x v hv (blockIndex scale p) ((mem_cells_iff scale _ x).2 hx)
      have hsub : Configuration.IsSubconfiguration before.1
          (S.attachState before p tile hatt).1 :=
        (S.canAttach_oneStep before p tile hatt).isSubconfiguration S
      exact DynamicalObligations.nearRepresented_mono slice (R.represented_mono slice hsub) hnear
    · simp only [not_exists, not_and, ne_eq, not_not] at hocc
      exact h before hb p tile hatt hsp hocc

/-- **Opened blocks next to a seed-decoded block are automatic.**  If the seed decodes at
`o`, every attached state still decodes there, so any block within one macro-face of
`slice.embed o` is near-represented; `BlockOpeningNear` reduces to `BlockOpeningNearOff o`. -/
theorem blockOpeningNear_iff_off {o : Position targetDim}
    (ho : R.represented slice S.seedState.1 o ≠ none) :
    BlockOpeningNear S R slice ↔ BlockOpeningNearOff S R slice o := by
  constructor
  · intro h before hb p tile hatt hsp hopen _
    exact h before hb p tile hatt hsp hopen
  · intro h before hb p tile hatt hsp hopen
    by_cases hw : WithinOneFace (blockIndex scale p) (slice.embed o)
    · refine ⟨o, ?_, hw⟩
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp ho
      have hsub1 : Configuration.IsSubconfiguration S.seedState.1 before.1 :=
        System.Produces.isSubconfiguration S (System.FiniteProduces.toProduces S hb)
      have hsub2 : Configuration.IsSubconfiguration before.1
          (S.attachState before p tile hatt).1 :=
        (S.canAttach_oneStep before p tile hatt).isSubconfiguration S
      have hafter := R.represented_mono slice (fun x v hx => hsub2 x v (hsub1 x v hx)) o u hu
      rw [Configuration.mem_support, hafter]
      exact Option.some_ne_none _
    · exact h before hb p tile hatt hsp hopen hw

end A4Generic

/-! ## 3. The native all-code data -/

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

/-- The native R5 home: the support home of `passTemplates n`. -/
noncomputable abbrev nativeHome : Position 3 → Position 3 :=
  RetentionR5Home.r5Home (R5TakeLastNative.ND code hcode hseed scalePred decoder).n (R5ChainCrossSplit.passTemplates (R5TakeLastNative.ND code hcode hseed scalePred decoder).n)

/-- The target seed position of the singleton code. -/
abbrev origin : Position 2 := (R5CodeBuilderSeedInput.ofSingleton code hseed).entry.1.decode 2

/-! ### A6 static parts -/

/-- **First interface for the native data** (`RetentionR5Home.r5Home_anchor_agree`; the
native anchor is `ReprR5.centerOff n`). -/
theorem native_anchor_agree (y : Position 2) :
    nativeHome code hcode hseed scalePred decoder
        (cellOf (R5TakeLastNative.ND code hcode hseed scalePred decoder).scale (Paper.GridLayout.slice.embed y) (R5TakeLastNative.ND code hcode hseed scalePred decoder).anchor) =
      Paper.GridLayout.slice.embed y :=
  RetentionR5Home.r5Home_anchor_agree code.tiles.length _ Paper.GridLayout.slice y

/-- The native seed table names the singleton target tile at the `SEEDC` centre tile. -/
theorem native_seedC :
    (R5TakeLastNative.ND code hcode hseed scalePred decoder).seedOf (R5CodeBuilderSeedDecoder.seedCTile R5SeedInventory.runtimeLabel) =
      some (code.tileOfId (R5CodeBuilderSeedInput.ofSingleton code hseed).entry.2) := by
  change (R5NativeDecodeTables.nativeDecodeTables code hcode hseed).seedOf
      (R5CodeBuilderSeedDecoder.seedCTile R5SeedInventory.runtimeLabel) = _
  rw [R5NativeDecodeTables.nativeDecodeTables]
  rw [R5CommonSeedSourceDecoder.seedCTile_runtimeLabel_eq_sourceCentre]
  change R5CommonSeedSourceDecoder.sourceSeedOf code hseed
    R5CommonSeedSourceDecoder.sourceCentre = _
  rw [R5CommonSeedSourceDecoder.sourceSeedOf_centre]
  congr 2
  simp [(R5CodeBuilderSeedInput.ofSingleton code hseed).seed_eq]

/-! ### A6 headlines -/

/-! ### The parity collision, literally -/

/-- **The Q6SER/TDN collision cell is a transit cell of the sender.**  For every `n` and
edge `e`, the receiver's odd-Q6SER lane cell `laneCell n e (collQ n)` has R5 home
`slice.embed e.1` (the sender), while its geometric block is `slice.embed (destination e)`,
a different block. -/
theorem collision_home (n : ℕ) (e : Tile.ATAM.R5Service.Edge) :
    RetentionR5Home.r5Home n (R5ChainCrossSplit.passTemplates n)
        (R5LaneR5.laneCell n e (R5NativeWritersFull.collQ n)) =
          Paper.GridLayout.slice.embed e.1 ∧
      blockIndex (ReprR5.blockScale n) (R5LaneR5.laneCell n e (R5NativeWritersFull.collQ n)) =
          Paper.GridLayout.slice.embed (R5ServiceInstallLayout.destination e) ∧
      Paper.GridLayout.slice.embed (R5ServiceInstallLayout.destination e) ≠
        Paper.GridLayout.slice.embed e.1 :=
  ⟨RetentionR5Commit.r5Home_eq_of_transit (R5NativeWritersFull.passTemplates_q6_collision n e).1.1,
    P7RegionOwned.deep_home (R5NativeWritersFull.collQ_box n) e,
    fun h => R5ServiceInstallLayout.destination_ne_source e
      (R5ServiceInstallLayout.embed_injective h)⟩

/-- **What `home_interfaces` demands at the collision cell**: whenever the receiver's
odd-Q6SER cell `laneCell n e (collQ n)` is occupied in a producible state of the native
data, the **sender** `e.1` decodes there. -/
theorem collision_sender_decoded
    (h : RetentionHome.HomeInterfaces (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator (R5TakeLastNative.ND code hcode hseed scalePred decoder).representation Paper.GridLayout.slice
      (R5TakeLastNative.ND code hcode hseed scalePred decoder).anchor (RetentionR5Home.r5Home (R5TakeLastNative.ND code hcode hseed scalePred decoder).n (R5ChainCrossSplit.passTemplates (R5TakeLastNative.ND code hcode hseed scalePred decoder).n)))
    (e : Tile.ATAM.R5Service.Edge) (st : (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator.State) (hst : (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator.Producible st)
    (hocc : st.1 (R5LaneR5.laneCell (R5TakeLastNative.ND code hcode hseed scalePred decoder).n e (R5NativeWritersFull.collQ (R5TakeLastNative.ND code hcode hseed scalePred decoder).n)) ≠ none) :
    DecodedOnSlice (R5TakeLastNative.ND code hcode hseed scalePred decoder).representation Paper.GridLayout.slice st.1
      (Paper.GridLayout.slice.embed e.1) := by
  obtain ⟨hh, hb, hne⟩ := collision_home (R5TakeLastNative.ND code hcode hseed scalePred decoder).n e
  have key := h.transit_authorized st hst _ hocc (by
    show RetentionR5Home.r5Home (R5TakeLastNative.ND code hcode hseed scalePred decoder).n (R5ChainCrossSplit.passTemplates (R5TakeLastNative.ND code hcode hseed scalePred decoder).n) _ ≠
      blockIndex (ReprR5.blockScale (R5TakeLastNative.ND code hcode hseed scalePred decoder).n) _
    rw [hh, hb]
    exact hne.symm)
  rw [show RetentionR5Home.r5Home (R5TakeLastNative.ND code hcode hseed scalePred decoder).n (R5ChainCrossSplit.passTemplates (R5TakeLastNative.ND code hcode hseed scalePred decoder).n)
      (R5LaneR5.laneCell (R5TakeLastNative.ND code hcode hseed scalePred decoder).n e (R5NativeWritersFull.collQ (R5TakeLastNative.ND code hcode hseed scalePred decoder).n)) =
        Paper.GridLayout.slice.embed e.1 from hh] at key
  exact key

/-! ### A4 static parts and headlines -/

/-- The singleton target seed occupies its own position. -/
theorem decodeSeed_origin_ne_none (input : R5CodeBuilderSeedInput.Input code) :
    code.decodeSeed (input.entry.1.decode 2) ≠ none := by
  simp [CanonicalTargetCode.decodeSeed, input.seed_eq]

/-- **The native seed decodes at the target seed position** (A2 `seed_decodes` and the
singleton seed list). -/
theorem native_origin_represented :
    (R5TakeLastNative.ND code hcode hseed scalePred decoder).representation.represented Paper.GridLayout.slice (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator.seedState.1
      (origin code hseed) ≠ none := by
  rw [seedState_val]
  intro hnone
  have hrep := congrFun
    (R5NativeSeedFieldsAllCode.nativeSeedRepresented code hcode hseed scalePred decoder)
    (origin code hseed)
  exact decodeSeed_origin_ne_none code (R5CodeBuilderSeedInput.ofSingleton code hseed)
    (hrep.symm.trans hnone)

/-- **The A4 step for the native data is exactly `BlockOpeningNearOff` at the seed
position.** -/
theorem blockNearStep_native_iff :
    BlockNearStep (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator (R5TakeLastNative.ND code hcode hseed scalePred decoder).representation Paper.GridLayout.slice ↔
      BlockOpeningNearOff (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator (R5TakeLastNative.ND code hcode hseed scalePred decoder).representation Paper.GridLayout.slice
        (origin code hseed) :=
  (blockNearStep_iff _ _ _).trans
    (blockOpeningNear_iff_off _ _ _ (native_origin_represented code hcode hseed scalePred decoder))

/-- **`r5_blockNearRepresented_step` for the native data**, from the open block-opening
premise away from the seed block. -/
theorem blockNearStep_native
    (hopen : BlockOpeningNearOff (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator (R5TakeLastNative.ND code hcode hseed scalePred decoder).representation Paper.GridLayout.slice
      (origin code hseed)) :
    ∀ before : (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator.State,
      (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator.FiniteProduces (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator.seedState before →
      ∀ (p : Position 3) (tile : TileType 3 (GluePort String))
        (hattach : (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator.CanAttach before p tile),
        System.StatewiseHolds (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator
          (DynamicalObligations.BlockNearRepresented (R5TakeLastNative.ND code hcode hseed scalePred decoder).representation
            Paper.GridLayout.slice (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator) before →
        DynamicalObligations.BlockNearRepresented (R5TakeLastNative.ND code hcode hseed scalePred decoder).representation Paper.GridLayout.slice
          (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator ((R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator.attachState before p tile hattach) p tile :=
  (blockNearStep_native_iff code hcode hseed scalePred decoder).2 hopen

end Native

end Tile.Section4.Round3.R5HomeA4Native

#print axioms Tile.Section4.Round3.R5HomeA4Native.split_of_transitAuthorized
#print axioms Tile.Section4.Round3.R5HomeA4Native.blockNearStep_iff
#print axioms Tile.Section4.Round3.R5HomeA4Native.blockOpeningNear_iff_off
#print axioms Tile.Section4.Round3.R5HomeA4Native.native_anchor_agree
#print axioms Tile.Section4.Round3.R5HomeA4Native.native_seedC
#print axioms Tile.Section4.Round3.R5HomeA4Native.collision_home
#print axioms Tile.Section4.Round3.R5HomeA4Native.collision_sender_decoded
#print axioms Tile.Section4.Round3.R5HomeA4Native.decodeSeed_origin_ne_none
#print axioms Tile.Section4.Round3.R5HomeA4Native.native_origin_represented
#print axioms Tile.Section4.Round3.R5HomeA4Native.blockNearStep_native_iff
#print axioms Tile.Section4.Round3.R5HomeA4Native.blockNearStep_native
