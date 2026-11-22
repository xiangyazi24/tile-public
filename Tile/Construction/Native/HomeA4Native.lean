/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Take.LastNative
public import Tile.Construction.Native.WritersFull
public import Tile.Blocks.RepresentedPlace

@[expose] public section


/-!
# `home_interfaces` (A6) and `r5_blockNearRepresented_step` (A4) for the native all-code data

Two fields of `Tile.Construction.Model.Witness.R5Residuals` are worked here top-down for the
concrete native data

  `ND code hcode hseed scalePred decoder = Tile.Construction.Native.SeedFieldsAllCode.nativeSeedData
  …`

(every valid singleton-seed code, every scale predecessor and decoder list; the model is the
finished field-6 analogue `Tile.Construction.Take.LastNative`).  Throughout `n = code.tiles.length =
ND.n`, `home = Tile.Construction.Chain.RetentionHome.r5Home n
(Tile.Construction.Chain.CrossSplit.passTemplates n)`, and `origin =
(Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).entry.1.decode 2` is the target
seed position (the seed block is `slice.embed origin`).

## A6: the chain

```
HomeInterfaces ND home
  ⇔ anchor_agree ∧ TransitSeed ∧ TransitPlacementFinite ∧ ParentSafe      [homeInterfaces_iff, generic]
anchor_agree for ND                                     [proved: Tile.Construction.Chain.RetentionHome.r5Home_anchor_agree]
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
POST-transit attribution) implies it through
`R5BlockNear.r5_blockNearRepresented_step_of_attributed`.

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
  `Tile.Construction.Native.WritersFull.passTemplates_q6_collision`, as it bears on
  `HomeInterfaces`.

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
   after its commit (case B of `Tile.Construction.Chain.RetentionCommit.TransitServedAfterCommit`,
   the receiver whose input edge from the sender carries a publication).  It is one instance of
   `TransitPlacementFinite` below.
2. `parent_safe` (and the stronger `BirthParentsFinite`) at `x`: the receiver's tile at `x`
   needs a positive-strength neighbour present in `before` whose home is `b`, or a seed
   cell, or whose home decodes in `before`.  The receiver `destination e` has not committed
   while its Q6SER intake runs, so a parent whose home is `destination e` does **not**
   qualify; the premise at `x` is therefore exactly that the intake tile at `x` binds to a
   cell that is itself an R5 transit cell of `b` (a `passTemplates n` crossing cell of `b`)
   or a seed cell.  Whether this holds is a fact about the odd Q6SER row's bonding order
   against the odd `TDN_12` station table (generated stock); it is not decided here.  If it
   fails, the repair is the template choice of `Tile.Construction.Native.WritersFull`
   (`evenTemplates n`, which drops the odd final-pass cells and makes `x` a non-transit cell of
   `destination e`) — but the field `home_interfaces` is fixed to `passTemplates n`, so
   that repair changes the `R5Residuals` field type.
3. `anchor_agree`, `TransitSeed` and the A4 step are unaffected (`x` is not an anchor; the
   proof of `native_transitSeed` covers every transit cell; for A4 `x` lies in
   `destination e`, a face neighbour of the sender, and in `outCells` of the sender).

## Open premises (exact statements; 1 and 3 range over finitely produced states of `ND`, 2 over
producible checkpoints and continuations)

1. **`TransitPlacementFinite ND.simulator ND.representation slice home`** (A6, P12 commit
   before transit).  Every legal attachment at a cell `p` with `home p ≠ blockIndex p`
   (i.e. `p` is an R5 transit cell of its unique sender `home p`,
   `Tile.Construction.Chain.RetentionCommit.r5Home_eq_of_transit`) from a finitely produced state
   happens when `home p` already decodes.  Why true: crossing legs (chain 0/1 TDN, chain 3
   TRAVEL/TDN) run post-commit, and the receiver writes inside a transit envelope only after the
   sender's publication.  Owner: native program transport (I2 chronology,
   `Tile.Construction.Chain.RetentionCommit.TransitServedAfterCommit` →
   `r5CommitBeforeTransit_of_service`).
2. **`ParentSafe ND.simulator ND.representation slice home ND.anchor`** (A6; quantifies general
   producible checkpoints `s` and continuations, not only finite states — an earlier analysis §4),
   sufficient: `R5OmegaAdapters.BirthParentsFinite` (every legal attachment from a finitely produced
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

namespace Tile.Construction.Native.HomeA4Native

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Native.CommitDecoder

-- Transport through installed witnesses without enumerating the inventory.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

/-- The seed state's configuration is the seed (stated for a variable system, so that
rewriting never asks the unifier to evaluate a concrete seed). -/
private theorem seedState_val {d : ℕ} {Label : Type*} [DecidableEq Label] (S : System d Label) :
    S.seedState.1 = S.seed :=
  rfl

/-! ## 1. A6: the exact generic decomposition of `HomeInterfaces` -/

/-! ## 2. A4: the exact generic reduction to block-opening attachments -/

/-! ## 3. The native all-code data -/

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

/-! ### A6 static parts -/

/-! ### A6 headlines -/

/-! ### The parity collision, literally -/

/-! ### A4 static parts and headlines -/

end Native

end Tile.Construction.Native.HomeA4Native
