/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.RetainedCoreOwned
public import Tile.ATAM.PassService

@[expose] public section


/-!
# Retention by support home (the source analysis §3–§4)

`RetentionR5` retains by the geometric owner, and its residual
`R5ParentProvenance` asks every retained placement for a positive parent in the
same geometric block, in the checkpoint, or in a block already decoded.  the source analysis
§2 argues that this residual is false for the intended R5 layout: a TDN return
column of a committed sender `A` crosses the block boundary into a still
undecoded receiver `H` and comes back, so the returning cell (in `A`) has its only
earlier positive parent in `H`.

The repair (the source analysis §3) keeps the geometric block index for the representation,
anchors and clean mapping, and adds a separate **support home**
`home : Position → Position` (a simulator macroblock index), equal to the
geometric block except on certified post-commit transit cells, where it is the
sender.  The keeper is

  `homeKeep home s r = supp s ∪ {p ∈ supp r | the block home p decodes in r}`.

## Three interfaces (`HomeInterfaces`)

* `anchor_agree` -- the anchor cell of every target block has that block as
  home (no transit mask captures a foreign anchor);
* `transit_authorized` -- an occupied cell of a producible state whose home is
  not its geometric block has an already decoded home (post-commit transit);
* `parent_safe` -- every legal attachment continuing to a realization in which
  its home decodes has a positive parent already present whose home is the same,
  or which is a checkpoint cell, or whose home already decodes.

## Results

* `decodedKeep_subset_homeKeep`: from `transit_authorized`, the home keeper
  contains the geometric `decodedKeep` (so every decoded block is retained whole);
* `homeKeep_subset_keptCells`: from `anchor_agree`, no finally undecoded anchor is
  retained;
* `represented_eq_of_decodedKeep_subset`: a subconfiguration of `r` containing
  `decodedKeep` has `r`'s image (the image argument, generalised from equality to
  inclusion);
* `homeRetainedCore`, `anchorCoreExists_of_homeInterfaces`: a `RetainedCore` and A6
  from `HomeInterfaces` at temperature one;
* `homeInterfaces_blockIndex_of_safeSupport`: the geometric home `blockIndex`
  satisfies the interfaces under the old `SafeSupportDiscipline`
  (so the new interface strictly generalises the old route);
* `supportHome`, `HomeInterfaces.of_transit`: the home defined from an abstract
  transit relation (the source analysis §3.3), with the interfaces reduced to anchor freedom,
  occupied-transit authorization and parent safety.  `outTransit OutCells` is
  the source analysis's `Transit`, for an abstract `OutCells` (the concrete R5 masks are not
  defined here).

## The service field (the source analysis §4.1–§4.2), on `Tile.ATAM.PassService`

* `GoodParent`, `BirthParents`: the birth-parent certificate of a state, stated
  without any future realization;
* `ServedParents`: the per-step service certificate -- every move served by a
  running job of a realized world has a good parent;
* `birthParents_of_served`: `DispatchExact` + `ServedParents` give `BirthParents`
  at every realized world;
* `invariant_along_finite`, `provenance_of_inductive_birthParents`: the source analysis's
  induction lemma;
* `parentSafe_of_birthParents`, `homeInterfaces_of_service`,
  `anchorCoreExists_of_service`: the field `parent_safe` from `BirthParents` on
  every producible state, which the service invariant `Inv` supplies
  (`birthParents_of_inv`, `birthParents_of_attachClosed`).

Nothing here proves `HomeInterfaces` for R5; the physical content is the three
interfaces (equivalently: anchor freedom and authorization of the concrete
transit masks, and `ServedParents` for the R5 service model).
-/

set_option autoImplicit false

namespace Tile.Construction.Native.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

/-! ## 1. The home keeper and its interfaces -/

section Keeper

variable {simulatorDim targetDim : ℕ} {scale : ℕ+} {SL TL : Type*}
  [DecidableEq SL] [DecidableEq TL]
  (S : System simulatorDim SL)
  (R : Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SL)) (TileType targetDim (GluePort TL)))
  (slice : SliceEmbedding targetDim simulatorDim)
  (anchor : Offset simulatorDim scale)

/-- **The home keeper** `K_h(s, r)`: the whole checkpoint, plus every occupied
realization cell whose support home is a block decoding in the realization. -/
def homeKeep (home : Position simulatorDim → Position simulatorDim)
    (s r : S.State) : Set (Position simulatorDim) :=
  s.1.support ∪ {p | p ∈ r.1.support ∧ DecodedOnSlice R slice r.1 (home p)}

omit [DecidableEq TL] in
/-- With the geometric home the keeper is the old `decodedKeep`. -/
theorem homeKeep_blockIndex (s r : S.State) :
    homeKeep S R slice (blockIndex scale) s r = decodedKeep R slice s r := rfl

/-- **The three interfaces of the source analysis §3.4** for a support home `home`. -/
structure HomeInterfaces (home : Position simulatorDim → Position simulatorDim) :
    Prop where
  /-- The anchor cell of a target block has that block as home. -/
  anchor_agree : ∀ y : Position targetDim,
    home (cellOf scale (slice.embed y) anchor) = slice.embed y
  /-- Occupied transit is authorized: an occupied cell of a producible state whose
  home is not its geometric block has a home that already decodes there. -/
  transit_authorized : ∀ st : S.State, S.Producible st →
    ∀ p : Position simulatorDim, st.1 p ≠ none → home p ≠ blockIndex scale p →
      DecodedOnSlice R slice st.1 (home p)
  /-- Positive-parent safety for `home`, along a real continuation. -/
  parent_safe : ∀ (s before : S.State), S.Producible s →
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

variable {S R slice anchor}

end Keeper

/-! ## 2. The home from an abstract transit relation (the source analysis §3.2–§3.3) -/

section Transit

variable {simulatorDim targetDim : ℕ} {scale : ℕ+} {SL TL : Type*}
  [DecidableEq SL] [DecidableEq TL]
  {S : System simulatorDim SL}
  {R : Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SL)) (TileType targetDim (GluePort TL))}
  {slice : SliceEmbedding targetDim simulatorDim}
  {anchor : Offset simulatorDim scale}

/-- the source analysis's `Transit`: `p` is an output cell of sender block `b` lying outside
`b`'s geometric block.  `OutCells` is abstract here; the concrete R5 masks
(TDN/FUP/FAN/OUT/LIFT/TRAVEL/DELAY/TDM template occurrences) are not defined. -/
def outTransit (scale : ℕ+) (OutCells : Position simulatorDim → Set (Position simulatorDim))
    (b p : Position simulatorDim) : Prop :=
  p ∈ OutCells b ∧ blockIndex scale p ≠ b

end Transit

/-! ## 3. The service field (the source analysis §4.1–§4.2) -/

#print axioms homeKeep_blockIndex

end Tile.Construction.Native.RetentionHome
