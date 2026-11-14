/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Blocks.Representation
public import Tile.ATAM.Transitivity

@[expose] public section


/-!
# K7 block locality

A single physical placement belongs to exactly one Euclidean macroblock.
Consequently it changes no off-owner extracted block and can affect at most
one represented target coordinate.  This file is deliberately independent of
Section 4 inventories and of the eventual final event classifier.
-/

set_option autoImplicit false

namespace Tile
namespace Section4
namespace K7

open ATAM

/-! ## Generic one-placement block facts -/

/-- Extracting the unique Euclidean owner block after one physical placement
is exactly the old owner-block content with the owner offset overwritten by
the placed payload.

No freshness hypothesis is needed: this is a statement about
`Configuration.place`, not yet about a genuine growth step. -/
theorem extract_place_owner
    {d : ℕ} {payload : Type*}
    (scale : ℕ+)
    (c : Configuration (Geometry.Position d) payload)
    (p : Geometry.Position d) (value : payload) :
    Blocks.extract scale (c.place p value) (Blocks.blockIndex scale p) =
      (Blocks.extract scale c (Blocks.blockIndex scale p)).place
        (Blocks.offset scale p) value := by
  funext r
  change
    (c.place p value)
        (Blocks.cellOf scale (Blocks.blockIndex scale p) r) =
      ((Blocks.extract scale c (Blocks.blockIndex scale p)).place
        (Blocks.offset scale p) value) r
  by_cases hr : r = Blocks.offset scale p
  · subst r
    rw [Blocks.cellOf_address]
    simp only [Configuration.place_same]
  · have hcell :
        Blocks.cellOf scale (Blocks.blockIndex scale p) r ≠ p := by
      intro h
      apply hr
      have hoffset := congrArg (Blocks.offset scale) h
      simpa using hoffset
    rw [Configuration.place_of_ne c value hcell,
      Configuration.place_of_ne
        (Blocks.extract scale c (Blocks.blockIndex scale p)) value hr]
    exact (Blocks.extract_apply scale c
      (Blocks.blockIndex scale p) r).symm

/-- A represented target coordinate whose sampled block is not the placement's
Euclidean owner block is unchanged by that placement.

This uses only the definition of `represented`; representation monotonicity is
not needed. -/
theorem represented_place_of_blockIndex_ne
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    (R : Blocks.Representation simulatorDim targetDim scale
      simulatorTile targetTile)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator :
      Configuration (Geometry.Position simulatorDim) simulatorTile)
    (p : Geometry.Position simulatorDim) (value : simulatorTile)
    (q : Geometry.Position targetDim)
    (hblock : Blocks.blockIndex scale p ≠ slice.embed q) :
    R.represented slice (simulator.place p value) q =
      R.represented slice simulator q := by
  change R.decode
      (Blocks.extract scale (simulator.place p value) (slice.embed q)) =
    R.decode (Blocks.extract scale simulator (slice.embed q))
  exact congrArg R.decode
    (Blocks.extract_place_of_blockIndex_ne
      scale simulator p value (slice.embed q) hblock)

/-- If a target coordinate really changes under one physical placement, its
embedded target-block coordinate is the placement's Euclidean owner block. -/
theorem represented_place_changed_blockIndex
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    (R : Blocks.Representation simulatorDim targetDim scale
      simulatorTile targetTile)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator :
      Configuration (Geometry.Position simulatorDim) simulatorTile)
    (p : Geometry.Position simulatorDim) (value : simulatorTile)
    (q : Geometry.Position targetDim)
    (hchange :
      R.represented slice (simulator.place p value) q ≠
        R.represented slice simulator q) :
    slice.embed q = Blocks.blockIndex scale p := by
  by_contra hne
  apply hchange
  exact represented_place_of_blockIndex_ne
    R slice simulator p value q (Ne.symm hne)

/-- One physical placement changes at most one represented target coordinate.
The conclusion is pairwise uniqueness, avoiding any finiteness assumption on
the target lattice. -/
theorem represented_place_changes_at_most_one
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    (R : Blocks.Representation simulatorDim targetDim scale
      simulatorTile targetTile)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator :
      Configuration (Geometry.Position simulatorDim) simulatorTile)
    (p : Geometry.Position simulatorDim) (value : simulatorTile)
    {q r : Geometry.Position targetDim}
    (hq :
      R.represented slice (simulator.place p value) q ≠
        R.represented slice simulator q)
    (hr :
      R.represented slice (simulator.place p value) r ≠
        R.represented slice simulator r) :
    q = r := by
  exact Blocks.SliceEmbedding.embed_injective slice
    ((represented_place_changed_blockIndex
      R slice simulator p value q hq).trans
      (represented_place_changed_blockIndex
        R slice simulator p value r hr).symm)

/-- If the placement's owner block is not on the embedded target slice, the
entire represented target configuration stutters. -/
theorem represented_place_stutter_of_block_offSlice
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    (R : Blocks.Representation simulatorDim targetDim scale
      simulatorTile targetTile)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator :
      Configuration (Geometry.Position simulatorDim) simulatorTile)
    (p : Geometry.Position simulatorDim) (value : simulatorTile)
    (hoff : ¬slice.OnSlice (Blocks.blockIndex scale p)) :
    R.represented slice (simulator.place p value) =
      R.represented slice simulator := by
  funext q
  apply represented_place_of_blockIndex_ne R slice simulator p value q
  intro howner
  apply hoff
  rw [howner]
  exact Blocks.SliceEmbedding.onSlice_embed slice q

/-! ## Genuine one-step event specialization -/

/-- The unique Euclidean macroblock containing the physical cell placed by a
genuine source event. -/
def ownerBlock
    {d : ℕ} {Label : Type*} [DecidableEq Label]
    {S : System d Label} {before after : S.State}
    (scale : ℕ+)
    (event : System.OneStepEvent S before after) : Geometry.Position d :=
  Blocks.blockIndex scale event.position

/-- The raw `after` assembly of a real `OneStepEvent` is literally the raw
`before` assembly with the event's advertised cell placed.

This is only an adapter to the existing `OneStepEvent.after_eq` and
`System.attachState_val`; no second event notion is introduced. -/
theorem event_after_raw_eq_place
    {d : ℕ} {Label : Type*} [DecidableEq Label]
    {S : System d Label} {before after : S.State}
    (event : System.OneStepEvent S before after) :
    after.1 = before.1.place event.position event.tile := by
  have hraw :
      after.1 =
        (S.attachState before event.position event.tile event.canAttach).1 :=
    congrArg (fun state : S.State => state.1) event.after_eq
  calc
    after.1 =
        (S.attachState before event.position event.tile event.canAttach).1 :=
      hraw
    _ = before.1.place event.position event.tile :=
      S.attachState_val before event.position event.tile event.canAttach

/-- Exact content equation for the owner macroblock of a genuine one-step
event. -/
theorem extract_ownerBlock
    {d : ℕ} {Label : Type*} [DecidableEq Label]
    {S : System d Label} {before after : S.State}
    (scale : ℕ+)
    (event : System.OneStepEvent S before after) :
    Blocks.extract scale after.1 (ownerBlock scale event) =
      (Blocks.extract scale before.1 (ownerBlock scale event)).place
        (Blocks.offset scale event.position) event.tile := by
  rw [event_after_raw_eq_place event]
  simpa [ownerBlock] using
    extract_place_owner scale before.1 event.position event.tile

/-- Every extracted block other than the event's owner block is literally
unchanged by the genuine one-step event.

The hypothesis orientation intentionally matches
`Blocks.extract_place_of_blockIndex_ne`: owner first, queried block second. -/
theorem extract_off_ownerBlock
    {d : ℕ} {Label : Type*} [DecidableEq Label]
    {S : System d Label} {before after : S.State}
    (scale : ℕ+)
    (event : System.OneStepEvent S before after)
    (q : Geometry.Position d)
    (hblock : ownerBlock scale event ≠ q) :
    Blocks.extract scale after.1 q = Blocks.extract scale before.1 q := by
  rw [event_after_raw_eq_place event]
  exact Blocks.extract_place_of_blockIndex_ne
    scale before.1 event.position event.tile q
      (by simpa [ownerBlock] using hblock)

/-- Every represented target coordinate whose embedded macroblock is not the
event owner is unchanged. -/
theorem represented_off_ownerBlock
    {d targetDim : ℕ} {Label : Type*} [DecidableEq Label]
    {targetTile : Type*}
    {S : System d Label} {before after : S.State}
    (scale : ℕ+)
    (R : Blocks.Representation d targetDim scale
      (TileType d (GluePort Label)) targetTile)
    (slice : Blocks.SliceEmbedding targetDim d)
    (event : System.OneStepEvent S before after)
    (q : Geometry.Position targetDim)
    (hblock : ownerBlock scale event ≠ slice.embed q) :
    R.represented slice after.1 q = R.represented slice before.1 q := by
  rw [event_after_raw_eq_place event]
  exact represented_place_of_blockIndex_ne
    R slice before.1 event.position event.tile q
      (by simpa [ownerBlock] using hblock)

/-- Every represented coordinate changed by a genuine one-step event embeds to
that event's owner block. -/
theorem changed_represented_maps_to_ownerBlock
    {d targetDim : ℕ} {Label : Type*} [DecidableEq Label]
    {targetTile : Type*}
    {S : System d Label} {before after : S.State}
    (scale : ℕ+)
    (R : Blocks.Representation d targetDim scale
      (TileType d (GluePort Label)) targetTile)
    (slice : Blocks.SliceEmbedding targetDim d)
    (event : System.OneStepEvent S before after)
    (q : Geometry.Position targetDim)
    (hchange :
      R.represented slice after.1 q ≠ R.represented slice before.1 q) :
    slice.embed q = ownerBlock scale event := by
  by_contra hne
  apply hchange
  exact represented_off_ownerBlock scale R slice event q (Ne.symm hne)

/-- A genuine physical one-step event changes at most one represented target
coordinate. -/
theorem oneStepEvent_changes_at_most_one_represented_coordinate
    {d targetDim : ℕ} {Label : Type*} [DecidableEq Label]
    {targetTile : Type*}
    {S : System d Label} {before after : S.State}
    (scale : ℕ+)
    (R : Blocks.Representation d targetDim scale
      (TileType d (GluePort Label)) targetTile)
    (slice : Blocks.SliceEmbedding targetDim d)
    (event : System.OneStepEvent S before after)
    {q r : Geometry.Position targetDim}
    (hq :
      R.represented slice after.1 q ≠ R.represented slice before.1 q)
    (hr :
      R.represented slice after.1 r ≠ R.represented slice before.1 r) :
    q = r := by
  exact Blocks.SliceEmbedding.embed_injective slice
    ((changed_represented_maps_to_ownerBlock
      scale R slice event q hq).trans
      (changed_represented_maps_to_ownerBlock
        scale R slice event r hr).symm)

/-- If a genuine event's owner macroblock is off the embedded target slice,
then its represented target state is a stutter. -/
theorem represented_stutter_of_ownerBlock_offSlice
    {d targetDim : ℕ} {Label : Type*} [DecidableEq Label]
    {targetTile : Type*}
    {S : System d Label} {before after : S.State}
    (scale : ℕ+)
    (R : Blocks.Representation d targetDim scale
      (TileType d (GluePort Label)) targetTile)
    (slice : Blocks.SliceEmbedding targetDim d)
    (event : System.OneStepEvent S before after)
    (hoff : ¬slice.OnSlice (ownerBlock scale event)) :
    R.represented slice after.1 = R.represented slice before.1 := by
  rw [event_after_raw_eq_place event]
  exact represented_place_stutter_of_block_offSlice
    R slice before.1 event.position event.tile
      (by simpa [ownerBlock] using hoff)

end K7
end Section4
end Tile
