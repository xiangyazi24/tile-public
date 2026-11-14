/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.RetainedCore
public import Tile.ATAM.OmegaReplay

@[expose] public section


/-!
# An owner-based retained set, and the physical facts it needs

`RetainedCore.decodedKeep` retains the checkpoint plus every occupied cell whose
*geometric* macroblock decodes in the realization.  A construction whose
programs deliver material into a neighbouring block (a parent's delivery path
inside a child) cannot use that set without a separate proof that geometry and
program ownership agree.  This file retains by *logical* ownership instead:

  `ownedKeep owner s r = supp s ∪ {p ∈ supp r | done r (owner r p)}`,

where `owner r p` is the target block whose program is credited with the tile at
`p` in the realization `r`, and `done r b` says `b` decodes in `r`.

`RetentionFacts owner atoms` collects what that set needs, and
`ownedRetainedCore` turns it into a `RetainedCore`, hence (at temperature one)
into `AnchorCoreExists` (`anchorCoreExists_of_retentionFacts`).

**The fields of `RetentionFacts` are the open physics; nothing here proves them.**

* `anchor_owned` -- an occupied anchor of block `b` is credited to `b`;
* `witness_owned` -- every cell of the finite decode witness `atoms r b` of a
  decoded block is occupied and credited to a decoded owner;
* `witness_decodes` -- a subconfiguration agreeing with `r` on the witness
  decodes to the same tile (a finite observation lemma about the decoder);
* `finite_closed` / `omega_closed` -- every retained placement of every actual
  history has an earlier retained positive parent.

The adapter is bookkeeping: source inclusion, bad-anchor exclusion (via
`anchor_owned` and representation monotonicity), and image equality (via the
witness fields and monotonicity).

Section 3 derives both closure fields from one one-attachment statement,
`RetainedParentAtStep`, which is guarded by a real continuation to the
realization.  The existing packagers
`PlacementRun.keptSupportClosed_of_stepwise` and
`OmegaPlacementTrace.keptSupportClosed_of_stepwise` ask for a parent at *every*
legal attachment below the realization -- including attachments of a tile other
than the one the realization holds there -- which the guarded statement does not
supply.  So they are not used; instead the packaging is redone with the extra
premise `realization p = some t`, which every actual placement satisfies, and
that premise plus `Produces.replayFromIntermediate` produces the continuation.
No hypothesis is weakened on the way.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation

open ATAM
open Blocks
open Blocks.Representation

/-! ## 1. Stepwise packagers that only see realized placements -/

section Packaging

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **Finite packager, realized placements only.**

`PlacementRun.keptSupportClosed_of_stepwise` with the stepwise hypothesis asked
only for attachments whose tile is the realization's tile at that cell.  The
proof is the same induction; the actual placement of the run always meets the
extra premise, by `final_value_of_mem`. -/
theorem keptSupportClosed_of_realizedStepwise (S : System d Label)
    {realization : S.State} {Reach : S.State → Prop}
    (htemperature : S.TemperatureOne) (K : Set (Geometry.Position d))
    (hreach : ∀ (before : S.State) (p : Geometry.Position d)
        (t : TileType d (GluePort Label)) (h : S.CanAttach before p t),
      Reach before → Reach (S.attachState before p t h))
    (hstep : ∀ (before : S.State) (p : Geometry.Position d)
        (t : TileType d (GluePort Label)),
      Reach before →
      Configuration.IsSubconfiguration before.1 realization.1 →
      realization.1 p = some t →
      S.CanAttach before p t → p ∈ K →
      ∃ (e : Geometry.Direction d) (u : TileType d (GluePort Label)),
        before.1 (Geometry.Position.translate e.step p) = some u ∧
          0 < bondStrength S.glue.interactionLaw t u e ∧
          Geometry.Position.translate e.step p ∈ K) :
    ∀ (start : S.State) (history : List S.Placement)
      (run : S.PlacementRun start history realization),
      Reach start → run.KeptSupportClosed S K := by
  intro start history
  induction history generalizing start with
  | nil =>
      intro _ _ child
      exact child.elim0
  | cons placement rest ih =>
      intro run hstart child hchild
      have hsub : Configuration.IsSubconfiguration start.1 realization.1 :=
        run.isSubconfiguration S
      have hval : realization.1 placement.position = some placement.tile :=
        run.final_value_of_mem S (by simp)
      cases run with
      | @cons _ _ _ _ enabled tail =>
        obtain ⟨i, hi⟩ := child
        cases i with
        | zero =>
            obtain ⟨e, u, hq, hbond, hqK⟩ :=
              hstep start placement.position placement.tile hstart hsub hval enabled hchild
            refine ⟨⟨System.PlacementSupportParent.initial
              (Geometry.Position.translate e.step placement.position, u) hq, ?_⟩, hqK⟩
            change ThresholdRouteStep S.temperature S.glue.interactionLaw
              (Geometry.Position.translate e.step placement.position, u)
              (placement.position, placement.tile)
            refine ⟨e, rfl, ?_⟩
            change S.temperature = 1 at htemperature
            rw [htemperature]
            exact hbond
        | succ i =>
            have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
            have hnext : Reach
                (S.attachState start placement.position placement.tile enabled) :=
              hreach start placement.position placement.tile enabled hstart
            obtain ⟨⟨parent, hthreshold⟩, hedge⟩ :=
              ih _ tail hnext (⟨i, hi'⟩ : S.PlacementOccurrence rest) hchild
            cases parent with
            | initial parentNode hpresent =>
                rw [S.attachState_val] at hpresent
                by_cases hposition : parentNode.1 = placement.position
                · rcases parentNode with ⟨parentPosition, parentTile⟩
                  simp only at hposition
                  subst parentPosition
                  simp only [Configuration.place_same] at hpresent
                  have htile : parentTile = placement.tile := Option.some.inj hpresent.symm
                  subst parentTile
                  exact ⟨⟨System.PlacementSupportParent.prior
                    (⟨0, by simp⟩ : S.PlacementOccurrence (placement :: rest))
                    (Nat.succ_pos i), hthreshold⟩, hedge⟩
                · have hstartParent : start.1 parentNode.1 = some parentNode.2 := by
                    simpa [Configuration.place_of_ne start.1 placement.tile hposition]
                      using hpresent
                  exact ⟨⟨System.PlacementSupportParent.initial parentNode hstartParent,
                    hthreshold⟩, hedge⟩
            | prior parentOccurrence hbefore =>
                exact ⟨⟨System.PlacementSupportParent.prior
                  ⟨parentOccurrence.1 + 1, by simp [parentOccurrence.2]⟩
                  (Nat.add_lt_add_right hbefore 1), hthreshold⟩, hedge⟩

/-- **Omega packager, realized placements only.**

`OmegaPlacementTrace.keptSupportClosed_of_stepwise` with the stepwise hypothesis
asked only for attachments whose tile is the limit's tile at that cell.  The
trace's own placement at time `n` is present at stage `n + 1`, hence in the
limit, so it always meets the extra premise. -/
theorem omegaKeptSupportClosed_of_realizedStepwise (S : System d Label)
    {start : S.State} {source : S.OmegaSequence start}
    (trace : System.OmegaCausalProjection.OmegaPlacementTrace S source)
    (htemperature : S.TemperatureOne) (K : Set (Geometry.Position d))
    {Reach : S.State → Prop} (hstart : Reach start)
    (hreach : ∀ (before : S.State) (p : Geometry.Position d)
        (t : TileType d (GluePort Label)) (h : S.CanAttach before p t),
      Reach before → Reach (S.attachState before p t h))
    (hstep : ∀ (before : S.State) (p : Geometry.Position d)
        (t : TileType d (GluePort Label)),
      Reach before →
      Configuration.IsSubconfiguration before.1 (source.limitState S).1 →
      (source.limitState S).1 p = some t →
      S.CanAttach before p t → p ∈ K →
      ∃ (e : Geometry.Direction d) (u : TileType d (GluePort Label)),
        before.1 (Geometry.Position.translate e.step p) = some u ∧
          0 < bondStrength S.glue.interactionLaw t u e ∧
          Geometry.Position.translate e.step p ∈ K) :
    trace.KeptSupportClosed K := by
  have hstage : ∀ n, Reach (source.state n) := by
    intro n
    induction n with
    | zero => rwa [source.start]
    | succ n ih =>
        rw [trace.state_succ n]
        exact hreach _ _ _ _ ih
  intro child hchild
  have hval : (source.limitState S).1 (trace.placement child).position
      = some (trace.placement child).tile := by
    have hle := source.stage_le_limitRaw S (child + 1)
    have hat : (source.state (child + 1)).1 (trace.placement child).position
        = some (trace.placement child).tile := by
      rw [trace.state_succ child, S.attachState_val, Configuration.place_same]
    exact hle _ _ hat
  obtain ⟨e, u, hq, hbond, hqK⟩ :=
    hstep (source.state child) (trace.placement child).position
      (trace.placement child).tile (hstage child)
      (source.stage_le_limitRaw S child) hval (trace.enabled child) hchild
  have htemp : S.temperature = 1 := htemperature
  rcases trace.stage_value_source_or_prior child hq with hsource | ⟨j, hj, hposition, htile⟩
  · refine ⟨⟨System.OmegaCausalProjection.OmegaSupportParent.initial
      (Geometry.Position.translate e.step (trace.placement child).position, u)
      hsource, ?_⟩, hqK⟩
    exact ⟨e, rfl, by rw [htemp]; exact hbond⟩
  · refine ⟨⟨System.OmegaCausalProjection.OmegaSupportParent.prior j hj,
      ⟨e, hposition.symm, ?_⟩⟩, ?_⟩
    · rw [htemp]
      show (1 : ℕ) ≤ bondStrength S.glue.interactionLaw (trace.placement child).tile
        (trace.placement j).tile e
      rw [htile]
      exact hbond
    · change (trace.placement j).position ∈ K
      rw [hposition]
      exact hqK

/-- Attaching the realization's own tile at a cell below the realization stays
below the realization. -/
theorem attachState_le_of_value (S : System d Label) {before r : S.State}
    {p : Geometry.Position d} {t : TileType d (GluePort Label)}
    (ha : S.CanAttach before p t)
    (hbr : Configuration.IsSubconfiguration before.1 r.1) (hval : r.1 p = some t) :
    Configuration.IsSubconfiguration (S.attachState before p t ha).1 r.1 := by
  intro q v hq
  rw [S.attachState_val] at hq
  by_cases hqp : q = p
  · subst hqp
    rw [Configuration.place_same] at hq
    rw [hval, hq]
  · rw [Configuration.place_of_ne before.1 t hqp] at hq
    exact hbr q v hq

end Packaging

/-! ## 2. The owner-based retained set -/

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]

section Owned

variable (S : System simulatorDim SimulatorLabel)
  (R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel)))
  (slice : Blocks.SliceEmbedding targetDim simulatorDim)
  (anchor : Blocks.Offset simulatorDim scale)

/-- Target block `b` decodes in the realization `r`. -/
def done (r : S.State) (b : Geometry.Position targetDim) : Prop :=
  R.represented slice r.1 b ≠ none

/-- The whole checkpoint, plus every occupied realization cell credited to a
block that decodes in the realization.  `owner r p` is proof-side attribution
(which target block's program owns the tile at `p`), not tile data. -/
def ownedKeep
    (owner : S.State → Geometry.Position simulatorDim → Geometry.Position targetDim)
    (s r : S.State) : Set (Geometry.Position simulatorDim) :=
  s.1.support ∪
    {p | p ∈ r.1.support ∧ done S R slice r (owner r p)}

/-- **What the owner-based retained set needs.**  These are the open R5 physical
obligations for a chosen `owner` and decode-witness map `atoms`; this file proves
none of them, only that together they give `AnchorCoreExists`.

Deviation from the proposal: the proposal fixed dimensions `3` and `2`; here the
dimensions are generic.  The field statements are otherwise verbatim. -/
structure RetentionFacts
    (owner : S.State → Geometry.Position simulatorDim → Geometry.Position targetDim)
    (atoms : S.State → Geometry.Position targetDim →
      Finset (Geometry.Position simulatorDim)) : Prop where
  /-- No foreign program is credited with an occupied anchor. -/
  anchor_owned :
    ∀ (r : S.State), S.Producible r → ∀ b : Geometry.Position targetDim,
      r.1 (Blocks.cellOf scale (slice.embed b) anchor) ≠ none →
      owner r (Blocks.cellOf scale (slice.embed b) anchor) = b
  /-- Every positive observation used for an actual decode is retained. -/
  witness_owned :
    ∀ (r : S.State), S.Producible r →
      ∀ (b : Geometry.Position targetDim) (t : TileType targetDim (GluePort TargetLabel)),
        R.represented slice r.1 b = some t →
        ∀ p ∈ atoms r b,
          p ∈ r.1.support ∧ done S R slice r (owner r p)
  /-- Preserving those observations preserves that particular decode.  A finite
  observation lemma about the physical decoder, not a restatement of A6. -/
  witness_decodes :
    ∀ (r core : S.State), S.Producible r →
      Configuration.IsSubconfiguration core.1 r.1 →
      ∀ (b : Geometry.Position targetDim) (t : TileType targetDim (GluePort TargetLabel)),
        R.represented slice r.1 b = some t →
        (∀ p ∈ atoms r b, core.1 p = r.1 p) →
        R.represented slice core.1 b = some t
  /-- Every retained placement of every actual finite history has an earlier
  retained positive parent. -/
  finite_closed :
    ∀ (s r : S.State), S.Producible s →
      R.AnchorDecoded slice anchor s.1 → S.Produces s r →
      ∀ {placements : List S.Placement}
        (run : S.PlacementRun s placements r),
        run.KeptSupportClosed S (ownedKeep S R slice owner s r)
  /-- The same on one global omega trace. -/
  omega_closed :
    ∀ (s r : S.State), S.Producible s →
      R.AnchorDecoded slice anchor s.1 → S.Produces s r →
      ∀ (run : S.OmegaSequence s)
        (trace : System.OmegaCausalProjection.OmegaPlacementTrace S run),
        run.limitState S = r →
        trace.KeptSupportClosed (ownedKeep S R slice owner s r)

variable {S R slice anchor}

/-- Nothing retained is the anchor of a block that fails to decode. -/
theorem ownedKeep_subset_keptCells
    {owner : S.State → Geometry.Position simulatorDim → Geometry.Position targetDim}
    (hanchor : ∀ (r : S.State), S.Producible r → ∀ b : Geometry.Position targetDim,
      r.1 (Blocks.cellOf scale (slice.embed b) anchor) ≠ none →
      owner r (Blocks.cellOf scale (slice.embed b) anchor) = b)
    {s r : S.State} (hr : S.Producible r)
    (hcheck : R.AnchorDecoded slice anchor s.1)
    (hsub : Configuration.IsSubconfiguration s.1 r.1) :
    ownedKeep S R slice owner s r ⊆ keptCells R slice anchor r.1 := by
  rintro p (hp | ⟨hp, hdone⟩)
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hp
    refine ⟨by rw [hsub p t ht]; exact Option.some_ne_none _, ?_⟩
    rintro ⟨y, hcell, hnone⟩
    obtain ⟨u, hu⟩ :=
      Option.ne_none_iff_exists'.mp (hcheck y (by rw [hcell]; exact hp))
    rw [R.represented_mono slice hsub y u hu] at hnone
    exact absurd hnone (Option.some_ne_none _)
  · refine ⟨hp, ?_⟩
    rintro ⟨y, rfl, hnone⟩
    have hown := hanchor r hr y hp
    rw [hown] at hdone
    exact hdone hnone

/-- **Retaining does not change the decoded image**, from the witness fields. -/
theorem ownedKeep_image
    {owner : S.State → Geometry.Position simulatorDim → Geometry.Position targetDim}
    {atoms : S.State → Geometry.Position targetDim → Finset (Geometry.Position simulatorDim)}
    (hwitness : ∀ (r : S.State), S.Producible r →
      ∀ (b : Geometry.Position targetDim) (t : TileType targetDim (GluePort TargetLabel)),
        R.represented slice r.1 b = some t →
        ∀ p ∈ atoms r b, p ∈ r.1.support ∧ done S R slice r (owner r p))
    (hdecodes : ∀ (r core : S.State), S.Producible r →
      Configuration.IsSubconfiguration core.1 r.1 →
      ∀ (b : Geometry.Position targetDim) (t : TileType targetDim (GluePort TargetLabel)),
        R.represented slice r.1 b = some t →
        (∀ p ∈ atoms r b, core.1 p = r.1 p) →
        R.represented slice core.1 b = some t)
    {s r core : S.State} (hr : S.Producible r)
    (hsupport : core.1.support = ownedKeep S R slice owner s r)
    (hbelow : Configuration.IsSubconfiguration core.1 r.1) :
    R.represented slice core.1 = R.represented slice r.1 := by
  funext y
  rcases hy : R.represented slice r.1 y with _ | t
  · rcases hc : R.represented slice core.1 y with _ | u
    · rfl
    · rw [R.represented_mono slice hbelow y u hc] at hy
      exact absurd hy (Option.some_ne_none _)
  · refine hdecodes r core hr hbelow y t hy ?_
    intro p hp
    have hmem : p ∈ ownedKeep S R slice owner s r :=
      Or.inr (hwitness r hr y t hy p hp)
    rw [← hsupport] at hmem
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hmem
    rw [hw, hbelow p w hw]

/-- **The owner-based retained core.**  `keep := ownedKeep`; the two closure
fields are `H`'s; source inclusion is the left union; bad-anchor exclusion is
`anchor_owned` plus monotonicity; image equality is the witness fields plus
monotonicity. -/
def ownedRetainedCore
    (owner : S.State → Geometry.Position simulatorDim → Geometry.Position targetDim)
    (atoms : S.State → Geometry.Position targetDim → Finset (Geometry.Position simulatorDim))
    (H : RetentionFacts S R slice anchor owner atoms) : RetainedCore R slice anchor S where
  keep := ownedKeep S R slice owner
  source_subset := fun _ _ _ _ _ _ h => Or.inl h
  subset_kept := fun _ _ hs hcheck hprod =>
    ownedKeep_subset_keptCells H.anchor_owned (System.Produces.trans S hs hprod) hcheck
      (System.Produces.isSubconfiguration S hprod)
  closed_finite := H.finite_closed
  closed_omega := H.omega_closed
  image := fun _ _ hs _ hprod _ hsupport hbelow =>
    ownedKeep_image H.witness_owned H.witness_decodes
      (System.Produces.trans S hs hprod) hsupport hbelow

/-- The proposal's name for the same adapter. -/
abbrev r5RetainedCore
    (owner : S.State → Geometry.Position simulatorDim → Geometry.Position targetDim)
    (atoms : S.State → Geometry.Position targetDim → Finset (Geometry.Position simulatorDim))
    (H : RetentionFacts S R slice anchor owner atoms) : RetainedCore R slice anchor S :=
  ownedRetainedCore owner atoms H

/-- **A6 from the retention facts.**  Conditional on `H`, whose fields are the
open physics. -/
theorem anchorCoreExists_of_retentionFacts (htemperature : S.TemperatureOne)
    (owner : S.State → Geometry.Position simulatorDim → Geometry.Position targetDim)
    (atoms : S.State → Geometry.Position targetDim → Finset (Geometry.Position simulatorDim))
    (H : RetentionFacts S R slice anchor owner atoms) :
    AnchorCoreExists R slice anchor S :=
  anchorCoreExists_of_retainedCore htemperature (ownedRetainedCore owner atoms H)

/-! ## 3. Both closure fields from one guarded attachment statement -/

variable (S R slice anchor) in
/-- **One attachment, one retained parent, along a real continuation.**  The
proposal's §4.1 statement, verbatim up to generic dimensions.  Open physics. -/
def RetainedParentAtStep
    (owner : S.State → Geometry.Position simulatorDim → Geometry.Position targetDim) :
    Prop :=
  ∀ (s before : S.State), S.Producible s →
    R.AnchorDecoded slice anchor s.1 → S.Produces s before →
    ∀ (p : Geometry.Position simulatorDim) (t : TileType simulatorDim (GluePort SimulatorLabel))
      (ha : S.CanAttach before p t) (r : S.State),
      S.Produces (S.attachState before p t ha) r →
      p ∈ ownedKeep S R slice owner s r →
      ∃ (e : Geometry.Direction simulatorDim)
        (u : TileType simulatorDim (GluePort SimulatorLabel)),
        before.1 (Geometry.Position.translate e.step p) = some u ∧
        0 < bondStrength S.glue.interactionLaw t u e ∧
        Geometry.Position.translate e.step p ∈ ownedKeep S R slice owner s r

/-- The continuation premise, from a realized attachment below the realization. -/
theorem produces_attach_of_realized {s before r : S.State}
    {p : Geometry.Position simulatorDim} {t : TileType simulatorDim (GluePort SimulatorLabel)}
    (ha : S.CanAttach before p t) (hprod : S.Produces s r) (hbefore : S.Produces s before)
    (hbr : Configuration.IsSubconfiguration before.1 r.1) (hval : r.1 p = some t) :
    S.Produces (S.attachState before p t ha) r := by
  have hsa : S.Produces s (S.attachState before p t ha) :=
    System.Produces.trans S hbefore (System.FiniteProduces.toProduces S
      (Relation.ReflTransGen.single (S.canAttach_oneStep before p t ha)))
  exact System.Produces.replayFromIntermediate S hprod
    (System.Produces.isSubconfiguration S hsa) (attachState_le_of_value S ha hbr hval)

/-- **`finite_closed` from `RetainedParentAtStep`.** -/
theorem finite_closed_of_retainedParentAtStep (htemperature : S.TemperatureOne)
    {owner : S.State → Geometry.Position simulatorDim → Geometry.Position targetDim}
    (H : RetainedParentAtStep S R slice anchor owner) :
    ∀ (s r : S.State), S.Producible s →
      R.AnchorDecoded slice anchor s.1 → S.Produces s r →
      ∀ {placements : List S.Placement}
        (run : S.PlacementRun s placements r),
        run.KeptSupportClosed S (ownedKeep S R slice owner s r) := by
  intro s r hs hcheck hprod placements run
  refine keptSupportClosed_of_realizedStepwise S (Reach := fun st => S.Produces s st)
    htemperature _
    (fun before p t h hbefore =>
      System.Produces.trans S hbefore (System.FiniteProduces.toProduces S
        (Relation.ReflTransGen.single (S.canAttach_oneStep before p t h))))
    ?_ s placements run (System.FiniteProduces.toProduces S Relation.ReflTransGen.refl)
  intro before p t hbefore hbr hval ha hmem
  exact H s before hs hcheck hbefore p t ha r
    (produces_attach_of_realized ha hprod hbefore hbr hval) hmem

/-- **`omega_closed` from `RetainedParentAtStep`.** -/
theorem omega_closed_of_retainedParentAtStep (htemperature : S.TemperatureOne)
    {owner : S.State → Geometry.Position simulatorDim → Geometry.Position targetDim}
    (H : RetainedParentAtStep S R slice anchor owner) :
    ∀ (s r : S.State), S.Producible s →
      R.AnchorDecoded slice anchor s.1 → S.Produces s r →
      ∀ (run : S.OmegaSequence s)
        (trace : System.OmegaCausalProjection.OmegaPlacementTrace S run),
        run.limitState S = r →
        trace.KeptSupportClosed (ownedKeep S R slice owner s r) := by
  intro s r hs hcheck hprod run trace hlimit
  subst hlimit
  refine omegaKeptSupportClosed_of_realizedStepwise S trace htemperature _
    (Reach := fun st => S.Produces s st)
    (System.FiniteProduces.toProduces S Relation.ReflTransGen.refl)
    (fun before p t h hbefore =>
      System.Produces.trans S hbefore (System.FiniteProduces.toProduces S
        (Relation.ReflTransGen.single (S.canAttach_oneStep before p t h))))
    ?_
  intro before p t hbefore hbr hval ha hmem
  exact H s before hs hcheck hbefore p t ha _
    (produces_attach_of_realized ha hprod hbefore hbr hval) hmem

/-- **`RetentionFacts` from the three non-closure fields and
`RetainedParentAtStep`.** -/
theorem RetentionFacts.of_retainedParentAtStep (htemperature : S.TemperatureOne)
    {owner : S.State → Geometry.Position simulatorDim → Geometry.Position targetDim}
    {atoms : S.State → Geometry.Position targetDim → Finset (Geometry.Position simulatorDim)}
    (hanchor : ∀ (r : S.State), S.Producible r → ∀ b : Geometry.Position targetDim,
      r.1 (Blocks.cellOf scale (slice.embed b) anchor) ≠ none →
      owner r (Blocks.cellOf scale (slice.embed b) anchor) = b)
    (hwitness : ∀ (r : S.State), S.Producible r →
      ∀ (b : Geometry.Position targetDim) (t : TileType targetDim (GluePort TargetLabel)),
        R.represented slice r.1 b = some t →
        ∀ p ∈ atoms r b, p ∈ r.1.support ∧ done S R slice r (owner r p))
    (hdecodes : ∀ (r core : S.State), S.Producible r →
      Configuration.IsSubconfiguration core.1 r.1 →
      ∀ (b : Geometry.Position targetDim) (t : TileType targetDim (GluePort TargetLabel)),
        R.represented slice r.1 b = some t →
        (∀ p ∈ atoms r b, core.1 p = r.1 p) →
        R.represented slice core.1 b = some t)
    (H : RetainedParentAtStep S R slice anchor owner) :
    RetentionFacts S R slice anchor owner atoms where
  anchor_owned := hanchor
  witness_owned := hwitness
  witness_decodes := hdecodes
  finite_closed := finite_closed_of_retainedParentAtStep htemperature H
  omega_closed := omega_closed_of_retainedParentAtStep htemperature H

end Owned

end Simulation
end Tile

namespace Tile.Simulation
#check @RetentionFacts
#check @ownedRetainedCore
#check @r5RetainedCore
#check @anchorCoreExists_of_retentionFacts
#check @RetainedParentAtStep
#check @finite_closed_of_retainedParentAtStep
#check @omega_closed_of_retainedParentAtStep
#check @RetentionFacts.of_retainedParentAtStep

#print axioms anchorCoreExists_of_retentionFacts
#print axioms finite_closed_of_retainedParentAtStep
#print axioms omega_closed_of_retainedParentAtStep
#print axioms RetentionFacts.of_retainedParentAtStep
end Tile.Simulation
