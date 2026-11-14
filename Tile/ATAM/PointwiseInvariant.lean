/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Replay

@[expose] public section


/-!
# Pointwise invariants of producible assemblies

A property of *one occupied cell and its tile* that the seed satisfies and that
one legal attachment preserves holds throughout every producible assembly —
finite or omega.

The omega half is free, and that is the point of restricting to *pointwise*
invariants.  An omega production's result is the pointwise union of its stages
(`limitRaw_eq_some_iff`), so an occupied cell of the limit is already occupied,
with the same tile, at some finite stage.  No fairness, no schedule, and no
birth order enters.

This is the induction principle a provenance argument wants: "every tile of this
family occurs only at cells of this shape" is exactly a pointwise invariant, and
proving it needs only the seed's own occupancy plus a one-step case analysis
over what can bond to what.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]


/-! ## What one attachment supplies

A tile that attaches has a positively bonded neighbour already present.  That is
the only physical input the provenance induction needs, and it is exactly what
`attachmentStrength_pos_iff` gives once the temperature is positive. -/

/-- An attaching tile exhibits an occupied neighbour it bonds to positively. -/
theorem exists_supporting_neighbour (S : System d Label) {before : S.State}
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hattach : S.CanAttach before p tile) :
    ∃ (direction : Geometry.Direction d)
      (neighbour : TileType d (GluePort Label)),
      before.1 (Geometry.Position.translate direction.step p) =
        some neighbour ∧
        0 < bondStrength S.glue.interactionLaw tile neighbour direction := by
  have hpos : 0 < attachmentStrength S.glue.interactionLaw before.1 p tile :=
    lt_of_lt_of_le S.temperature_pos hattach.2.2
  rcases (attachmentStrength_pos_iff S.glue.interactionLaw before.1 p tile).mp
    hpos with ⟨direction, hside⟩
  refine ⟨direction, ?_⟩
  unfold SupportingSide contribution at hside
  cases hneighbour : before.1 (Geometry.Position.translate direction.step p) with
  | none =>
      rw [hneighbour] at hside
      exact absurd hside (by simp)
  | some neighbour =>
      refine ⟨neighbour, rfl, ?_⟩
      rw [hneighbour] at hside
      exact hside

/-- A property of occupied cells that holds throughout a state. -/
def PointwiseHolds (S : System d Label)
    (P : Geometry.Position d → TileType d (GluePort Label) → Prop)
    (state : S.State) : Prop :=
  ∀ p tile, state.1 p = some tile → P p tile

/-- One legal attachment preserves a pointwise invariant, given the step rule. -/
theorem PointwiseHolds.step (S : System d Label)
    {P : Geometry.Position d → TileType d (GluePort Label) → Prop}
    (hstep : ∀ (before : S.State) (p : Geometry.Position d)
      (tile : TileType d (GluePort Label)),
      PointwiseHolds S P before → S.CanAttach before p tile → P p tile)
    {before after : S.State} (hbefore : PointwiseHolds S P before)
    (hone : S.OneStep before after) : PointwiseHolds S P after := by
  rcases (S.oneStep_iff_exists_canAttach before after).mp hone with
    ⟨position, tile, hattach, rfl⟩
  intro q value hvalue
  rw [S.attachState_val before position tile hattach] at hvalue
  by_cases hq : q = position
  · subst hq
    rw [Configuration.place_same] at hvalue
    rw [← Option.some.inj hvalue]
    exact hstep before q tile hbefore hattach
  · rw [Configuration.place_of_ne _ _ hq] at hvalue
    exact hbefore q value hvalue

/-- Every stage of an omega run is reached from the initial state by a finite
production. -/
theorem omega_stage_finiteProduces (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) (stage : ℕ) :
    S.FiniteProduces initial (run.state stage) := by
  change Relation.ReflTransGen S.OneStep initial (run.state stage)
  induction stage with
  | zero => rw [run.start]
  | succ k ih => exact ih.tail (run.step k)

/-- A pointwise invariant survives a finite production. -/
theorem PointwiseHolds.finiteProduces (S : System d Label)
    {P : Geometry.Position d → TileType d (GluePort Label) → Prop}
    (hstep : ∀ (before : S.State) (p : Geometry.Position d)
      (tile : TileType d (GluePort Label)),
      PointwiseHolds S P before → S.CanAttach before p tile → P p tile)
    {before after : S.State} (hbefore : PointwiseHolds S P before)
    (hproduces : S.FiniteProduces before after) :
    PointwiseHolds S P after := by
  change Relation.ReflTransGen S.OneStep before after at hproduces
  induction hproduces with
  | refl => exact hbefore
  | tail _ hone ih => exact PointwiseHolds.step S hstep ih hone

/-- A pointwise invariant survives a finite-or-omega production.  The omega case
costs nothing: the limit is the pointwise union of the stages, so an occupied
cell of the limit is occupied with the same tile at some finite stage. -/
theorem PointwiseHolds.produces (S : System d Label)
    {P : Geometry.Position d → TileType d (GluePort Label) → Prop}
    (hstep : ∀ (before : S.State) (p : Geometry.Position d)
      (tile : TileType d (GluePort Label)),
      PointwiseHolds S P before → S.CanAttach before p tile → P p tile)
    {before after : S.State} (hbefore : PointwiseHolds S P before)
    (hproduces : S.Produces before after) :
    PointwiseHolds S P after := by
  rcases hproduces with hfinite | homega
  · exact PointwiseHolds.finiteProduces S hstep hbefore hfinite
  · rcases homega with ⟨run, hresult⟩
    subst after
    intro q value hvalue
    rcases (run.limitRaw_eq_some_iff S q value).mp hvalue with ⟨stage, hstage⟩
    exact PointwiseHolds.finiteProduces S hstep hbefore
      (omega_stage_finiteProduces S run stage) q value hstage

/-- The principle in the form a provenance argument uses: an invariant the seed
satisfies and one attachment preserves holds in every producible assembly. -/
theorem pointwise_of_producible (S : System d Label)
    {P : Geometry.Position d → TileType d (GluePort Label) → Prop}
    (hseed : PointwiseHolds S P S.seedState)
    (hstep : ∀ (before : S.State) (p : Geometry.Position d)
      (tile : TileType d (GluePort Label)),
      PointwiseHolds S P before → S.CanAttach before p tile → P p tile)
    {assembly : S.State} (hproducible : S.Produces S.seedState assembly) :
    PointwiseHolds S P assembly :=
  PointwiseHolds.produces S hstep hseed hproducible

/-! ## A region no attachment can enter

The shortest consequence of the principle, and the one a reserved region wants.
If the seed occupies nothing in the region, and no legal attachment into the
region is possible from a state whose occupied cells all lie outside it, then no
producible assembly ever occupies the region.  The invariant is "this occurrence
is outside the region", which is pointwise, so the omega half is free.

Note what the second hypothesis is allowed to assume: the region is still empty.
That is what makes it a first-contact statement rather than a global one, and it
is what a boundary census supplies -- every supporter of a first entrant lies
outside the region, so only the region's oriented boundary has to be examined. -/

theorem region_vacant_of_producible (S : System d Label)
    (region : Geometry.Position d → Prop)
    (hseed : ∀ p, region p → S.seedState.1 p = none)
    (hno : ∀ (before : S.State) (p : Geometry.Position d)
        (tile : TileType d (GluePort Label)),
      (∀ q value, before.1 q = some value → ¬ region q) →
      region p → ¬ S.CanAttach before p tile)
    {assembly : S.State} (hproducible : S.Produces S.seedState assembly) :
    ∀ p, region p → assembly.1 p = none := by
  have hpointwise :
      PointwiseHolds S (fun p _ => ¬ region p) assembly := by
    refine pointwise_of_producible S ?_ ?_ hproducible
    · intro p tile hp hregion
      rw [hseed p hregion] at hp
      exact Option.some_ne_none tile hp.symm
    · intro before p tile hbefore hattach hregion
      exact hno before p tile hbefore hregion hattach
  intro p hregion
  cases hvalue : assembly.1 p with
  | none => rfl
  | some tile => exact absurd hregion (hpointwise p tile hvalue)

/-! ## Configuration-dependent occurrence invariants

A certificate argument wants more than a property of the pair `(cell, tile)`: it
wants to say that an occurrence carries a certificate *elsewhere in the same
assembly* — that the witnesses licensing it are already present.  Such a
property mentions the whole configuration, so the pointwise principle above does
not apply to it verbatim.

It applies again as soon as the property is monotone in the configuration, and a
certificate is monotone by construction, because growth never removes a witness.
The omega half stays free for the same reason as before, with one extra step: an
occurrence of the limit already occurs at a finite stage, and monotonicity
carries its certificate from that stage to the limit.

This is not the patch certificate of `Tile/Gadgets/Contract.lean`.  That one
enumerates the concrete states of a bounded footprint and derives safety for
finite local runs out of declared starts; it is a state-space table, and its
size is the size of the region's reachable set.  This one carries a property of
*one occurrence* through the whole system, finite and infinite alike, and its
cost is one case analysis per attachment.  Use the table where the region is
small and the states are few; use this where the claim is about every
occurrence of an unbounded assembly. -/

/-- A property of one occupied cell, its tile, and the assembly it sits in. -/
def StatewiseHolds (S : System d Label)
    (P : S.State → Geometry.Position d → TileType d (GluePort Label) → Prop)
    (state : S.State) : Prop :=
  ∀ p tile, state.1 p = some tile → P state p tile

/-- Growth never invalidates the property of an occurrence already present. -/
def StatewiseMonotone (S : System d Label)
    (P : S.State → Geometry.Position d → TileType d (GluePort Label) → Prop) :
    Prop :=
  ∀ (small large : S.State),
    Configuration.IsSubconfiguration small.1 large.1 →
    ∀ p tile, P small p tile → P large p tile

/-- A property that does not look at the assembly is monotone for free. -/
theorem statewiseMonotone_of_pointwise (S : System d Label)
    (P : Geometry.Position d → TileType d (GluePort Label) → Prop) :
    StatewiseMonotone S (fun _ p tile => P p tile) :=
  fun _ _ _ _ _ hP => hP

/-- Monotone occurrence properties are closed under conjunction, which is how a
joint invariant carrying two payloads is assembled. -/
theorem StatewiseMonotone.and (S : System d Label)
    {P Q : S.State → Geometry.Position d →
      TileType d (GluePort Label) → Prop}
    (hP : StatewiseMonotone S P) (hQ : StatewiseMonotone S Q) :
    StatewiseMonotone S (fun state p tile => P state p tile ∧ Q state p tile) :=
  fun small large hsub p tile hboth =>
    ⟨hP small large hsub p tile hboth.1, hQ small large hsub p tile hboth.2⟩

/-- A monotone statewise invariant is in particular preserved by one legal
attachment, once the newborn occurrence is covered by the step rule. -/
theorem StatewiseHolds.step (S : System d Label)
    {P : S.State → Geometry.Position d → TileType d (GluePort Label) → Prop}
    (hmono : StatewiseMonotone S P)
    (hstep : ∀ (before : S.State) (p : Geometry.Position d)
      (tile : TileType d (GluePort Label))
      (hattach : S.CanAttach before p tile),
      StatewiseHolds S P before →
      P (S.attachState before p tile hattach) p tile)
    {before after : S.State} (hbefore : StatewiseHolds S P before)
    (hone : S.OneStep before after) : StatewiseHolds S P after := by
  rcases (S.oneStep_iff_exists_canAttach before after).mp hone with
    ⟨position, tile, hattach, rfl⟩
  have hsub : Configuration.IsSubconfiguration before.1
      (S.attachState before position tile hattach).1 := by
    rw [S.attachState_val before position tile hattach]
    exact Configuration.isSubconfiguration_place hattach.2.1
  intro q value hvalue
  rw [S.attachState_val before position tile hattach] at hvalue
  by_cases hq : q = position
  · subst hq
    rw [Configuration.place_same] at hvalue
    rw [← Option.some.inj hvalue]
    exact hstep before q tile hattach hbefore
  · rw [Configuration.place_of_ne _ _ hq] at hvalue
    exact hmono before _ hsub q value (hbefore q value hvalue)

/-- A monotone statewise invariant survives a finite production. -/
theorem StatewiseHolds.finiteProduces (S : System d Label)
    {P : S.State → Geometry.Position d → TileType d (GluePort Label) → Prop}
    (hmono : StatewiseMonotone S P)
    (hstep : ∀ (before : S.State) (p : Geometry.Position d)
      (tile : TileType d (GluePort Label))
      (hattach : S.CanAttach before p tile),
      StatewiseHolds S P before →
      P (S.attachState before p tile hattach) p tile)
    {before after : S.State} (hbefore : StatewiseHolds S P before)
    (hproduces : S.FiniteProduces before after) :
    StatewiseHolds S P after := by
  change Relation.ReflTransGen S.OneStep before after at hproduces
  induction hproduces with
  | refl => exact hbefore
  | tail _ hone ih => exact StatewiseHolds.step S hmono hstep ih hone

/-- A monotone statewise invariant survives a finite-or-omega production. -/
theorem StatewiseHolds.produces (S : System d Label)
    {P : S.State → Geometry.Position d → TileType d (GluePort Label) → Prop}
    (hmono : StatewiseMonotone S P)
    (hstep : ∀ (before : S.State) (p : Geometry.Position d)
      (tile : TileType d (GluePort Label))
      (hattach : S.CanAttach before p tile),
      StatewiseHolds S P before →
      P (S.attachState before p tile hattach) p tile)
    {before after : S.State} (hbefore : StatewiseHolds S P before)
    (hproduces : S.Produces before after) :
    StatewiseHolds S P after := by
  rcases hproduces with hfinite | homega
  · exact StatewiseHolds.finiteProduces S hmono hstep hbefore hfinite
  · rcases homega with ⟨run, hresult⟩
    subst after
    intro q value hvalue
    rcases (run.limitRaw_eq_some_iff S q value).mp hvalue with ⟨stage, hstage⟩
    have hstageHolds : StatewiseHolds S P (run.state stage) :=
      StatewiseHolds.finiteProduces S hmono hstep hbefore
        (omega_stage_finiteProduces S run stage)
    exact hmono (run.state stage) (run.limitState S)
      (run.stage_le_limitRaw S stage) q value (hstageHolds q value hstage)

/-- A certificate's requirements: a family of demanded occurrences, all present
in the assembly.  This is the shape every certificate clause takes, and it is
monotone for the trivial reason that growth removes nothing. -/
def RequirementsMet (S : System d Label)
    (need : Geometry.Position d → TileType d (GluePort Label) → Prop)
    (state : S.State) : Prop :=
  ∀ q v, need q v → state.1 q = some v

theorem requirementsMet_mono (S : System d Label)
    {need : Geometry.Position d → TileType d (GluePort Label) → Prop}
    {small large : S.State}
    (hsub : Configuration.IsSubconfiguration small.1 large.1)
    (hsmall : RequirementsMet S need small) :
    RequirementsMet S need large :=
  fun q v hneed => hsub q v (hsmall q v hneed)

/-- The certificate principle: a monotone occurrence invariant that the seed
satisfies and that one attachment establishes for the newborn holds at every
occurrence of every producible assembly. -/
theorem statewise_of_producible (S : System d Label)
    {P : S.State → Geometry.Position d → TileType d (GluePort Label) → Prop}
    (hmono : StatewiseMonotone S P)
    (hseed : StatewiseHolds S P S.seedState)
    (hstep : ∀ (before : S.State) (p : Geometry.Position d)
      (tile : TileType d (GluePort Label))
      (hattach : S.CanAttach before p tile),
      StatewiseHolds S P before →
      P (S.attachState before p tile hattach) p tile)
    {assembly : S.State} (hproducible : S.Produces S.seedState assembly) :
    StatewiseHolds S P assembly :=
  StatewiseHolds.produces S hmono hstep hseed hproducible

end System
end ATAM
end Tile
