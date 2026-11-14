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

namespace Tile.Section4.Round3.RetentionHome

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

omit [DecidableEq TL] in
/-- **Every decoded block is retained whole.**  A cell of a finally decoded
geometric block either has that block as home, or is occupied transit, whose home
already decodes by `transit_authorized`. -/
theorem decodedKeep_subset_homeKeep {home : Position simulatorDim → Position simulatorDim}
    (htransit : ∀ st : S.State, S.Producible st →
      ∀ p : Position simulatorDim, st.1 p ≠ none → home p ≠ blockIndex scale p →
        DecodedOnSlice R slice st.1 (home p))
    {s r : S.State} (hr : S.Producible r) :
    decodedKeep R slice s r ⊆ homeKeep S R slice home s r := by
  rintro p (hp | ⟨hp, hdec⟩)
  · exact Or.inl hp
  · refine Or.inr ⟨hp, ?_⟩
    by_cases h : home p = blockIndex scale p
    · rw [h]; exact hdec
    · exact htransit r hr p hp h

omit [DecidableEq TL] in
/-- **No finally undecoded anchor is retained**, from `anchor_agree`. -/
theorem homeKeep_subset_keptCells {home : Position simulatorDim → Position simulatorDim}
    (hanchor : ∀ y : Position targetDim,
      home (cellOf scale (slice.embed y) anchor) = slice.embed y)
    {s r : S.State} (hcheck : R.AnchorDecoded slice anchor s.1)
    (hsub : Configuration.IsSubconfiguration s.1 r.1) :
    homeKeep S R slice home s r ⊆ keptCells R slice anchor r.1 := by
  rintro p (hp | ⟨hp, hdec⟩)
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hp
    refine ⟨by rw [hsub p t ht]; exact Option.some_ne_none _, ?_⟩
    rintro ⟨y, hcell, hnone⟩
    obtain ⟨u, hu⟩ :=
      Option.ne_none_iff_exists'.mp (hcheck y (by rw [hcell]; exact hp))
    rw [R.represented_mono slice hsub y u hu] at hnone
    exact absurd hnone (Option.some_ne_none _)
  · refine ⟨hp, ?_⟩
    rintro ⟨y, rfl, hnone⟩
    obtain ⟨y', hy', hsome⟩ := hdec
    rw [hanchor y] at hy'
    rw [slice.embed_injective hy', hnone] at hsome
    exact absurd hsome (by simp)

omit [DecidableEq TL] in
/-- **The image argument, from inclusion.**  A subconfiguration of `r` whose support
contains `decodedKeep` has `r`'s decoded image: every decoded block's content is
kept, and a subconfiguration cannot decode where `r` does not. -/
theorem represented_eq_of_decodedKeep_subset {s r core : S.State}
    (hsupport : decodedKeep R slice s r ⊆ core.1.support)
    (hbelow : Configuration.IsSubconfiguration core.1 r.1) :
    R.represented slice core.1 = R.represented slice r.1 := by
  funext y
  rcases hy : R.represented slice r.1 y with _ | t
  · rcases hc : R.represented slice core.1 y with _ | u
    · rfl
    · rw [R.represented_mono slice hbelow y u hc] at hy
      exact absurd hy (Option.some_ne_none _)
  · have hcontent : extract scale core.1 (slice.embed y)
        = extract scale r.1 (slice.embed y) := by
      funext off
      rcases hr : r.1 (cellOf scale (slice.embed y) off) with _ | v
      · rcases hcc : core.1 (cellOf scale (slice.embed y) off) with _ | w
        · simp [extract, hr, hcc]
        · rw [hbelow _ w hcc] at hr
          exact absurd hr (Option.some_ne_none _)
      · have hmem : cellOf scale (slice.embed y) off ∈ decodedKeep R slice s r := by
          refine Or.inr ⟨by simp [Configuration.mem_support, hr], ?_⟩
          exact ⟨y, by rw [blockIndex_cellOf], by rw [hy]; simp⟩
        have hmem' := hsupport hmem
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hmem'
        have := hbelow _ w hw
        rw [hr] at this
        simp [extract, hr, hw, Option.some_injective _ this]
    rw [Representation.represented_apply, hcontent]
    exact hy

/-- **One retained placement, one retained parent.**  A retained placement is not
a checkpoint cell, so its home decodes in `r`; `parent_safe` gives a parent, and
each of its three cases lands in the keeper (same home; checkpoint; home decoding
already, hence at the end by monotonicity). -/
theorem homeKeep_parent {home : Position simulatorDim → Position simulatorDim}
    (H : HomeInterfaces S R slice anchor home)
    {s before r : S.State} (hs : S.Producible s)
    (hcheck : R.AnchorDecoded slice anchor s.1) (hbefore : S.Produces s before)
    {p : Position simulatorDim} {t : TileType simulatorDim (GluePort SL)}
    (ha : S.CanAttach before p t) (hr : S.Produces (S.attachState before p t ha) r)
    (hmem : p ∈ homeKeep S R slice home s r) :
    ∃ (e : Direction simulatorDim) (u : TileType simulatorDim (GluePort SL)),
      before.1 (Position.translate e.step p) = some u ∧
      0 < bondStrength S.glue.interactionLaw t u e ∧
      Position.translate e.step p ∈ homeKeep S R slice home s r := by
  have hsb : Configuration.IsSubconfiguration s.1 before.1 :=
    System.Produces.isSubconfiguration S hbefore
  have hvac : before.1 p = none := ha.2.1
  have hbr : Configuration.IsSubconfiguration before.1 r.1 :=
    System.Produces.isSubconfiguration S
      (System.Produces.trans S (System.FiniteProduces.toProduces S
        (Relation.ReflTransGen.single (S.canAttach_oneStep before p t ha))) hr)
  have hdone : DecodedOnSlice R slice r.1 (home p) := by
    rcases hmem with hsrc | ⟨_, hd⟩
    · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hsrc
      rw [hsb p u hu] at hvac
      exact absurd hvac (Option.some_ne_none _)
    · exact hd
  obtain ⟨e, u, hq, hbond, hprov⟩ :=
    H.parent_safe s before hs hcheck hbefore p t ha r hr hdone
  refine ⟨e, u, hq, hbond, ?_⟩
  have hqr : Position.translate e.step p ∈ r.1.support := by
    rw [Configuration.mem_support, hbr _ u hq]
    exact Option.some_ne_none _
  rcases hprov with hsame | hsrc | hdec
  · exact Or.inr ⟨hqr, by rw [hsame]; exact hdone⟩
  · exact Or.inl hsrc
  · exact Or.inr ⟨hqr, DecodedOnSlice.mono hbr hdec⟩

/-- **The home retained core.**  `keep := homeKeep home`; source inclusion is the
left union; bad-anchor exclusion is `anchor_agree`; closure is `parent_safe`
through the realized-placement packagers of `RetainedCoreOwned`; image equality
is `decodedKeep ⊆ homeKeep` (from `transit_authorized`) and the inclusion form of
the image argument. -/
def homeRetainedCore (htemperature : S.TemperatureOne)
    {home : Position simulatorDim → Position simulatorDim}
    (H : HomeInterfaces S R slice anchor home) : RetainedCore R slice anchor S where
  keep := homeKeep S R slice home
  source_subset := fun _ _ _ _ _ _ h => Or.inl h
  subset_kept := fun _ _ _ hcheck hprod =>
    homeKeep_subset_keptCells H.anchor_agree hcheck
      (System.Produces.isSubconfiguration S hprod)
  closed_finite := by
    intro s r hs hcheck hprod placements run
    refine keptSupportClosed_of_realizedStepwise S (Reach := fun st => S.Produces s st)
      htemperature _
      (fun before p t h hbefore =>
        System.Produces.trans S hbefore (System.FiniteProduces.toProduces S
          (Relation.ReflTransGen.single (S.canAttach_oneStep before p t h))))
      ?_ s placements run (System.FiniteProduces.toProduces S Relation.ReflTransGen.refl)
    intro before p t hbefore hbr hval ha hmem
    exact homeKeep_parent H hs hcheck hbefore ha
      (produces_attach_of_realized ha hprod hbefore hbr hval) hmem
  closed_omega := by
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
    exact homeKeep_parent H hs hcheck hbefore ha
      (produces_attach_of_realized ha hprod hbefore hbr hval) hmem
  image := fun _ _ hs _ hprod core hsupport hbelow =>
    represented_eq_of_decodedKeep_subset
      (fun p hp => by
        rw [hsupport]
        exact decodedKeep_subset_homeKeep H.transit_authorized
          (System.Produces.trans S hs hprod) hp)
      hbelow

/-- **A6 from the home interfaces.** -/
theorem anchorCoreExists_of_homeInterfaces (htemperature : S.TemperatureOne)
    {home : Position simulatorDim → Position simulatorDim}
    (H : HomeInterfaces S R slice anchor home) : AnchorCoreExists R slice anchor S :=
  anchorCoreExists_of_retainedCore htemperature (homeRetainedCore htemperature H)

omit [DecidableEq TL] in
/-- **The geometric home is the old route.**  Under `SafeSupportDiscipline` the
geometric home `blockIndex` satisfies all three interfaces: anchors are in their
own block, there is no transit, and the discipline's provenance clause is
`parent_safe`. -/
theorem homeInterfaces_blockIndex_of_safeSupport
    (H : SafeSupportDiscipline R slice anchor S) :
    HomeInterfaces S R slice anchor (blockIndex scale) where
  anchor_agree y := blockIndex_cellOf scale _ _
  transit_authorized _ _ _ _ h := absurd rfl h
  parent_safe s before hs hcheck hbefore p t ha _ _ _ := by
    obtain ⟨e, u, hcontrib, hq, hprov, -⟩ := H s before hcheck hs hbefore p t ha
    refine ⟨e, u, hq, ?_, hprov⟩
    unfold contribution at hcontrib
    rw [hq] at hcontrib
    exact hcontrib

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

open Classical in
/-- **The support home of a transit relation** (the source analysis §3.3): a sender of `p` if
`p` is a transit cell of some sender, the geometric block otherwise.  Uniqueness
of the sender is not built in; `supportHome_eq_of_unique` uses it. -/
noncomputable def supportHome (scale : ℕ+)
    (transit : Position simulatorDim → Position simulatorDim → Prop)
    (p : Position simulatorDim) : Position simulatorDim :=
  if h : ∃ b, transit b p then Classical.choose h else blockIndex scale p

theorem supportHome_of_not_transit
    {transit : Position simulatorDim → Position simulatorDim → Prop}
    {p : Position simulatorDim} (h : ¬ ∃ b, transit b p) :
    supportHome scale transit p = blockIndex scale p := by
  classical
  unfold supportHome
  rw [dif_neg h]

theorem supportHome_spec
    {transit : Position simulatorDim → Position simulatorDim → Prop}
    {p : Position simulatorDim} (h : ∃ b, transit b p) :
    transit (supportHome scale transit p) p := by
  classical
  unfold supportHome
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- With a unique sender, the support home is that sender. -/
theorem supportHome_eq_of_unique
    {transit : Position simulatorDim → Position simulatorDim → Prop}
    {b p : Position simulatorDim} (hb : transit b p)
    (huniq : ∀ b', transit b' p → b' = b) :
    supportHome scale transit p = b :=
  huniq _ (supportHome_spec ⟨b, hb⟩)

omit [DecidableEq TL] in
/-- **The interfaces from transit data.**  Anchor agreement follows from anchor
freedom (no anchor cell is a transit cell); occupied-transit authorization from
authorization of every occupied transit cell by its sender; `parent_safe` is
stated for the resulting home.  No sender uniqueness is needed here. -/
theorem HomeInterfaces.of_transit
    {transit : Position simulatorDim → Position simulatorDim → Prop}
    (hfree : ∀ (y : Position targetDim) (b : Position simulatorDim),
      ¬ transit b (cellOf scale (slice.embed y) anchor))
    (hauth : ∀ st : S.State, S.Producible st → ∀ b p, transit b p →
      st.1 p ≠ none → DecodedOnSlice R slice st.1 b)
    (hparent : ∀ (s before : S.State), S.Producible s →
      R.AnchorDecoded slice anchor s.1 → S.Produces s before →
      ∀ (p : Position simulatorDim) (t : TileType simulatorDim (GluePort SL))
        (ha : S.CanAttach before p t) (r : S.State),
        S.Produces (S.attachState before p t ha) r →
        DecodedOnSlice R slice r.1 (supportHome scale transit p) →
        ∃ (e : Direction simulatorDim) (u : TileType simulatorDim (GluePort SL)),
          before.1 (Position.translate e.step p) = some u ∧
          0 < bondStrength S.glue.interactionLaw t u e ∧
          (supportHome scale transit (Position.translate e.step p)
              = supportHome scale transit p ∨
            Position.translate e.step p ∈ s.1.support ∨
            DecodedOnSlice R slice before.1
              (supportHome scale transit (Position.translate e.step p)))) :
    HomeInterfaces S R slice anchor (supportHome scale transit) where
  anchor_agree y := by
    rw [supportHome_of_not_transit (fun ⟨b, hb⟩ => hfree y b hb), blockIndex_cellOf]
  transit_authorized st hst p hp hne := by
    by_cases h : ∃ b, transit b p
    · exact hauth st hst _ p (supportHome_spec h) hp
    · exact absurd (supportHome_of_not_transit h) hne
  parent_safe := hparent

end Transit

/-! ## 3. The service field (the source analysis §4.1–§4.2) -/

section Service

open Tile.ATAM.R5Service

variable {L : Type} [DecidableEq L] {TL : Type} [DecidableEq TL] {scale : ℕ+}
  (U : System 3 L)
  (R : Representation 3 2 scale (Tile3 L) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3)

/-- **A good parent** of the attachment of `t` at `p` in `before`, relative to a
source `s` and a support home: a positive-strength neighbour already present whose
home is `p`'s, or which is a source cell, or whose home already decodes. -/
def GoodParent (home : Position 3 → Position 3) (s before : U.State)
    (p : Position 3) (t : Tile3 L) : Prop :=
  ∃ (e : Direction 3) (u : Tile3 L),
    before.1 (Position.translate e.step p) = some u ∧
    0 < bondStrength U.glue.interactionLaw t u e ∧
    (home (Position.translate e.step p) = home p ∨
      Position.translate e.step p ∈ s.1.support ∨
      DecodedOnSlice R slice before.1 (home (Position.translate e.step p)))

/-- **The birth-parent certificate of a state** (the source analysis §4.1): every legal
attachment has a good parent relative to the seed.  It speaks only about the
current state and a legal next placement, with no future realization. -/
def BirthParents (home : Position 3 → Position 3) (before : U.State) : Prop :=
  ∀ p t, U.CanAttach before p t → GoodParent U R slice home U.seedState before p t

/-- **The local service field** (the source analysis §4.2): at every realized world of a
producible state, every move served by a running job (the same `WorldAt` witness
that carries its authorization) has a good parent.  This is the per-step
certificate each pass must export. -/
def ServedParents (M : Model U (TileType 2 (GluePort TL)))
    (home : Position 3 → Position 3) : Prop :=
  ∀ (st : U.State) (w : World M), U.Producible st → WorldAt R slice M w st →
    ∀ (b : Macro) (sl : Slot M.auxCount) (p : Position 3) (t : Tile3 L),
      Serves M w b sl p t → GoodParent U R slice home U.seedState st p t

variable {U R slice}

omit [DecidableEq TL] in
/-- A good parent relative to a smaller source is one relative to a larger one. -/
theorem GoodParent.mono_source {home : Position 3 → Position 3}
    {s₀ s before : U.State} {p : Position 3} {t : Tile3 L}
    (hsub : Configuration.IsSubconfiguration s₀.1 s.1)
    (h : GoodParent U R slice home s₀ before p t) :
    GoodParent U R slice home s before p t := by
  obtain ⟨e, u, hq, hbond, hprov⟩ := h
  refine ⟨e, u, hq, hbond, ?_⟩
  rcases hprov with hsame | hsrc | hdec
  · exact Or.inl hsame
  · refine Or.inr (Or.inl ?_)
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hsrc
    rw [Configuration.mem_support, hsub _ v hv]
    exact Option.some_ne_none _
  · exact Or.inr (Or.inr hdec)

omit [DecidableEq TL] in
/-- **Birth parents from the service certificate.**  A legal attachment at a
realized world is served by a running job (`DispatchExact`), and the service
certificate gives its good parent. -/
theorem birthParents_of_served {M : Model U (TileType 2 (GluePort TL))}
    {home : Position 3 → Position 3}
    (hD : DispatchExact R slice M) (hS : ServedParents U R slice M home)
    {st : U.State} (hprod : U.Producible st) {w : World M} (hw : WorldAt R slice M w st) :
    BirthParents U R slice home st := by
  intro p t hcan
  obtain ⟨b, sl, hserve⟩ := (hD st hprod w hw p t).1 hcan
  exact hS st w hprod hw b sl p t hserve

/-- Birth parents on every state satisfying the global service invariant. -/
theorem birthParents_of_inv {M : Model U (TileType 2 (GluePort TL))}
    {home : Position 3 → Position 3}
    (hD : DispatchExact R slice M) (hS : ServedParents U R slice M home)
    {st : U.State} (hprod : U.Producible st) (hinv : Inv R slice M st) :
    BirthParents U R slice home st := by
  obtain ⟨⟨w, hw⟩, -⟩ := hinv
  exact birthParents_of_served hD hS hprod hw

/-- Birth parents on every producible state, from the attach-closed service
invariant with its limit clause (`inv_of_producible`). -/
theorem birthParents_of_attachClosed {M : Model U (TileType 2 (GluePort TL))}
    {home : Position 3 → Position 3}
    (hseed : Inv R slice M U.seedState) (hclosed : WorldAttachClosed R slice M)
    (hlimit : ∀ run : U.OmegaSequence U.seedState,
      (∀ n, Inv R slice M (run.state n)) → Inv R slice M (run.limitState U))
    (hD : DispatchExact R slice M) (hS : ServedParents U R slice M home)
    {st : U.State} (hprod : U.Producible st) :
    BirthParents U R slice home st :=
  birthParents_of_inv hD hS hprod (inv_of_producible hseed hclosed hlimit hprod)

omit [DecidableEq TL] in
/-- **Ordinary invariant induction** along a finite production (no fairness). -/
theorem invariant_along_finite (I : U.State → Prop)
    (hstep : ∀ {a b : U.State}, I a → U.OneStep a b → I b)
    {s before : U.State} (h : U.FiniteProduces s before) (hs : I s) : I before := by
  change Relation.ReflTransGen U.OneStep s before at h
  induction h with
  | refl => exact hs
  | tail _ hone ih => exact hstep ih hone

omit [DecidableEq TL] in
/-- **the source analysis §4.1 induction lemma.**  An invariant holding at every checkpoint and
closed under steps, which carries birth parents, gives the future-filtered
provenance along every finite production from a checkpoint.  The final decode
and the suffix are not used. -/
theorem provenance_of_inductive_birthParents (home : Position 3 → Position 3)
    (Checkpoint I : U.State → Prop)
    (hinit : ∀ s, U.Producible s → Checkpoint s → I s)
    (hstep : ∀ {a b : U.State}, I a → U.OneStep a b → I b)
    (hparents : ∀ before, I before → BirthParents U R slice home before) :
    ∀ (s before : U.State), U.Producible s → Checkpoint s →
      U.FiniteProduces s before → ∀ p t, U.CanAttach before p t →
        GoodParent U R slice home s before p t := by
  intro s before hs hcheck hsb p t hatt
  have hi : I before := invariant_along_finite I hstep hsb (hinit s hs hcheck)
  exact (hparents before hi p t hatt).mono_source (System.Produces.isSubconfiguration U hs)

variable {anchor : Offset 3 scale}

omit [DecidableEq TL] in
/-- **`parent_safe` from birth parents on every producible state.**  `before` is
producible (it is produced from a producible checkpoint); its birth parent is good
relative to the seed, hence relative to the checkpoint. -/
theorem parentSafe_of_birthParents {home : Position 3 → Position 3}
    (hB : ∀ st : U.State, U.Producible st → BirthParents U R slice home st) :
    ∀ (s before : U.State), U.Producible s →
      R.AnchorDecoded slice anchor s.1 → U.Produces s before →
      ∀ (p : Position 3) (t : Tile3 L) (ha : U.CanAttach before p t) (r : U.State),
        U.Produces (U.attachState before p t ha) r →
        DecodedOnSlice R slice r.1 (home p) →
        ∃ (e : Direction 3) (u : Tile3 L),
          before.1 (Position.translate e.step p) = some u ∧
          0 < bondStrength U.glue.interactionLaw t u e ∧
          (home (Position.translate e.step p) = home p ∨
            Position.translate e.step p ∈ s.1.support ∨
            DecodedOnSlice R slice before.1 (home (Position.translate e.step p))) := by
  intro s before hs _ hbefore p t ha _ _ _
  exact (hB before (System.Produces.trans U hs hbefore) p t ha).mono_source
    (System.Produces.isSubconfiguration U hs)

/-- **The home interfaces from the service layer**: anchor agreement and
occupied-transit authorization, plus the service certificate on an attach-closed
service invariant. -/
theorem homeInterfaces_of_service {M : Model U (TileType 2 (GluePort TL))}
    {home : Position 3 → Position 3}
    (hanchor : ∀ y : Position 2, home (cellOf scale (slice.embed y) anchor) = slice.embed y)
    (htransit : ∀ st : U.State, U.Producible st →
      ∀ p : Position 3, st.1 p ≠ none → home p ≠ blockIndex scale p →
        DecodedOnSlice R slice st.1 (home p))
    (hseed : Inv R slice M U.seedState) (hclosed : WorldAttachClosed R slice M)
    (hlimit : ∀ run : U.OmegaSequence U.seedState,
      (∀ n, Inv R slice M (run.state n)) → Inv R slice M (run.limitState U))
    (hD : DispatchExact R slice M) (hS : ServedParents U R slice M home) :
    HomeInterfaces U R slice anchor home where
  anchor_agree := hanchor
  transit_authorized := htransit
  parent_safe := parentSafe_of_birthParents
    (fun _ hst => birthParents_of_attachClosed hseed hclosed hlimit hD hS hst)

/-- **A6 from the service layer.** -/
theorem anchorCoreExists_of_service (htemperature : U.TemperatureOne)
    {M : Model U (TileType 2 (GluePort TL))} {home : Position 3 → Position 3}
    (hanchor : ∀ y : Position 2, home (cellOf scale (slice.embed y) anchor) = slice.embed y)
    (htransit : ∀ st : U.State, U.Producible st →
      ∀ p : Position 3, st.1 p ≠ none → home p ≠ blockIndex scale p →
        DecodedOnSlice R slice st.1 (home p))
    (hseed : Inv R slice M U.seedState) (hclosed : WorldAttachClosed R slice M)
    (hlimit : ∀ run : U.OmegaSequence U.seedState,
      (∀ n, Inv R slice M (run.state n)) → Inv R slice M (run.limitState U))
    (hD : DispatchExact R slice M) (hS : ServedParents U R slice M home) :
    AnchorCoreExists R slice anchor U :=
  anchorCoreExists_of_homeInterfaces htemperature
    (homeInterfaces_of_service hanchor htransit hseed hclosed hlimit hD hS)

end Service

#print axioms homeKeep_blockIndex
#print axioms decodedKeep_subset_homeKeep
#print axioms homeKeep_subset_keptCells
#print axioms represented_eq_of_decodedKeep_subset
#print axioms homeKeep_parent
#print axioms homeRetainedCore
#print axioms anchorCoreExists_of_homeInterfaces
#print axioms homeInterfaces_blockIndex_of_safeSupport
#print axioms supportHome_eq_of_unique
#print axioms HomeInterfaces.of_transit
#print axioms GoodParent.mono_source
#print axioms birthParents_of_served
#print axioms birthParents_of_inv
#print axioms birthParents_of_attachClosed
#print axioms invariant_along_finite
#print axioms provenance_of_inductive_birthParents
#print axioms parentSafe_of_birthParents
#print axioms homeInterfaces_of_service
#print axioms anchorCoreExists_of_service

end Tile.Section4.Round3.RetentionHome
