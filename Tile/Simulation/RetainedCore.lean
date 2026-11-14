/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.AnchorErasureReduction
public import Tile.Simulation.AnchorWalkback
public import Tile.Simulation.SafeSupport

@[expose] public section


/-!
# The erasure obligation, against a retained set of the construction's choosing

`Tile/Simulation/AnchorErasureReduction.lean` reduces the **prescribed** erasure
-- delete the anchors of the undecoded blocks, keep every other cell -- to a
closure hypothesis on that one fixed retained set, `keptCells`.  That set is too
rigid, and the rigidity is not cosmetic: a cell of an unfinished block whose only
support is that block's own claimed centre belongs to `keptCells` while its
parent does not, so the closure hypothesis fails there.  The paper's own return
path (Section 4.2.4) has exactly that shape.

`AnchorCoreExists` is the existential repair: it asks for *some* checkpoint with
the realization's image between the source and the realization, not for that one.
So the retained set should be the construction's to choose, and the only thing
fixed in advance is what the choice has to satisfy.

`RetainedCore` is that interface.  Four fields:

* `source_subset` -- nothing already present in the checkpoint is thrown away;
* `subset_kept` -- only occupied cells are kept, and never the anchor of a block
  that does not decode in the realization (so the restriction is again a
  checkpoint);
* `closed_finite` / `closed_omega` -- every retained placement keeps a retained
  supporting parent, which is what the causal-restriction theorem consumes;
* `image` -- retaining does not change the decoded image.

`anchorCoreExists_of_retainedCore` then produces the obligation.  The fourth
field is the only physical one; the rest are bookkeeping a construction can
arrange by defining its retained set as a closure along chosen parents.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation

open ATAM
open Blocks
open Blocks.Representation

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {anchor : Blocks.Offset simulatorDim scale}
  {S : System simulatorDim SimulatorLabel}

/-- **A retained set, and what it has to satisfy.** -/
structure RetainedCore
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (anchor : Blocks.Offset simulatorDim scale)
    (S : System simulatorDim SimulatorLabel) where
  /-- The cells retained, for a checkpoint source and a realization above it. -/
  keep : S.State → S.State → Set (Geometry.Position simulatorDim)
  /-- Nothing already present in the checkpoint is thrown away. -/
  source_subset : ∀ (s r : S.State), S.Producible s →
    R.AnchorDecoded slice anchor s.1 → S.Produces s r → s.1.support ⊆ keep s r
  /-- Only occupied cells are retained, and never the anchor of a block that
  does not decode in the realization. -/
  subset_kept : ∀ (s r : S.State), S.Producible s →
    R.AnchorDecoded slice anchor s.1 → S.Produces s r →
    keep s r ⊆ keptCells R slice anchor r.1
  /-- Every retained placement of a finite history keeps a retained parent. -/
  closed_finite : ∀ (s r : S.State), S.Producible s →
    R.AnchorDecoded slice anchor s.1 → S.Produces s r →
    ∀ {placements : List S.Placement} (run : S.PlacementRun s placements r),
      run.KeptSupportClosed S (keep s r)
  /-- The same along an omega history. -/
  closed_omega : ∀ (s r : S.State), S.Producible s →
    R.AnchorDecoded slice anchor s.1 → S.Produces s r →
    ∀ (run : S.OmegaSequence s)
      (trace : System.OmegaCausalProjection.OmegaPlacementTrace S run),
      run.limitState S = r → trace.KeptSupportClosed (keep s r)
  /-- Retaining does not change the decoded image.  The only physical field. -/
  image : ∀ (s r : S.State), S.Producible s →
    R.AnchorDecoded slice anchor s.1 → S.Produces s r →
    ∀ core : S.State, core.1.support = keep s r →
      Configuration.IsSubconfiguration core.1 r.1 →
        R.represented slice core.1 = R.represented slice r.1

/-- **The erasure obligation, from a retained set.** -/
theorem anchorCoreExists_of_retainedCore (htemperature : S.TemperatureOne)
    (C : RetainedCore R slice anchor S) : AnchorCoreExists R slice anchor S := by
  intro source realization hsource hcheck hprod
  obtain ⟨core, hsc, hbelow, hsupport, hcr⟩ :=
    System.OmegaCausalProjection.Produces.exists_restrictionCore S htemperature
      hprod (C.keep source realization)
      (C.source_subset source realization hsource hcheck hprod)
      (fun cell hcell =>
        (C.subset_kept source realization hsource hcheck hprod hcell).1)
      (fun {_} run => C.closed_finite source realization hsource hcheck hprod run)
      (fun run trace hlimit =>
        C.closed_omega source realization hsource hcheck hprod run trace hlimit)
  have himage :=
    C.image source realization hsource hcheck hprod core hsupport hbelow
  refine ⟨core, ?_, hsc, hcr, himage⟩
  intro y hy
  have hmem : cellOf scale (slice.embed y) anchor ∈ C.keep source realization := by
    rw [← hsupport]
    simpa [Configuration.mem_support] using hy
  have hkept :=
    C.subset_kept source realization hsource hcheck hprod hmem
  rw [himage]
  intro hnone
  exact hkept.2 ⟨y, rfl, hnone⟩

/-! ## 2. The retained set that works

Keep the whole checkpoint, and outside it keep exactly the occupied cells whose
macroblock decodes in the realization.

That is enough, and it needs no recursion along chosen parents.  A cell of an
unfinished block -- the return path's first tile, say -- is not in the source and
its block does not decode, so it is simply not retained, and neither is the
claimed centre it hangs from.  The dangerous same-block support is never
quantified over.

Three of `RetainedCore`'s four fields are proved here, from monotonicity alone.
What is left is the closure field, which is where
`Simulation.SafeSupportDiscipline` does its work: a retained placement lies in a
block that decodes in the realization, and each of the discipline's three
provenances puts the chosen parent in the retained set -- same block (so also in
a finally decoded block), the checkpoint (retained outright), or a block decoding
already then, which by `DecodedOnSlice.mono` still decodes at the end. -/

/-- The whole checkpoint, plus every occupied cell of a macroblock that decodes
in the realization. -/
def decodedKeep
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (s r : S.State) : Set (Geometry.Position simulatorDim) :=
  s.1.support ∪
    {p | p ∈ r.1.support ∧
      DecodedOnSlice R slice r.1 (Blocks.blockIndex scale p)}

theorem source_subset_decodedKeep (s r : S.State) :
    s.1.support ⊆ decodedKeep R slice s r := fun _ h => Or.inl h

/-- Nothing retained is the anchor of a block that fails to decode. -/
theorem decodedKeep_subset_keptCells {s r : S.State}
    (hcheck : R.AnchorDecoded slice anchor s.1)
    (hsub : Configuration.IsSubconfiguration s.1 r.1) :
    decodedKeep R slice s r ⊆ keptCells R slice anchor r.1 := by
  rintro p (hp | ⟨hp, hdec⟩)
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hp
    refine ⟨by rw [hsub p t ht]; exact Option.some_ne_none _, ?_⟩
    rintro ⟨y, hcell, hnone⟩
    obtain ⟨u, hu⟩ :=
      Option.ne_none_iff_exists'.mp (hcheck y (by rw [hcell]; exact hp))
    rw [R.represented_mono slice hsub y u hu] at hnone
    exact absurd hnone (Option.some_ne_none _)
  · refine ⟨hp, ?_⟩
    rintro ⟨y, hcell, hnone⟩
    obtain ⟨y', hy', hsome⟩ := hdec
    rw [← hcell, Blocks.blockIndex_cellOf] at hy'
    rw [slice.embed_injective hy', hnone] at hsome
    exact absurd hsome (by simp)

/-- **Retaining does not change the decoded image.**  Everything a decoding
block holds is retained, so its content is unchanged; and a subconfiguration
cannot decode where the realization does not. -/
theorem decodedKeep_image {s r core : S.State}
    (hsupport : core.1.support = decodedKeep R slice s r)
    (hbelow : Configuration.IsSubconfiguration core.1 r.1) :
    R.represented slice core.1 = R.represented slice r.1 := by
  funext y
  rcases hy : R.represented slice r.1 y with _ | t
  · rcases hc : R.represented slice core.1 y with _ | u
    · rfl
    · rw [R.represented_mono slice hbelow y u hc] at hy
      exact absurd hy (Option.some_ne_none _)
  · have hcontent : Blocks.extract scale core.1 (slice.embed y)
        = Blocks.extract scale r.1 (slice.embed y) := by
      funext off
      rcases hr : r.1 (Blocks.cellOf scale (slice.embed y) off) with _ | v
      · rcases hcc : core.1 (Blocks.cellOf scale (slice.embed y) off) with _ | w
        · simp [Blocks.extract, hr, hcc]
        · rw [hbelow _ w hcc] at hr
          exact absurd hr (Option.some_ne_none _)
      · have hmem : Blocks.cellOf scale (slice.embed y) off
            ∈ decodedKeep R slice s r := by
          refine Or.inr ⟨by simp [Configuration.mem_support, hr], ?_⟩
          exact ⟨y, by rw [Blocks.blockIndex_cellOf], by rw [hy]; simp⟩
        rw [← hsupport] at hmem
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hmem
        have := hbelow _ w hw
        rw [hr] at this
        simp [Blocks.extract, hr, hw, Option.some_injective _ this]
    rw [R.represented_apply, hcontent]
    exact hy

/-! ## 3. The closure field

The three-case argument, and then the history packaging it needs.

A retained placement lies in a block that decodes in the realization -- it cannot
lie in the checkpoint, because a placement's cell is vacant just before it and
the checkpoint sits below every prefix.  Each of the discipline's three
provenances then puts the chosen parent back in the retained set: the same block
is that same finally-decoded block; the checkpoint is retained outright; and a
block decoding already then still decodes at the end, by `DecodedOnSlice.mono`.

What the causal API wants on top of that is packaging: the discipline hands back
a cell occupied in the prefix state, and `KeptSupportClosed` wants it as either a
cell of the run's own start or a strictly earlier occurrence of this run.  The
induction below does that lifting, in the shape of
`PlacementRun.supportCertificate_of_temperatureOne`. -/

/-- A placed cell is never a cell of the checkpoint, so a retained placement sits
in a block that decodes in the realization. -/
theorem decoded_of_retained_placement {s r before : S.State}
    {p : Geometry.Position simulatorDim}
    (hsb : Configuration.IsSubconfiguration s.1 before.1)
    (hvac : before.1 p = none) (hmem : p ∈ decodedKeep R slice s r) :
    DecodedOnSlice R slice r.1 (Blocks.blockIndex scale p) := by
  rcases hmem with hsrc | hright
  · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hsrc
    rw [hsb p u hu] at hvac
    exact absurd hvac (Option.some_ne_none _)
  · exact hright.2

/-- Each of the discipline's three provenances retains the chosen parent. -/
theorem parent_mem_decodedKeep {s r before : S.State}
    {p q : Geometry.Position simulatorDim}
    {u : TileType simulatorDim (GluePort SimulatorLabel)}
    (hbr : Configuration.IsSubconfiguration before.1 r.1)
    (hq : before.1 q = some u)
    (hpdec : DecodedOnSlice R slice r.1 (Blocks.blockIndex scale p))
    (hprov : Blocks.blockIndex scale q = Blocks.blockIndex scale p ∨
      q ∈ s.1.support ∨
      DecodedOnSlice R slice before.1 (Blocks.blockIndex scale q)) :
    q ∈ decodedKeep R slice s r := by
  have hqr : q ∈ r.1.support := by
    rw [Configuration.mem_support, hbr q u hq]
    exact Option.some_ne_none _
  rcases hprov with hsame | hsrc | hdec
  · exact Or.inr ⟨hqr, by rw [hsame]; exact hpdec⟩
  · exact Or.inl hsrc
  · exact Or.inr ⟨hqr, DecodedOnSlice.mono hbr hdec⟩

/-! ## 3. The hypothesis, weakened to exactly what is used

`Simulation.SafeSupportDiscipline` asks the construction to classify the chosen
parent's *provenance*: same block, checkpoint, or already decoding.  Only two
consequences of that classification are ever used, and both can be asked for
directly, against a fixed realization:

* if the destination macroblock is empty, the parent's block decodes -- this is
  the launch obligation;
* if the destination cell is retained, so is the parent -- this is the closure.

The second is strictly weaker than the provenance classification, because it
permits a parent in a block that does not decode *yet* but is retained at the
end.  The quantifier order is the price: the parent is chosen after the
realization is fixed, so this form is unusable if some later theorem needs one
parent choice good for every realization at once.  The retained-set argument
does not: its certificate is built per run, and a run has one realization.

What must *not* be done is to weaken the provenance geometrically -- to allow any
parent in the slice, or in a finite halo of it, or merely in a face-adjacent
on-slice block.  A decoded block `A` can grow a path out into an undecoded
neighbour `H` and back into `A` at a fresh cell whose only positive parent is in
`H`; the returning cell is retained because `A` decodes, while the two cells of
`H` are deleted, and the restriction is then not producible.  Adjacency,
bounded excursion length and two-block containment all admit that execution.

That is a statement about the *hypothesis*, not about the paper.  In the paper's
own construction the cross-back does not happen, and the reason is chronological
rather than geometric: growth enters a block only along an input superside, an
input superside is launched only by a *completed* output superside of a
neighbour, and an output superside is built only after its owner's selection row
has completed -- that is, only after the owner decodes.  So while `H` is
undecoded it has no output superside to launch anything back out of, and the
`A → H → A` shape cannot arise through this mechanism.  A construction meeting
the hypothesis therefore has to supply that chronology, not a bound on how far a
path may wander.

Read those three clauses as statements about *every* positive bond, not about
the order in which tiles were laid down.  The order alone proves nothing: a
positive path replays in its own order from the same seed, with the same tile
types, so a cell that merely happens to be written earlier in the intended
construction is not thereby necessary, and neither the cell nor the tile type
carries the obligation (`Tile/ATAM/WitnessNotForced.lean`).  What discharges the
clauses is that no tile of a block has any positive bond into a neighbouring
block except across the declared interface -- a claim about the bond table and
the layout, which the intended chronology then merely describes.
-/

/-- **The two consequences, asked for directly.** -/
def RetainedSupportDiscipline
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (anchor : Blocks.Offset simulatorDim scale)
    (S : System simulatorDim SimulatorLabel) : Prop :=
  ∀ (s before r : S.State), R.AnchorDecoded slice anchor s.1 → S.Producible s →
    S.Produces s before → Configuration.IsSubconfiguration before.1 r.1 →
    ∀ (p : Geometry.Position simulatorDim)
      (t : TileType simulatorDim (GluePort SimulatorLabel)),
      S.CanAttach before p t →
      ∃ (e : Geometry.Direction simulatorDim)
        (u : TileType simulatorDim (GluePort SimulatorLabel)),
        0 < contribution S.glue.interactionLaw before.1 p t e ∧
          before.1 (Geometry.Position.translate e.step p) = some u ∧
          (p ∈ decodedKeep R slice s r →
            Geometry.Position.translate e.step p ∈ decodedKeep R slice s r) ∧
          (¬ Blocks.OccupiedBlock scale before.1 (Blocks.blockIndex scale p) →
            DecodedOnSlice R slice before.1
              (Blocks.blockIndex scale (Geometry.Position.translate e.step p)))

/-- **Classifying the provenance is one way to meet it.** -/
theorem retainedSupportDiscipline_of_safeSupport
    (H : SafeSupportDiscipline R slice anchor S) :
    RetainedSupportDiscipline R slice anchor S := by
  intro s before r hcheck hs hbefore hbr p t hattach
  obtain ⟨e, u, hcontrib, hq, hprov, hempty⟩ := H s before hcheck hs hbefore p t hattach
  refine ⟨e, u, hcontrib, hq, ?_, hempty⟩
  intro hmem
  have hsb : Configuration.IsSubconfiguration s.1 before.1 :=
    System.Produces.isSubconfiguration S hbefore
  have hvac : before.1 p = none := hattach.2.1
  exact parent_mem_decodedKeep hbr hq (decoded_of_retained_placement hsb hvac hmem) hprov

/-- **The launch obligation, from the weaker hypothesis.**

Instantiated at the seed with the realization taken to be the state itself, the
empty-block clause is `FreshBlockBondedToDecoded` unchanged. -/
theorem freshBlockBondedToDecoded_of_retainedSupport
    (H : RetainedSupportDiscipline R slice anchor S)
    (hseed : R.AnchorDecoded slice anchor S.seedState.1) :
    FreshBlockBondedToDecoded R slice S := by
  intro before cell tile hprod hattach hfresh
  obtain ⟨e, u, hcontrib, hocc, -, hempty⟩ :=
    H S.seedState before before hseed (System.seed_producible _) hprod
      (Configuration.isSubconfiguration_refl _) cell tile hattach
  obtain ⟨y, hy, hsome⟩ := hempty hfresh
  obtain ⟨target, htarget⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨e, u, hcontrib, hocc, y, hy, target, ?_⟩
  rw [← R.represented_apply slice before.1 y]
  exact htarget

/-- **One attachment, one retained parent.**

The discipline chooses the parent; the two lemmas above say the choice lands in
the retained set.  This is the whole physical content of the closure fields --
everything after it is chronological packaging. -/
theorem stepwise_decodedKeep (H : RetainedSupportDiscipline R slice anchor S)
    {s r : S.State} (hs : S.Producible s) (hcheck : R.AnchorDecoded slice anchor s.1)
    {before : S.State} {p : Geometry.Position simulatorDim}
    {t : TileType simulatorDim (GluePort SimulatorLabel)}
    (hbefore : S.Produces s before)
    (hbr : Configuration.IsSubconfiguration before.1 r.1)
    (hattach : S.CanAttach before p t) (hmem : p ∈ decodedKeep R slice s r) :
    ∃ (e : Geometry.Direction simulatorDim)
      (u : TileType simulatorDim (GluePort SimulatorLabel)),
      before.1 (Geometry.Position.translate e.step p) = some u ∧
        0 < bondStrength S.glue.interactionLaw t u e ∧
        Geometry.Position.translate e.step p ∈ decodedKeep R slice s r := by
  obtain ⟨e, u, hcontrib, hq, hprov, -⟩ := H s before r hcheck hs hbefore hbr p t hattach
  refine ⟨e, u, hq, ?_, hprov hmem⟩
  unfold contribution at hcontrib
  rw [hq] at hcontrib
  exact hcontrib

/-- **The closure field, for a finite history.**

The stepwise chooser is the discipline itself; the packaging is
`ATAM.System.PlacementRun.keptSupportClosed_of_stepwise`. -/
theorem keptSupportClosed_decodedKeep
    (htemperature : S.TemperatureOne) (H : RetainedSupportDiscipline R slice anchor S)
    {s r : S.State} (hs : S.Producible s) (hcheck : R.AnchorDecoded slice anchor s.1)
    (start : S.State) (history : List S.Placement)
    (run : S.PlacementRun start history r) (hstart : S.Produces s start) :
    run.KeptSupportClosed S (decodedKeep R slice s r) := by
  refine System.PlacementRun.keptSupportClosed_of_stepwise S htemperature _
    (fun before p t h hbefore =>
      System.Produces.trans S hbefore (System.FiniteProduces.toProduces S
        (Relation.ReflTransGen.single (S.canAttach_oneStep before p t h))))
    (fun before p t hbefore hbr hattach hmem =>
      stepwise_decodedKeep H hs hcheck hbefore hbr hattach hmem)
    start history run hstart

/-- **The closure field, for an omega history.**

The same stepwise chooser, packaged by
`ATAM.System.OmegaCausalProjection.OmegaPlacementTrace.keptSupportClosed_of_stepwise`.
The parent is chosen against the stage the attachment happened in; the retained
set is tested against the limit, which every stage lies below. -/
theorem keptSupportClosed_omega_decodedKeep
    (htemperature : S.TemperatureOne) (H : RetainedSupportDiscipline R slice anchor S)
    {s r : S.State} (hs : S.Producible s) (hcheck : R.AnchorDecoded slice anchor s.1)
    (run : S.OmegaSequence s)
    (trace : System.OmegaCausalProjection.OmegaPlacementTrace S run)
    (hlimit : run.limitState S = r) :
    trace.KeptSupportClosed (decodedKeep R slice s r) := by
  refine System.OmegaCausalProjection.OmegaPlacementTrace.keptSupportClosed_of_stepwise
    trace htemperature _
    (System.FiniteProduces.toProduces S Relation.ReflTransGen.refl)
    (fun before p t h hbefore =>
      System.Produces.trans S hbefore (System.FiniteProduces.toProduces S
        (Relation.ReflTransGen.single (S.canAttach_oneStep before p t h))))
    ?_
  intro before p t hbefore hbr hattach hmem
  rw [hlimit] at hbr
  exact stepwise_decodedKeep H hs hcheck hbefore hbr hattach hmem

/-- **The discipline is a retained set.**  All four fields, for the checkpoint
plus the finally decoding blocks. -/
def decodedRetainedCore (htemperature : S.TemperatureOne)
    (H : RetainedSupportDiscipline R slice anchor S) : RetainedCore R slice anchor S where
  keep := decodedKeep R slice
  source_subset := fun s r _ _ _ => source_subset_decodedKeep s r
  subset_kept := fun _ _ _ hcheck hprod =>
    decodedKeep_subset_keptCells hcheck (System.Produces.isSubconfiguration S hprod)
  closed_finite := fun s _ hs hcheck _ {_} run =>
    keptSupportClosed_decodedKeep htemperature H hs hcheck s _ run
      (System.FiniteProduces.toProduces S Relation.ReflTransGen.refl)
  closed_omega := fun _ _ hs hcheck _ run trace hlimit =>
    keptSupportClosed_omega_decodedKeep htemperature H hs hcheck run trace hlimit
  image := fun _ _ _ _ _ _ hsupport hbelow => decodedKeep_image hsupport hbelow

/-- **One provenance hypothesis discharges the erasure obligation.**

Together with `freshBlockBondedToDecoded_of_retainedSupport`, which discharges
the launch obligation from the same hypothesis, this is the five-to-four
reduction: `launch` and `erasure` are no longer independent assumptions about
the construction. -/
theorem anchorCoreExists_of_retainedSupport (htemperature : S.TemperatureOne)
    (H : RetainedSupportDiscipline R slice anchor S) :
    AnchorCoreExists R slice anchor S :=
  anchorCoreExists_of_retainedCore htemperature (decodedRetainedCore htemperature H)

/-- The same, from the provenance classification. -/
theorem anchorCoreExists_of_safeSupport (htemperature : S.TemperatureOne)
    (H : SafeSupportDiscipline R slice anchor S) :
    AnchorCoreExists R slice anchor S :=
  anchorCoreExists_of_retainedSupport htemperature
    (retainedSupportDiscipline_of_safeSupport H)

end Simulation
end Tile

namespace Tile.Simulation
#check @RetainedCore
#check @anchorCoreExists_of_retainedCore
#check @decodedKeep
#check @decodedKeep_subset_keptCells
#check @decodedKeep_image
#check @decoded_of_retained_placement
#check @parent_mem_decodedKeep
#check @RetainedSupportDiscipline
#check @retainedSupportDiscipline_of_safeSupport
#check @freshBlockBondedToDecoded_of_retainedSupport
#check @stepwise_decodedKeep
#check @keptSupportClosed_decodedKeep
#check @keptSupportClosed_omega_decodedKeep
#check @decodedRetainedCore
#check @anchorCoreExists_of_retainedSupport
#check @anchorCoreExists_of_safeSupport

#print axioms anchorCoreExists_of_retainedCore
#print axioms anchorCoreExists_of_safeSupport
end Tile.Simulation
