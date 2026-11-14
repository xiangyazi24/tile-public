/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.DoubleWindow
public import Tile.Negative.ForbiddenReplay

@[expose] public section


/-!
# Endpoint-aware critical replay

The first replayed tile is the critical placement itself.  Which copy can be
replayed is determined by an old positive parent that survives the splice.
The anchor certificate below states the exact parent-side equality and the
two-source vacancy needed for that placement; vacancy refers to the
pre-critical hybrid, never to a drawn or post-critical endpoint.
-/

namespace Tile
namespace Negative

open ATAM

/-- The two possible retained copies of a first critical placement.  In the
right case the source coordinates belong to the translated window and are
normalized back into the first window's coordinate frame. -/
inductive CriticalReplayAnchor
    {Label : Type*} [DecidableEq Label]
    {S : System 2 Label} {scale : ℕ+} {column : ℤ}
    {before : S.State} {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData S scale column before placement enabled)
    (window : Geometry.Window 2) (translation : Geometry.Position 2) : Type
  | left
      (parent_side : window data.parent = false)
      (child_vacant : Configuration.Vacant
        (Movies.hybridRaw window translation before.1 before.1)
        placement.position) :
      CriticalReplayAnchor data window translation
  | right
      (parent_side : (window.translate translation) data.parent = true)
      (child_vacant : Configuration.Vacant
        (Movies.hybridRaw window translation before.1 before.1)
        (Movies.normalizePosition translation placement.position)) :
      CriticalReplayAnchor data window translation

namespace CriticalReplayAnchor

variable {Label : Type*} [DecidableEq Label]
  {S : System 2 Label} {scale : ℕ+} {column : ℤ}
  {before : S.State} {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}
  {data : CriticalStepData S scale column before placement enabled}
  {window : Geometry.Window 2} {translation : Geometry.Position 2}

/-- Physical location at which the retained copy of the critical tile is
replayed. -/
def childPosition
    (anchor : CriticalReplayAnchor data window translation) :
    Geometry.Position 2 :=
  match anchor with
  | .left _ _ => placement.position
  | .right _ _ => Movies.normalizePosition translation placement.position

/-- Physical location of the corresponding retained old parent. -/
def parentPosition
    (anchor : CriticalReplayAnchor data window translation) :
    Geometry.Position 2 :=
  match anchor with
  | .left _ _ => data.parent
  | .right _ _ => Movies.normalizePosition translation data.parent

/-- Build the untranslated anchor from the exact forward-copy vacancy. -/
def leftOfForwardVacant
    (hparent : window data.parent = false)
    (hforward : Configuration.Vacant before.1
      (Geometry.Position.translate translation placement.position)) :
    CriticalReplayAnchor data window translation :=
  .left hparent (Movies.hybridRaw_vacant_original window translation
    before.1 before.1 placement.position data.child_vacant hforward)

/-- Build the translated-back anchor from the exact backward-copy vacancy. -/
def rightOfBackwardVacant
    (hparent : (window.translate translation) data.parent = true)
    (hbackward : Configuration.Vacant before.1
      (Movies.normalizePosition translation placement.position)) :
    CriticalReplayAnchor data window translation :=
  .right hparent (Movies.hybridRaw_vacant_normalized window translation
    before.1 before.1 placement.position hbackward data.child_vacant)

/-- Shift lemma in its abstract form.  Agreement of the two windows at the
old parent chooses a retained copy; the two directional vacancy facts make
the corresponding critical coordinate fresh. -/
theorem exists_of_parent_agreement
    (hparentAgreement : window data.parent =
      (window.translate translation) data.parent)
    (hforward : Configuration.Vacant before.1
      (Geometry.Position.translate translation placement.position))
    (hbackward : Configuration.Vacant before.1
      (Movies.normalizePosition translation placement.position)) :
    Nonempty (CriticalReplayAnchor data window translation) := by
  cases hparent : window data.parent with
  | false => exact ⟨leftOfForwardVacant hparent hforward⟩
  | true =>
      have hsecond : (window.translate translation) data.parent = true := by
        rw [← hparentAgreement]
        exact hparent
      exact ⟨rightOfBackwardVacant hsecond hbackward⟩

private theorem exists_parentTile :
    ∃ parentTile, before.1 data.parent = some parentTile := by
  cases hparent : before.1 data.parent with
  | none => exact (data.parent_mem hparent).elim
  | some parentTile => exact ⟨parentTile, rfl⟩

private theorem sourceRoute {parentTile : TileType 2 (GluePort Label)}
    (hparent : before.1 data.parent = some parentTile) :
    PositiveRouteStep S.glue.interactionLaw
      (data.parent, parentTile) (placement.position, placement.tile) := by
  have hparentAfter : data.after.1 data.parent = some parentTile := by
    rw [CriticalStepData.after, S.attachState_val]
    exact (Configuration.place_of_ne before.1 placement.tile
      data.parent_ne_child).trans hparent
  have hchildAfter : data.after.1 placement.position = some placement.tile := by
    rw [CriticalStepData.after, S.attachState_val]
    exact Configuration.place_same before.1 placement.position placement.tile
  exact PositiveRouteStep.of_bonded hparentAfter hchildAfter data.parent_bond

/-- Temperature one replays the critical tile from either certified retained
parent.  The returned history contains exactly one new placement; in
particular, this theorem never assumes that the endpoint already exists. -/
theorem replay
    (anchor : CriticalReplayAnchor data window translation)
    (htemperature : S.TemperatureOne) (hybrid : S.State)
    (hhybrid : hybrid.1 = Movies.hybridRaw window translation before.1 before.1) :
    ∃ next : S.State,
      S.FiniteProduces hybrid next ∧
        next.1 anchor.childPosition = some placement.tile ∧
          next.1 = hybrid.1.place anchor.childPosition placement.tile := by
  rcases exists_parentTile (data := data) with ⟨parentTile, hparent⟩
  have hroute := sourceRoute (data := data) hparent
  cases anchor with
  | left hparentSide hsourceVacant =>
      have hparentHybrid : hybrid.1 data.parent = some parentTile := by
        rw [hhybrid, Movies.hybridRaw_of_false _ _ _ _ hparentSide]
        exact hparent
      have hchildVacant :
          Configuration.Vacant hybrid.1 placement.position := by
        rw [hhybrid]
        exact hsourceVacant
      have hattach : S.CanAttach hybrid placement.position placement.tile :=
        System.CanAttach.of_positiveRouteStep S htemperature hybrid hparentHybrid
          enabled.1 hchildVacant hroute
      let next := S.attachState hybrid placement.position placement.tile hattach
      refine ⟨next, Relation.ReflTransGen.single
        (S.canAttach_oneStep hybrid _ _ hattach), ?_, ?_⟩
      · simp [childPosition, next]
      · simp [childPosition, next]
  | right hparentSide hsourceVacant =>
      have hparentNormalized :
          window (Movies.normalizePosition translation data.parent) = true := by
        simpa [Geometry.Window.translate, Movies.normalizePosition,
          Geometry.Position.translate, sub_eq_add_neg, add_comm] using
          hparentSide
      have hparentHybrid : hybrid.1
          (Movies.normalizePosition translation data.parent) = some parentTile := by
        rw [hhybrid, Movies.hybridRaw_of_true _ _ _ _ hparentNormalized]
        simpa [Movies.normalizePosition] using
          (Configuration.translate_apply (-translation) before.1
            data.parent).trans hparent
      have hchildVacant : Configuration.Vacant hybrid.1
          (Movies.normalizePosition translation placement.position) := by
        rw [hhybrid]
        exact hsourceVacant
      have htranslatedRoute : PositiveRouteStep S.glue.interactionLaw
          (Movies.normalizePosition translation data.parent, parentTile)
          (Movies.normalizePosition translation placement.position,
            placement.tile) := by
        simpa [Movies.normalizePosition] using hroute.translate (-translation)
      have hattach : S.CanAttach hybrid
          (Movies.normalizePosition translation placement.position)
          placement.tile :=
        System.CanAttach.of_positiveRouteStep S htemperature hybrid hparentHybrid
          enabled.1 hchildVacant htranslatedRoute
      let next := S.attachState hybrid
        (Movies.normalizePosition translation placement.position)
        placement.tile hattach
      refine ⟨next, Relation.ReflTransGen.single
        (S.canAttach_oneStep hybrid _ _ hattach), ?_, ?_⟩
      · simp [childPosition, next]
      · simp [childPosition, next]

/-- The Figure-4 geometry constructs a retained critical anchor uniformly.
The fresh tile's complete event-region classification supplies both vacancy
directions, while the occupied old parent forces agreement of the two window
copies. -/
theorem exists_ofFigure4
    {repeats : ℕ} {cut delta : ℤ} {shape : Witness.T18.Shape}
    {before : S.State} {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData S scale ((repeats : ℤ) + 1)
      before placement enabled)
    (context : Figure4PrefixGeometry scale repeats cut delta
      S.glue.interactionLaw before.1 shape) :
    Nonempty (CriticalReplayAnchor data context.firstDescriptor.toWindow
      (Blocks.scaleVector scale (Witness.T18.point delta 0))) := by
  let shift := Blocks.scaleVector scale (Witness.T18.point delta 0)
  have hchild := data.child_inCriticalReplayRegion
  have hagreeDescriptor := context.descriptors_agree_at_occupied_neighbor
    hchild data.parent_mem data.parent_bond.adjacent
  have hagreeWindow : context.firstDescriptor.toWindow data.parent =
      (context.firstDescriptor.toWindow.translate shift) data.parent := by
    simpa [shift, Figure4PrefixGeometry.secondDescriptor,
      Geometry.Window.FiniteOverride.toWindow_translate] using
      hagreeDescriptor
  apply exists_of_parent_agreement hagreeWindow
  · exact context.forwardReplayRegion_vacant hchild
  · exact context.backwardReplayRegion_vacant hchild

/-- End-to-end splice-and-first-replay theorem.  Equal finite flat signatures
produce the unequal hybrid, and the constructed retained anchor immediately
replays the critical tile at temperature one. -/
theorem spliceAndReplay_of_flatMovieSignature_eq
    {repeats : ℕ} {cut delta : ℤ} {shape : Witness.T18.Shape}
    {before : S.State} {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData S scale ((repeats : ℤ) + 1)
      before placement enabled)
    (context : Figure4PrefixGeometry scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (hseed : SupportWestWithNeighborMargin S.seed.support
      (Blocks.scaleInt scale * cut))
    {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements before)
    (htemperature : S.TemperatureOne)
    (hsignature : flatMovieSignature scale cut
        (Movies.bondMovieOf S.glue before.1
          context.firstDescriptor.toWindow placements) =
      flatMovieSignature scale (cut + delta)
        (Movies.bondMovieOf S.glue before.1
          context.secondDescriptor.toWindow placements)) :
    ∃ anchor : CriticalReplayAnchor data context.firstDescriptor.toWindow
        (Blocks.scaleVector scale (Witness.T18.point delta 0)),
      ∃ finish : S.State,
        S.FiniteProduces S.seedState finish ∧
          finish.1 anchor.childPosition = some placement.tile := by
  let certificate : UniformDoubleWindow S scale cut delta before :=
    UniformDoubleWindow.ofFigure4 S scale repeats cut delta before shape
      context hseed
  have hsignature' : flatMovieSignature scale cut
        (Movies.bondMovieOf S.glue before.1
          certificate.descriptor.toWindow placements) =
      flatMovieSignature scale (cut + delta)
        (Movies.bondMovieOf S.glue before.1
          (certificate.descriptor.translate
            (Blocks.scaleVector scale (Witness.T18.point delta 0))).toWindow
          placements) := by
    simpa [certificate, UniformDoubleWindow.ofFigure4,
      Figure4PrefixGeometry.secondDescriptor] using hsignature
  rcases certificate.splice_of_flatMovieSignature_eq run hsignature' with
    ⟨hybrid, hsplice, hhybrid⟩
  rcases exists_ofFigure4 data context with ⟨anchor⟩
  rcases anchor.replay htemperature hybrid hhybrid with
    ⟨finish, hreplay, hplaced, _hfinishRaw⟩
  exact ⟨anchor, finish, hsplice.trans hreplay, hplaced⟩

end CriticalReplayAnchor
end Negative
end Tile
