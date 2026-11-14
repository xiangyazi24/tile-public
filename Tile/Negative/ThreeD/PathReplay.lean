/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.ThreeD.Replay
public import Tile.Negative.ThreeD.DoubleWindowClassify
public import Tile.Geometry.WalkConstancy

@[expose] public section


/-!
# Route extraction and critical replay for a three-dimensional simulator

This is the three-dimensional counterpart of `Tile/Negative/PathReplay.lean`.
Its subject is the *route* half of the Figure-7 argument, the half that
`ThreeD/Replay.lean` deliberately left open: given a first box-critical
placement in the repaired six-block region, extract a genuine finite path of
positive bonds through the fresh cell, and replay it against a translated copy
of the double window until it reaches a macroblock that clean mapping forbids.

## What the third axis changes, and what it does not

*The graph theory does not change.*  Loop erasure is
`SimpleGraph.Walk.takeUntil`/`dropUntil` on the binding graph of the assembly,
and both are dimension-generic; they are reused verbatim, not restated.

*The region does change.*  In the plane the critical region is two
macroblocks, so "enumerate the two blocks" is a complete case analysis.  Here
the region is the six-block tower `{column - 1, column} × {0} × {-1, 0, 1}` of
`ThreeD/Critical.lean`, and its collar is eighteen blocks.  Every place where
the planar file case-split on two blocks is therefore replaced by the
coordinate normal forms `inCriticalBox3_iff_coords` and
`inCriticalCollar3_iff_coords`, which expose the macro-column, macro-row and
macro-height as three independent integer facts and let `omega` finish.  The
macro-height is carried as an opaque integer with the bound `-1 ≤ z ≤ 1`; it is
never case-split, which is why the proofs below have the same branch count as
their planar ancestors rather than three times as many.

*The endpoint changes the most.*  A planar port endpoint is a macroblock
address, and the two-dimensional file names the Figure-7 exit family it lies
in.  A three-dimensional port endpoint sits at an unknown clean-legal
macro-height above or below the drawn picture, so what is named here is the
exit family of its **horizontal projection**.  That is exactly the interface
of `ThreeD/Replay.lean`: `FigureSevenExit` is a planar predicate, and
`forbiddenReplayColumn3` forbids every macroblock projecting onto it, at every
macro-height.  A `z = ±1` landing is therefore covered by the same theorem that
covers the drawn one, with no extra shadow argument.

## Anti-circularity discipline

The replayed material is the `σ`-shifted copy of the cells that are *absent*
from the hybrid, and the copy is anchored by the retained old positive parent
recorded in `CriticalStepData3`.  Concretely:

* the parent predates the critical placement (`CriticalStepData3.parent_mem` is
  a fact about `before`, not about `after`);
* every replayed tail node is an old prefix tile (`LabeledContinuation3.old_values`
  rolls each value back through `Configuration.place_of_ne`);
* the vacancy obligations discharged before replaying are stated about the
  *hybrid*, i.e. about the state before the replay, never about the state the
  replay produces;
* the post-event endpoint is never used to justify its own replay: the
  endpoint's tile is read off *after* `System.replayPositivePath` has already
  produced it, in `LabeledContinuation3.parent_or_endpoint`.

## Window interface

The Figure-5 descriptor pair for the three-dimensional double window is built
in a sibling module.  Everything here that needs it takes the two facts it will
export — bond constancy out of the six-block region, and evaluation of the
descriptor off macro-row zero — as the explicit hypothesis bundle
`CriticalRouteWindow3`.  Nothing in this file constructs a descriptor, so no
declaration is duplicated; instantiating `CriticalRouteWindow3` with the real
Figure-4 descriptors is a one-line step in the sibling module.
-/

namespace Tile
namespace Negative
namespace ThreeD

open ATAM
open Witness.T18

/-! ## 1. The binding graph restricted to the repaired region -/

/-- Normalizing by a horizontal, scale-aligned displacement preserves the
macroblock row exactly.  The pumping displacement `![delta, 0, 0]` moves
neither the macro-row nor the macro-height, so this single lemma covers all
three shells at once — the reason the arm-row invariant survives the transport
in three dimensions for exactly the planar reason. -/
theorem blockRow_normalize_horizontal3 (scale : ℕ+) (delta : ℤ)
    (p : Geometry.Position 3) :
    Blocks.blockIndex scale
        (Movies.normalizePosition
          (Blocks.scaleVector scale ![delta, 0, 0]) p) 1 =
      Blocks.blockIndex scale p 1 := by
  unfold Movies.normalizePosition
  rw [Blocks.blockIndex_translate_neg_scale]
  simp

/-- The positive binding graph of a three-dimensional assembly, restricted to
the six macroblocks of the repaired critical region.

Restricting to `InCriticalBox3` rather than to the drawn plane is what makes
the extracted route able to pass through a `z = ±1` shadow of the keystone
column: such a shadow is an ordinary vertex here, and a vertical bond between
two shells of the same macro-column is an ordinary edge. -/
def criticalBoxBindingGraph3 {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 3 PortState) :
    SimpleGraph (Geometry.Position 3) where
  Adj := Geometry.RestrictedEdge (Bonded law assembly)
    (InCriticalBox3 scale column)
  symm := ⟨by
    intro first second hedge
    exact ⟨hedge.2.1, hedge.1, hedge.2.2.symm⟩⟩
  loopless := ⟨by
    intro p hedge
    exact hedge.2.2.adjacent.ne rfl⟩

@[simp]
theorem criticalBoxBindingGraph3_adj {PortState : Type*}
    (scale : ℕ+) (column : ℤ) (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 3 PortState) (first second : Geometry.Position 3) :
    (criticalBoxBindingGraph3 scale column law assembly).Adj first second ↔
      Geometry.RestrictedEdge (Bonded law assembly)
        (InCriticalBox3 scale column) first second :=
  Iff.rfl

/-- Every vertex of a walk in the restricted graph is a region cell.  The
induction is on the walk and reads no coordinate, so it is insensitive to the
region having grown from two blocks to six. -/
private theorem criticalBoxWalk_support3
    {PortState : Type*} {scale : ℕ+} {column : ℤ}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly 3 PortState} {first last : Geometry.Position 3}
    (walk : (criticalBoxBindingGraph3 scale column law assembly).Walk first last)
    (hfirst : InCriticalBox3 scale column first) :
    ∀ p ∈ walk.support, InCriticalBox3 scale column p := by
  induction walk with
  | nil => simpa using hfirst
  | @cons first second last hedge rest ih =>
      intro p hp
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hedge.1
      · exact ih hedge.2.1 p hp

/-- A walk of the post-event binding graph that avoids the fresh cell is
already a walk of the pre-event binding graph.  This is the freshness engine:
it converts "the connection exists after the placement and does not use it"
into "the connection existed before", which contradicts minimality of the
critical step. -/
private theorem oldRestrictedPath_of_walk_away3
    {PortState : Type*} {law : Model.InteractionLaw PortState}
    {before after : RawAssembly 3 PortState} {child : Geometry.Position 3}
    {tile : TileType 3 PortState} {region : Set (Geometry.Position 3)}
    {first last : Geometry.Position 3}
    (walk : (bindingGraph law after).Walk first last)
    (hafter : after = before.place child tile)
    (hregion : ∀ p ∈ walk.support, p ∈ region)
    (haway : child ∉ walk.support) :
    Relation.ReflTransGen
      (Geometry.RestrictedEdge (Bonded law before) region) first last := by
  subst after
  induction walk with
  | nil => exact Relation.ReflTransGen.refl
  | @cons first second last hbond rest ih =>
      have hfirstRegion : first ∈ region := hregion first (by simp)
      have hsecondRegion : second ∈ region := hregion second (by simp)
      have hfirstAway : first ≠ child := by
        intro heq
        apply haway
        simp [heq]
      have hsecondAway : second ≠ child := by
        intro heq
        apply haway
        simp only [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem first
          (by simpa [heq] using rest.start_mem_support)
      have hrestRegion : ∀ p ∈ rest.support, p ∈ region := by
        intro p hp
        exact hregion p (by simp [hp])
      have hrestAway : child ∉ rest.support := by
        intro hp
        exact haway (by simp [hp])
      have hold : Bonded law before first second :=
        hbond.of_place_of_away hfirstAway hsecondAway
      exact (Relation.ReflTransGen.single
        ⟨hfirstRegion, hsecondRegion, hold⟩).trans
          (ih hrestRegion hrestAway)

/-! ## 2. Geometry of a port step in three dimensions

`IsBoxPort3` displaces the macroblock by `![0, sign.coefficient, 0]`: the
macro-column and the macro-height are preserved and the macro-row moves by
one.  All three coordinate consequences are extracted once, below, and every
later port fact is an `omega` consequence of them together with the coordinate
normal forms of the region.  This is where the planar file's "enumerate the two
blocks" is replaced. -/

/-- Coordinatewise reading of a north/south port step: the macro-column and the
macro-height of the external partner equal those of the region cell, and its
macro-row is displaced by the sign coefficient.

The macro-height clause is the three-dimensional content: a port out of a
`z = ±1` shadow lands in the collar *at the same shadow height*, which is why
the eighteen-block collar has to be height-closed. -/
private theorem portNeighbor_coords3 {scale : ℕ+} {sign : Geometry.AxisSign}
    {cell neighbor : Geometry.Position 3}
    (hblock : Blocks.blockIndex scale neighbor =
      Geometry.Position.translate ![0, sign.coefficient, 0]
        (Blocks.blockIndex scale cell)) :
    Blocks.blockIndex scale neighbor 0 = Blocks.blockIndex scale cell 0 ∧
      Blocks.blockIndex scale neighbor 1 =
        sign.coefficient + Blocks.blockIndex scale cell 1 ∧
        Blocks.blockIndex scale neighbor 2 =
          Blocks.blockIndex scale cell 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [hblock] <;>
    simp [Geometry.Position.translate]

/-- The external endpoint of a port bond lies in the eighteen-block collar.
Its macro-column is one of the two critical ones, its macro-row is `±1`, and —
new in three dimensions — its macro-height is inherited unchanged from the
region cell, hence still clean-legal. -/
private theorem neighbor_inCriticalCollar3_of_port
    {scale : ℕ+} {column : ℤ} {sign : Geometry.AxisSign}
    {cell neighbor : Geometry.Position 3}
    (hcell : InCriticalBox3 scale column cell)
    (hblock : Blocks.blockIndex scale neighbor =
      Geometry.Position.translate ![0, sign.coefficient, 0]
        (Blocks.blockIndex scale cell)) :
    InCriticalCollar3 scale column neighbor := by
  obtain ⟨hx, hy, hz⟩ := portNeighbor_coords3 hblock
  obtain ⟨hcolumn, hrow, hlow, hhigh⟩ :=
    (inCriticalBox3_iff_coords scale column cell).mp hcell
  have hsign : sign.coefficient = 1 ∨ sign.coefficient = -1 := by
    cases sign <;> simp [Geometry.AxisSign.coefficient]
  rw [inCriticalCollar3_iff_coords]
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

/-- A port partner is never itself a region cell: the region has macro-row `0`
throughout and the partner has macro-row `±1`.  Stated as a disequality of
lattice cells, the form the loop-erasure step consumes. -/
private theorem portNeighbor_ne_box3
    {scale : ℕ+} {column : ℤ} {sign : Geometry.AxisSign}
    {cell neighbor p : Geometry.Position 3}
    (hcell : InCriticalBox3 scale column cell)
    (hblock : Blocks.blockIndex scale neighbor =
      Geometry.Position.translate ![0, sign.coefficient, 0]
        (Blocks.blockIndex scale cell))
    (hp : InCriticalBox3 scale column p) : neighbor ≠ p := by
  intro heq
  obtain ⟨-, hy, -⟩ := portNeighbor_coords3 hblock
  have hcellRow : Blocks.blockIndex scale cell 1 = 0 := hcell.blockRow_eq_zero
  have hpRow : Blocks.blockIndex scale p 1 = 0 := hp.blockRow_eq_zero
  have hsign : sign.coefficient = 1 ∨ sign.coefficient = -1 := by
    cases sign <;> simp [Geometry.AxisSign.coefficient]
  rw [heq] at hy
  omega

/-- The north and south port partners are distinct: their macro-rows are `1`
and `-1`.  The macro-heights play no part, so a north partner in the upper
shadow and a south partner in the lower shadow are separated by the same
argument as two partners in the drawn plane. -/
private theorem oppositePortNeighbors_ne3
    {scale : ℕ+} {column : ℤ}
    {northCell northNeighbor southCell southNeighbor : Geometry.Position 3}
    (hnorthCell : InCriticalBox3 scale column northCell)
    (hnorthBlock : Blocks.blockIndex scale northNeighbor =
      Geometry.Position.translate
        ![0, Geometry.AxisSign.positive.coefficient, 0]
        (Blocks.blockIndex scale northCell))
    (hsouthCell : InCriticalBox3 scale column southCell)
    (hsouthBlock : Blocks.blockIndex scale southNeighbor =
      Geometry.Position.translate
        ![0, Geometry.AxisSign.negative.coefficient, 0]
        (Blocks.blockIndex scale southCell)) :
    northNeighbor ≠ southNeighbor := by
  intro heq
  obtain ⟨-, hnorthRow, -⟩ := portNeighbor_coords3 hnorthBlock
  obtain ⟨-, hsouthRow, -⟩ := portNeighbor_coords3 hsouthBlock
  have hnorthZero : Blocks.blockIndex scale northCell 1 = 0 :=
    hnorthCell.blockRow_eq_zero
  have hsouthZero : Blocks.blockIndex scale southCell 1 = 0 :=
    hsouthCell.blockRow_eq_zero
  rw [heq] at hnorthRow
  simp [Geometry.AxisSign.coefficient] at hnorthRow hsouthRow
  omega

/-! ## 3. The retained copy of the first critical placement

The splice replaces the prefix by a hybrid glued from two copies of the same
old assembly.  Which copy of the critical placement survives is decided by the
*old* parent recorded in `CriticalStepData3`: the parent predates the event, so
whichever side of the window it falls on is a fact about `before`, not about
the state the replay produces.  The two constructors below record that choice
together with the corresponding freshness obligation. -/

/-- The two possible retained copies of a first critical placement in three
dimensions.  In the right case the source coordinates belong to the translated
window and are normalized back into the first window's frame.

Nothing in this definition mentions the macro-height: the pumping displacement
is horizontal, so a critical placement in a `z = ±1` shadow is transported by
exactly the same vector as one in the drawn plane, and the vacancy obligation
is the same statement about the same hybrid. -/
inductive CriticalReplayAnchor3
    {Label : Type*} [DecidableEq Label]
    {S : System 3 Label} {scale : ℕ+} {column : ℤ}
    {before : S.State} {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData3 S scale column before placement enabled)
    (window : Geometry.Window 3) (translation : Geometry.Position 3) : Type
  | left
      (parent_side : window data.parent = false)
      (child_vacant : Configuration.Vacant
        (Movies.hybridRaw window translation before.1 before.1)
        placement.position) :
      CriticalReplayAnchor3 data window translation
  | right
      (parent_side : (window.translate translation) data.parent = true)
      (child_vacant : Configuration.Vacant
        (Movies.hybridRaw window translation before.1 before.1)
        (Movies.normalizePosition translation placement.position)) :
      CriticalReplayAnchor3 data window translation

namespace CriticalReplayAnchor3

variable {Label : Type*} [DecidableEq Label]
  {S : System 3 Label} {scale : ℕ+} {column : ℤ}
  {before : S.State} {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}
  {data : CriticalStepData3 S scale column before placement enabled}
  {window : Geometry.Window 3} {translation : Geometry.Position 3}

/-- Physical location at which the retained copy of the critical tile is
replayed. -/
def childPosition
    (anchor : CriticalReplayAnchor3 data window translation) :
    Geometry.Position 3 :=
  match anchor with
  | .left _ _ => placement.position
  | .right _ _ => Movies.normalizePosition translation placement.position

/-- Physical location of the corresponding retained old parent. -/
def parentPosition
    (anchor : CriticalReplayAnchor3 data window translation) :
    Geometry.Position 3 :=
  match anchor with
  | .left _ _ => data.parent
  | .right _ _ => Movies.normalizePosition translation data.parent

/-- Build the untranslated anchor from the exact forward-copy vacancy. -/
def leftOfForwardVacant
    (hparent : window data.parent = false)
    (hforward : Configuration.Vacant before.1
      (Geometry.Position.translate translation placement.position)) :
    CriticalReplayAnchor3 data window translation :=
  .left hparent (Movies.hybridRaw_vacant_original window translation
    before.1 before.1 placement.position data.child_vacant hforward)

/-- Build the translated-back anchor from the exact backward-copy vacancy. -/
def rightOfBackwardVacant
    (hparent : (window.translate translation) data.parent = true)
    (hbackward : Configuration.Vacant before.1
      (Movies.normalizePosition translation placement.position)) :
    CriticalReplayAnchor3 data window translation :=
  .right hparent (Movies.hybridRaw_vacant_normalized window translation
    before.1 before.1 placement.position hbackward data.child_vacant)

/-- Abstract shift lemma.  Agreement of the two windows at the old parent
chooses a retained copy; the two directional vacancy facts make the
corresponding critical coordinate fresh. -/
theorem exists_of_parent_agreement
    (hparentAgreement : window data.parent =
      (window.translate translation) data.parent)
    (hforward : Configuration.Vacant before.1
      (Geometry.Position.translate translation placement.position))
    (hbackward : Configuration.Vacant before.1
      (Movies.normalizePosition translation placement.position)) :
    Nonempty (CriticalReplayAnchor3 data window translation) := by
  cases hparent : window data.parent with
  | false => exact ⟨leftOfForwardVacant hparent hforward⟩
  | true =>
      have hsecond : (window.translate translation) data.parent = true := by
        rw [← hparentAgreement]
        exact hparent
      exact ⟨rightOfBackwardVacant hsecond hbackward⟩

/-- The recorded parent really carries a tile in the prefix. -/
private theorem exists_parentTile :
    ∃ parentTile, before.1 data.parent = some parentTile := by
  cases hparent : before.1 data.parent with
  | none => exact (data.parent_mem hparent).elim
  | some parentTile => exact ⟨parentTile, rfl⟩

/-- The single positive step from the retained old parent to the critical tile.
This is the step temperature one certifies, and it is read off `before` plus
the recorded bond, never off the post-event assembly's other neighbours. -/
private theorem sourceRoute {parentTile : TileType 3 (GluePort Label)}
    (hparent : before.1 data.parent = some parentTile) :
    PositiveRouteStep S.glue.interactionLaw
      (data.parent, parentTile) (placement.position, placement.tile) := by
  have hparentAfter : data.after.1 data.parent = some parentTile := by
    rw [CriticalStepData3.after, S.attachState_val]
    exact (Configuration.place_of_ne before.1 placement.tile
      data.parent_ne_child).trans hparent
  have hchildAfter : data.after.1 placement.position = some placement.tile := by
    rw [CriticalStepData3.after, S.attachState_val]
    exact Configuration.place_same before.1 placement.position placement.tile
  exact PositiveRouteStep.of_bonded hparentAfter hchildAfter data.parent_bond

/-- **Temperature one replays the critical tile from either certified retained
parent.**  The returned history contains exactly one new placement, and the
theorem never assumes that the endpoint already exists — the vacancy premise it
consumes is stored in the anchor and speaks about the hybrid. -/
theorem replay
    (anchor : CriticalReplayAnchor3 data window translation)
    (htemperature : S.TemperatureOne) (hybrid : S.State)
    (hhybrid : hybrid.1 =
      Movies.hybridRaw window translation before.1 before.1) :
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
        System.CanAttach.of_positiveRouteStep S htemperature hybrid
          hparentHybrid enabled.1 hchildVacant hroute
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
          (Movies.normalizePosition translation data.parent) =
            some parentTile := by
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
        System.CanAttach.of_positiveRouteStep S htemperature hybrid
          hparentHybrid enabled.1 hchildVacant htranslatedRoute
      let next := S.attachState hybrid
        (Movies.normalizePosition translation placement.position)
        placement.tile hattach
      refine ⟨next, Relation.ReflTransGen.single
        (S.canAttach_oneStep hybrid _ _ hattach), ?_, ?_⟩
      · simp [childPosition, next]
      · simp [childPosition, next]

end CriticalReplayAnchor3

/-! ## 4. The loop-erased simple route -/

/-- A simple full-dimensional route from an external north port of the
repaired region to an external south port.  Its only vertex not known to
predate the critical event is the fresh tile, and that tile occurs exactly
once.

Two fields are three-dimensional.  `support_in_collar` lands in the
eighteen-block collar rather than in a six-cell planar collar, so a route
vertex is allowed to sit in a `z = ±1` shadow; and the two `*_block` fields use
the macroblock step `![0, sign.coefficient, 0]`, which fixes the macro-height
of each external partner to that of its own port cell.  Nothing here asserts
that any shadow is empty, and nothing restricts the route to the drawn
plane. -/
structure CriticalPortRoute3
    {Label : Type*} [DecidableEq Label]
    {S : System 3 Label} {scale : ℕ+} {column : ℤ}
    {before : S.State} {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData3 S scale column before placement enabled) where
  northCell : Geometry.Position 3
  northOutside : Geometry.Position 3
  southCell : Geometry.Position 3
  southOutside : Geometry.Position 3
  northCell_in_box : InCriticalBox3 scale column northCell
  southCell_in_box : InCriticalBox3 scale column southCell
  northBond : Bonded S.glue.interactionLaw data.after.1
    northCell northOutside
  southBond : Bonded S.glue.interactionLaw data.after.1
    southCell southOutside
  northOutside_block : Blocks.blockIndex scale northOutside =
    Geometry.Position.translate
      ![0, Geometry.AxisSign.positive.coefficient, 0]
      (Blocks.blockIndex scale northCell)
  southOutside_block : Blocks.blockIndex scale southOutside =
    Geometry.Position.translate
      ![0, Geometry.AxisSign.negative.coefficient, 0]
      (Blocks.blockIndex scale southCell)
  route : (bindingGraph S.glue.interactionLaw data.after.1).Walk
    northOutside southOutside
  route_isPath : route.IsPath
  support_kind : ∀ p ∈ route.support,
    p = northOutside ∨ InCriticalBox3 scale column p ∨ p = southOutside
  support_in_collar : ∀ p ∈ route.support,
    InCriticalCollar3 scale column p
  child_mem : placement.position ∈ route.support

namespace CriticalPortRoute3

variable {Label : Type*} [DecidableEq Label]
  {S : System 3 Label} {scale : ℕ+} {column : ℤ}
  {before : S.State} {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}
  {data : CriticalStepData3 S scale column before placement enabled}

/-- The simple route segment directed from the critical tile toward the north
external port. -/
def northward (route : CriticalPortRoute3 data) :
    (bindingGraph S.glue.interactionLaw data.after.1).Walk
      placement.position route.northOutside :=
  (route.route.takeUntil placement.position route.child_mem).reverse

/-- The simple route segment directed from the critical tile toward the south
external port. -/
def southward (route : CriticalPortRoute3 data) :
    (bindingGraph S.glue.interactionLaw data.after.1).Walk
      placement.position route.southOutside :=
  route.route.dropUntil placement.position route.child_mem

theorem northward_isPath (route : CriticalPortRoute3 data) :
    route.northward.IsPath :=
  (route.route_isPath.takeUntil route.child_mem).reverse

theorem southward_isPath (route : CriticalPortRoute3 data) :
    route.southward.IsPath :=
  route.route_isPath.dropUntil route.child_mem

/-- The start of a simple walk does not recur in its tail.  Used to certify
that the fresh tile is replayed once and only once. -/
private theorem start_not_mem_support_tail_of_isPath3
    {V : Type*} {G : SimpleGraph V} {first last : V}
    {walk : G.Walk first last} (hpath : walk.IsPath) :
    first ∉ walk.support.tail := by
  have hnodup := hpath.support_nodup
  rw [← walk.cons_tail_support] at hnodup
  exact (List.nodup_cons.mp hnodup).1

theorem child_not_mem_northward_tail (route : CriticalPortRoute3 data) :
    placement.position ∉ route.northward.support.tail :=
  start_not_mem_support_tail_of_isPath3 route.northward_isPath

theorem child_not_mem_southward_tail (route : CriticalPortRoute3 data) :
    placement.position ∉ route.southward.support.tail :=
  start_not_mem_support_tail_of_isPath3 route.southward_isPath

/-- The two directed halves meet only at the fresh tile: the north endpoint
does not reappear on the southward half. -/
private theorem northOutside_not_mem_southward_tail
    (route : CriticalPortRoute3 data) :
    route.northOutside ∉ route.southward.support.tail := by
  intro hnorth
  let first := route.route.takeUntil placement.position route.child_mem
  let second := route.route.dropUntil placement.position route.child_mem
  have hsecondNonNil : ¬second.Nil := by
    intro hnil
    have : route.northOutside ∈ second.support.tail := by
      simpa [southward, second] using hnorth
    have hsupport : second.support = [placement.position] :=
      SimpleGraph.Walk.nil_iff_support_eq.mp hnil
    rw [hsupport] at this
    simp at this
  have happendPath : (first.append second).IsPath := by
    rw [SimpleGraph.Walk.take_spec route.route route.child_mem]
    exact route.route_isPath
  have hdisjoint := happendPath.disjoint_support_of_append hsecondNonNil
  apply hdisjoint first.start_mem_support
  rw [second.support_tail_of_not_nil hsecondNonNil]
  simpa [southward, second] using hnorth

/-- Symmetric statement: the south endpoint does not reappear on the northward
half. -/
private theorem southOutside_not_mem_northward_tail
    (route : CriticalPortRoute3 data) :
    route.southOutside ∉ route.northward.support.tail := by
  intro hsouth
  by_cases hchild : placement.position = route.southOutside
  · apply route.child_not_mem_northward_tail
    simpa [hchild] using hsouth
  · have hnot : route.southOutside ∉
        (route.route.takeUntil placement.position route.child_mem).support :=
      SimpleGraph.Walk.endpoint_notMem_support_takeUntil route.route_isPath
        route.child_mem (Ne.symm hchild)
    apply hnot
    have hsupport : route.southOutside ∈ route.northward.support :=
      List.mem_of_mem_tail hsouth
    simpa [northward] using hsupport

/-- Every copied northward vertex is either the designated north external port
or a cell of the six-block region — including, without distinction, one of the
four off-slice shadow blocks. -/
theorem northward_tail_kind (route : CriticalPortRoute3 data)
    {p : Geometry.Position 3} (hp : p ∈ route.northward.support.tail) :
    p = route.northOutside ∨ InCriticalBox3 scale column p := by
  have hpTake : p ∈
      (route.route.takeUntil placement.position route.child_mem).support := by
    have hpSupport : p ∈ route.northward.support := List.mem_of_mem_tail hp
    simpa [northward] using hpSupport
  have hpRoute : p ∈ route.route.support :=
    route.route.support_takeUntil_subset_support route.child_mem hpTake
  rcases route.support_kind p hpRoute with hnorth | hbox | hsouth
  · exact Or.inl hnorth
  · exact Or.inr hbox
  · exact (route.southOutside_not_mem_northward_tail (hsouth ▸ hp)).elim

/-- Every copied southward vertex lies in the six-block region or is the
designated south external port. -/
theorem southward_tail_kind (route : CriticalPortRoute3 data)
    {p : Geometry.Position 3} (hp : p ∈ route.southward.support.tail) :
    InCriticalBox3 scale column p ∨ p = route.southOutside := by
  have hpDrop : p ∈
      (route.route.dropUntil placement.position route.child_mem).support :=
    List.mem_of_mem_tail hp
  have hpRoute : p ∈ route.route.support :=
    route.route.support_dropUntil_subset_support route.child_mem hpDrop
  rcases route.support_kind p hpRoute with hnorth | hbox | hsouth
  · exact (route.northOutside_not_mem_southward_tail (hnorth ▸ hp)).elim
  · exact Or.inl hbox
  · exact Or.inr hsouth

/-- Every replayed northward vertex lies in the complete finite replay region,
hence in macro-rows `-1 .. 1` and at a clean-legal macro-height. -/
theorem northward_tail_inCriticalReplayRegion3
    (route : CriticalPortRoute3 data) {p : Geometry.Position 3}
    (hp : p ∈ route.northward.support.tail) :
    InCriticalReplayRegion3 scale column p := by
  have hpSupport : p ∈ route.northward.support := List.mem_of_mem_tail hp
  have hpTake : p ∈
      (route.route.takeUntil placement.position route.child_mem).support := by
    simpa [northward] using hpSupport
  exact Or.inl (route.support_in_collar p
    (route.route.support_takeUntil_subset_support route.child_mem hpTake))

/-- Southward counterpart. -/
theorem southward_tail_inCriticalReplayRegion3
    (route : CriticalPortRoute3 data) {p : Geometry.Position 3}
    (hp : p ∈ route.southward.support.tail) :
    InCriticalReplayRegion3 scale column p := by
  have hpDrop : p ∈ route.southward.support := List.mem_of_mem_tail hp
  exact Or.inl (route.support_in_collar p
    (route.route.support_dropUntil_subset_support route.child_mem hpDrop))

/-! ### Labelling a route segment with the tiles it actually carries -/

/-- Every binding walk carries a positive labelled path on the tiles the
assembly actually holds.  The tiles are read from the assembly, never invented;
the recursion is dimension-generic and only the ambient dimension changed. -/
private theorem exists_positiveLabeledPath_of_bindingWalk3
    {PortState : Type*} {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly 3 PortState}
    {first last : Geometry.Position 3}
    (walk : (bindingGraph law assembly).Walk first last)
    {firstTile : TileType 3 PortState}
    (hfirst : assembly first = some firstTile) :
    ∃ tail : List (Geometry.Position 3 × TileType 3 PortState),
      tail.map Prod.fst = walk.support.tail ∧
        PositiveLabeledPath law (first, firstTile) tail ∧
          ∀ node ∈ tail, assembly node.1 = some node.2 := by
  induction walk generalizing firstTile with
  | nil =>
      exact ⟨[], rfl, .nil _, by simp⟩
  | @cons first second last hbond rest ih =>
      have hbonded : Bonded law assembly first second := hbond
      rcases hbonded with ⟨face, hcell, hneighbor, hpositive⟩
      rcases exists_neighbor_tile_of_positiveBond hpositive with
        ⟨secondTile, hsecondFace⟩
      have hsecond : assembly second = some secondTile := by
        rw [← hneighbor]
        exact hsecondFace
      rcases ih hsecond with ⟨tail, hpositions, hchain, hvalues⟩
      refine ⟨(second, secondTile) :: tail, ?_, ?_, ?_⟩
      · simp only [List.map_cons, hpositions]
        exact rest.cons_tail_support
      · exact .cons
          (PositiveRouteStep.of_bonded hfirst hsecond hbond) hchain
      · intro node hnode
        rcases List.mem_cons.mp hnode with rfl | hnode
        · exact hsecond
        · exact hvalues node hnode

/-- A labelled copy of one simple route segment.  Every listed tile is an old
prefix tile: `old_values` rolls the value back across the critical placement,
so the list contains no post-event information.  The critical tile is the
occupied parent of the chain and is deliberately *not* an entry of the list. -/
structure LabeledContinuation3
    (route : CriticalPortRoute3 data)
    {endpoint : Geometry.Position 3}
    (walk : (bindingGraph S.glue.interactionLaw data.after.1).Walk
      placement.position endpoint) where
  tail : List (Geometry.Position 3 × TileType 3 (GluePort Label))
  positions : tail.map Prod.fst = walk.support.tail
  chain : PositiveLabeledPath S.glue.interactionLaw
    (placement.position, placement.tile) tail
  values_after : ∀ node ∈ tail, data.after.1 node.1 = some node.2
  positions_nodup : (tail.map Prod.fst).Nodup
  old_values : ∀ node ∈ tail, before.1 node.1 = some node.2
  inventory : ∀ node ∈ tail, node.2 ∈ S.tileSet

/-- Label a simple child-to-port segment with the tile values already present
after the critical step, and roll every non-child entry back to the prefix.
The rollback is the anti-circularity step: after it, the whole list is a set of
facts about `before`. -/
theorem exists_labeledContinuation3
    (route : CriticalPortRoute3 data)
    {endpoint : Geometry.Position 3}
    (walk : (bindingGraph S.glue.interactionLaw data.after.1).Walk
      placement.position endpoint)
    (hpath : walk.IsPath)
    (hchildAway : placement.position ∉ walk.support.tail) :
    Nonempty (LabeledContinuation3 route walk) := by
  have hchild : data.after.1 placement.position = some placement.tile := by
    simp [CriticalStepData3.after]
  rcases exists_positiveLabeledPath_of_bindingWalk3 walk hchild with
    ⟨tail, hpositions, hchain, hvalues⟩
  have hnodup : (tail.map Prod.fst).Nodup := by
    rw [hpositions]
    exact hpath.support_nodup.tail
  have hold : ∀ node ∈ tail, before.1 node.1 = some node.2 := by
    intro node hnode
    have hposition : node.1 ∈ walk.support.tail := by
      rw [← hpositions]
      exact List.mem_map.mpr ⟨node, hnode, rfl⟩
    have hne : node.1 ≠ placement.position := by
      intro heq
      rw [heq] at hposition
      exact hchildAway hposition
    have hvalue := hvalues node hnode
    have hafter : data.after.1 =
        before.1.place placement.position placement.tile := by
      simp [CriticalStepData3.after]
    rw [hafter, Configuration.place_of_ne before.1 placement.tile hne] at hvalue
    exact hvalue
  have hinventory : ∀ node ∈ tail, node.2 ∈ S.tileSet := by
    intro node hnode
    exact before.2.1 node.1 node.2 (hold node hnode)
  exact ⟨{
    tail := tail
    positions := hpositions
    chain := hchain
    values_after := hvalues
    positions_nodup := hnodup
    old_values := hold
    inventory := hinventory
  }⟩

theorem exists_northContinuation3 (route : CriticalPortRoute3 data) :
    Nonempty (LabeledContinuation3 route route.northward) :=
  route.exists_labeledContinuation3 route.northward route.northward_isPath
    route.child_not_mem_northward_tail

theorem exists_southContinuation3 (route : CriticalPortRoute3 data) :
    Nonempty (LabeledContinuation3 route route.southward) :=
  route.exists_labeledContinuation3 route.southward route.southward_isPath
    route.child_not_mem_southward_tail

/-- Either the fresh tile *is* the endpoint of the segment, or the endpoint
occurs in the labelled tail.  The endpoint's tile is obtained here, from the
already-constructed list, and never used as a premise for constructing it. -/
theorem LabeledContinuation3.parent_or_endpoint
    {route : CriticalPortRoute3 data} {endpoint : Geometry.Position 3}
    {walk : (bindingGraph S.glue.interactionLaw data.after.1).Walk
      placement.position endpoint}
    (continuation : LabeledContinuation3 route walk) :
    placement.position = endpoint ∨
      ∃ tile, (endpoint, tile) ∈ continuation.tail := by
  by_cases heq : placement.position = endpoint
  · exact Or.inl heq
  · have hend : endpoint ∈ walk.support.tail :=
      walk.end_mem_tail_support_of_ne heq
    have hendMap : endpoint ∈ continuation.tail.map Prod.fst := by
      rw [continuation.positions]
      exact hend
    rcases List.mem_map.mp hendMap with ⟨node, hnode, hposition⟩
    rcases node with ⟨position, tile⟩
    simp only at hposition
    subst position
    exact Or.inr ⟨tile, hnode⟩

/-! ### Extracting the route from a first box-critical event -/

set_option backward.isDefEq.respectTransparency false in
/-- **A first box-critical event supplies a loop-erased simple route through
the fresh cell.**

The construction is: take the region-restricted connection guaranteed by
condition (1), realize it as a *simple* walk (this is where loop erasure
happens, via `SimpleGraph.Reachable.exists_isPath`), lift it to the full
binding graph, and re-attach the two external port bonds at its ends.  The
result is simple because a port partner has macro-row `±1` while the region has
macro-row `0`, and the two partners are distinct for the same reason.

Membership of the fresh cell is proved by contradiction, and that argument is
the freshness core: a route avoiding the fresh cell would consist entirely of
bonds that already existed, giving a box-critical event in `before` and
contradicting `CriticalStepData3.not_before`.  Nothing about the drawn plane is
used — the extracted route is free to run through the `z = ±1` shadows of
either critical macro-column, which is exactly the connectivity the planar
page-20 reading misses. -/
theorem exists_ofBoxCritical3
    (hbox : BoxPortCritical3 scale column S.glue.interactionLaw data.after.1) :
    Nonempty (CriticalPortRoute3 data) := by
  classical
  rcases hbox with ⟨northCell, southCell,
    ⟨hnorthBox, northOutside, hnorthBond, hnorthBlock⟩,
    ⟨hsouthBox, southOutside, hsouthBond, hsouthBlock⟩,
    hinterior⟩
  let boxGraph := criticalBoxBindingGraph3 scale column
    S.glue.interactionLaw data.after.1
  have hreachable : boxGraph.Reachable northCell southCell :=
    (boxGraph.reachable_iff_reflTransGen northCell southCell).mpr hinterior
  rcases hreachable.exists_isPath with ⟨boxWalk, hboxPath⟩
  have hboxSupport : ∀ p ∈ boxWalk.support,
      InCriticalBox3 scale column p :=
    criticalBoxWalk_support3 boxWalk hnorthBox
  have hboxLe : boxGraph ≤ bindingGraph S.glue.interactionLaw data.after.1 := by
    intro first second hedge
    exact hedge.2.2
  let inside := boxWalk.mapLe hboxLe
  have hinsidePath : inside.IsPath :=
    (SimpleGraph.Walk.isPath_mapLe hboxLe).mpr hboxPath
  have hinsideSupport : ∀ p ∈ inside.support,
      InCriticalBox3 scale column p := by
    intro p hp
    apply hboxSupport p
    change p ∈ (boxWalk.mapLe hboxLe).support at hp
    rw [SimpleGraph.Walk.support_mapLe_eq_support] at hp
    exact hp
  have hsouthOutsideNot : southOutside ∉ inside.support := by
    intro hp
    exact portNeighbor_ne_box3 hsouthBox hsouthBlock
      (hinsideSupport southOutside hp) rfl
  let throughSouth := inside.concat hsouthBond
  have hthroughSouthPath : throughSouth.IsPath :=
    hinsidePath.concat hsouthOutsideNot hsouthBond
  have hnorthOutsideNot : northOutside ∉ throughSouth.support := by
    intro hp
    have hp' : northOutside ∈ inside.support ∨ northOutside = southOutside := by
      simpa [throughSouth] using hp
    rcases hp' with hpInside | heq
    · exact portNeighbor_ne_box3 hnorthBox hnorthBlock
        (hinsideSupport northOutside hpInside) rfl
    · exact oppositePortNeighbors_ne3 hnorthBox hnorthBlock hsouthBox
        hsouthBlock heq
  let full := throughSouth.cons hnorthBond.symm
  have hfullPath : full.IsPath :=
    hthroughSouthPath.cons hnorthOutsideNot
  have hnorthCollar : InCriticalCollar3 scale column northOutside :=
    neighbor_inCriticalCollar3_of_port hnorthBox hnorthBlock
  have hsouthCollar : InCriticalCollar3 scale column southOutside :=
    neighbor_inCriticalCollar3_of_port hsouthBox hsouthBlock
  have hfullSupport : ∀ p ∈ full.support,
      InCriticalCollar3 scale column p := by
    intro p hp
    have hp' : p = northOutside ∨ p ∈ inside.support ∨ p = southOutside := by
      simpa [full, throughSouth] using hp
    rcases hp' with rfl | hpInside | rfl
    · exact hnorthCollar
    · exact inCriticalBox3_implies_inCriticalCollar3
        (hinsideSupport p hpInside)
    · exact hsouthCollar
  have hchildMem : placement.position ∈ full.support := by
    by_contra hawayFull
    have hawayInside : placement.position ∉ inside.support := by
      intro hp
      apply hawayFull
      simp [full, throughSouth, hp]
    have hnorthCellAway : northCell ≠ placement.position := by
      intro heq
      apply hawayFull
      have hmem : northCell ∈ full.support := by
        simp [full, throughSouth, inside.start_mem_support]
      simpa [heq] using hmem
    have hnorthOutsideAway : northOutside ≠ placement.position := by
      intro heq
      apply hawayFull
      simp [full, heq]
    have hsouthCellAway : southCell ≠ placement.position := by
      intro heq
      apply hawayFull
      have hmem : southCell ∈ full.support := by
        simp [full, throughSouth, inside.end_mem_support]
      simpa [heq] using hmem
    have hsouthOutsideAway : southOutside ≠ placement.position := by
      intro heq
      apply hawayFull
      simp [full, throughSouth, heq]
    have hafter : data.after.1 =
        before.1.place placement.position placement.tile := by
      simp [CriticalStepData3.after]
    have holdInside : Relation.ReflTransGen
        (Geometry.RestrictedEdge
          (Bonded S.glue.interactionLaw before.1)
          (InCriticalBox3 scale column)) northCell southCell :=
      oldRestrictedPath_of_walk_away3 inside hafter hinsideSupport
        hawayInside
    have hnorthOld : Bonded S.glue.interactionLaw before.1
        northCell northOutside := by
      have hbond : Bonded S.glue.interactionLaw
          (before.1.place placement.position placement.tile)
          northCell northOutside := by
        simpa only [hafter] using hnorthBond
      exact hbond.of_place_of_away hnorthCellAway hnorthOutsideAway
    have hsouthOld : Bonded S.glue.interactionLaw before.1
        southCell southOutside := by
      have hbond : Bonded S.glue.interactionLaw
          (before.1.place placement.position placement.tile)
          southCell southOutside := by
        simpa only [hafter] using hsouthBond
      exact hbond.of_place_of_away hsouthCellAway hsouthOutsideAway
    exact data.not_before (Or.inl ⟨northCell, southCell,
      ⟨hnorthBox, northOutside, hnorthOld, hnorthBlock⟩,
      ⟨hsouthBox, southOutside, hsouthOld, hsouthBlock⟩,
      holdInside⟩)
  exact ⟨{
    northCell := northCell
    northOutside := northOutside
    southCell := southCell
    southOutside := southOutside
    northCell_in_box := hnorthBox
    southCell_in_box := hsouthBox
    northBond := hnorthBond
    southBond := hsouthBond
    northOutside_block := hnorthBlock
    southOutside_block := hsouthBlock
    route := full
    route_isPath := hfullPath
    support_kind := by
      intro p hp
      have hp' : p = northOutside ∨
          p ∈ inside.support ∨ p = southOutside := by
        simpa [full, throughSouth] using hp
      rcases hp' with rfl | hpInside | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (hinsideSupport p hpInside))
      · exact Or.inr (Or.inr rfl)
    support_in_collar := hfullSupport
    child_mem := hchildMem
  }⟩

end CriticalPortRoute3

/-! ## 5. The window interface consumed by the route

The three-dimensional Figure-5 descriptor and its exact translate are built in
a sibling module.  Only two of their properties are used by the route layer, so
they are isolated here as an explicit hypothesis bundle rather than imported:
this file constructs no descriptor and duplicates no declaration.

Both fields are already available in three dimensions for the real Figure-4
descriptors: bond constancy out of the six-block region is the content of
`ThreeD/DoubleWindowClassify.lean`'s escape ledger, and evaluation off
macro-row zero is `figure4WindowDescriptor3_eq_base_of_blockRow_ne_zero`. -/

/-- Exactly what the critical replay route needs to know about the Figure-5
window pair of the three-dimensional double window.

* `first_bond_constant` / `second_bond_constant`: neither window separates a
  live positive bond with one endpoint in the six-block region.  This is what
  lets a route vertex inherit its side from the endpoint of its segment, and it
  is stated for the region including its four off-slice shadows.
* `first_offRow` / `second_offRow`: away from macro-row zero each window is the
  bare southeast slab.  `southeastBase3` does not read the macro-height, which
  is why one statement covers every shell of a port row. -/
structure CriticalRouteWindow3 {PortState : Type*} (scale : ℕ+) (repeats : ℕ)
    (cut delta : ℤ) (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 3 PortState)
    (descriptor : Geometry.Window.FiniteOverride 3) : Prop where
  first_bond_constant : ∀ ⦃inside outside : Geometry.Position 3⦄,
    InCriticalBox3 scale ((repeats : ℤ) + 1) inside →
      Bonded law assembly inside outside →
        descriptor.toWindow inside = descriptor.toWindow outside
  second_bond_constant : ∀ ⦃inside outside : Geometry.Position 3⦄,
    InCriticalBox3 scale ((repeats : ℤ) + 1) inside →
      Bonded law assembly inside outside →
        (descriptor.translate
            (Blocks.scaleVector scale ![delta, 0, 0])).toWindow inside =
          (descriptor.translate
            (Blocks.scaleVector scale ![delta, 0, 0])).toWindow outside
  first_offRow : ∀ ⦃p : Geometry.Position 3⦄,
    Blocks.blockIndex scale p 1 ≠ 0 →
      descriptor.toWindow p =
        southeastBase3 (Blocks.scaleInt scale * cut) 0 p
  second_offRow : ∀ ⦃p : Geometry.Position 3⦄,
    Blocks.blockIndex scale p 1 ≠ 0 →
      (descriptor.translate
          (Blocks.scaleVector scale ![delta, 0, 0])).toWindow p =
        southeastBase3 (Blocks.scaleInt scale * (cut + delta)) 0 p

/-- Horizontal projection of a macroblock address, written in the
`Witness.T18.point` normal form the target-side exit families use.

This is `plane2In3_project_eq_point` of `ThreeD/DoubleWindowBase.lean`
specialized to a macroblock address; the two macro-heights
`z = 0` and `z = ±1` over one planar address are identified here, which is the
whole reason the exit families are stated about projections. -/
theorem project_blockIndex_point3 (scale : ℕ+) (q : Geometry.Position 3) :
    Blocks.SliceEmbedding.plane2In3.project (Blocks.blockIndex scale q) =
      point (Blocks.blockIndex scale q 0) (Blocks.blockIndex scale q 1) := by
  simpa using plane2In3_project_eq_point (Blocks.blockIndex scale q)

/-- Normalizing by the horizontal pumping displacement subtracts it from the
macro-column.  Companion of `blockRow_normalize_horizontal3`; together they say
that the transport moves the route exactly `delta` macro-columns west and
touches neither the macro-row nor the macro-height. -/
theorem blockColumn_normalize_horizontal3 (scale : ℕ+) (delta : ℤ)
    (p : Geometry.Position 3) :
    Blocks.blockIndex scale
        (Movies.normalizePosition
          (Blocks.scaleVector scale ![delta, 0, 0]) p) 0 =
      Blocks.blockIndex scale p 0 - delta := by
  unfold Movies.normalizePosition
  rw [Blocks.blockIndex_translate_neg_scale]
  simp only [Geometry.Position.translate, Pi.add_apply, Pi.neg_apply,
    Matrix.cons_val_zero]
  omega

namespace CriticalPortRoute3

section Figure4Route

variable {Label : Type*} [DecidableEq Label]
  {S : System 3 Label} {scale : ℕ+} {repeats : ℕ} {cut delta : ℤ}
  {shape : Shape} {before : S.State} {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}
  {descriptor : Geometry.Window.FiniteOverride 3}
  {data : CriticalStepData3 S scale ((repeats : ℤ) + 1)
    before placement enabled}

/-- The north external endpoint sits in macro-row `1`.  Its macro-height is
whatever the north port cell's was and is never inspected. -/
private theorem northOutside_blockRow3
    (route : CriticalPortRoute3 data) :
    Blocks.blockIndex scale route.northOutside 1 = 1 := by
  obtain ⟨-, hrow, -⟩ := portNeighbor_coords3 route.northOutside_block
  have hcell : Blocks.blockIndex scale route.northCell 1 = 0 :=
    route.northCell_in_box.blockRow_eq_zero
  simp [Geometry.AxisSign.coefficient] at hrow
  omega

/-- The south external endpoint sits in macro-row `-1`. -/
private theorem southOutside_blockRow3
    (route : CriticalPortRoute3 data) :
    Blocks.blockIndex scale route.southOutside 1 = -1 := by
  obtain ⟨-, hrow, -⟩ := portNeighbor_coords3 route.southOutside_block
  have hcell : Blocks.blockIndex scale route.southCell 1 = 0 :=
    route.southCell_in_box.blockRow_eq_zero
  simp [Geometry.AxisSign.coefficient] at hrow
  omega

/-- The south external endpoint is no further west than the western critical
macro-column. -/
private theorem southOutside_blockColumn_lower3
    (route : CriticalPortRoute3 data) :
    (repeats : ℤ) ≤ Blocks.blockIndex scale route.southOutside 0 := by
  obtain ⟨hcolumn, -, -⟩ := portNeighbor_coords3 route.southOutside_block
  obtain ⟨hcell, -, -, -⟩ :=
    (inCriticalBox3_iff_coords scale ((repeats : ℤ) + 1)
      route.southCell).mp route.southCell_in_box
  omega

/-- The designated south endpoint lies on the true shore of the original
window.  Only the macro-row and the macro-column enter, so the statement holds
at whichever shell the south port happened to leave the region from. -/
theorem southOutside_first_eq_true
    (route : CriticalPortRoute3 data)
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (ledger : CriticalRouteWindow3 scale repeats cut delta
      S.glue.interactionLaw before.1 descriptor) :
    descriptor.toWindow route.southOutside = true := by
  have hrowBlock := route.southOutside_blockRow3
  have hrowBounds := Blocks.coordinate_bounds_of_blockIndex_eq scale
    route.southOutside 1 (-1) hrowBlock
  have hrowNegative : route.southOutside 1 < 0 := by
    simpa using hrowBounds.2
  have hcolumnBlock := route.southOutside_blockColumn_lower3
  have hcolumnBounds := Blocks.coordinate_bounds_of_blockIndex_eq scale
    route.southOutside 0
      (Blocks.blockIndex scale route.southOutside 0) rfl
  have hcutBlock : cut ≤ Blocks.blockIndex scale route.southOutside 0 := by
    have := context.cut_east
    have := context.gap
    omega
  have hcolumnPhysical :
      Blocks.scaleInt scale * cut ≤ route.southOutside 0 :=
    (Int.mul_le_mul_of_nonneg_left hcutBlock
      (Blocks.scaleInt_pos scale).le).trans hcolumnBounds.1
  rw [ledger.first_offRow (by omega)]
  simp [southeastBase3, hrowNegative, hcolumnPhysical]

/-- The designated north endpoint lies on the false shore of the translated
window. -/
theorem northOutside_second_eq_false
    (route : CriticalPortRoute3 data)
    (ledger : CriticalRouteWindow3 scale repeats cut delta
      S.glue.interactionLaw before.1 descriptor) :
    (descriptor.translate
        (Blocks.scaleVector scale ![delta, 0, 0])).toWindow
      route.northOutside = false := by
  have hrowBlock := route.northOutside_blockRow3
  have hrowBounds := Blocks.coordinate_bounds_of_blockIndex_eq scale
    route.northOutside 1 1 hrowBlock
  have hrowNonnegative : 0 ≤ route.northOutside 1 := by
    have hscale := Blocks.scaleInt_pos scale
    omega
  rw [ledger.second_offRow (by omega)]
  simp [southeastBase3, not_lt.mpr hrowNonnegative]

/-- Every old prefix tile on the southward segment lies on the discarded true
shore of the first window.

The colouring is propagated from the south endpoint back along the segment.
Every internal step is a bond between two *old* cells with at least one
endpoint in the six-block region, so the ledger's constancy applies; the fresh
tile is excluded because the propagation runs on the tail only. -/
theorem southward_tail_first_eq_true
    (route : CriticalPortRoute3 data)
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (ledger : CriticalRouteWindow3 scale repeats cut delta
      S.glue.interactionLaw before.1 descriptor)
    {p : Geometry.Position 3} (hp : p ∈ route.southward.support.tail) :
    descriptor.toWindow p = true := by
  have hafter : data.after.1 =
      before.1.place placement.position placement.tile := by
    simp [CriticalStepData3.after]
  have heq := Geometry.value_eq_end_on_walk_tail descriptor.toWindow
    route.southward
    (by
      intro x y hx hy hbond
      have hxAway : x ≠ placement.position := by
        intro heq
        apply route.child_not_mem_southward_tail
        simpa [heq] using hx
      have hyAway : y ≠ placement.position := by
        intro heq
        apply route.child_not_mem_southward_tail
        simpa [heq] using hy
      have hold : Bonded S.glue.interactionLaw before.1 x y := by
        have hbond' : Bonded S.glue.interactionLaw data.after.1 x y := hbond
        rw [hafter] at hbond'
        exact hbond'.of_place_of_away hxAway hyAway
      rcases route.southward_tail_kind hx with hxBox | rfl
      · exact ledger.first_bond_constant hxBox hold
      · rcases route.southward_tail_kind hy with hyBox | rfl
        · exact (ledger.first_bond_constant hyBox hold.symm).symm
        · rfl)
    p hp
  exact heq.trans (route.southOutside_first_eq_true context ledger)

/-- Every old prefix tile on the northward segment lies on the discarded false
shore of the translated window. -/
theorem northward_tail_second_eq_false
    (route : CriticalPortRoute3 data)
    (ledger : CriticalRouteWindow3 scale repeats cut delta
      S.glue.interactionLaw before.1 descriptor)
    {p : Geometry.Position 3} (hp : p ∈ route.northward.support.tail) :
    (descriptor.translate
      (Blocks.scaleVector scale ![delta, 0, 0])).toWindow p = false := by
  have hafter : data.after.1 =
      before.1.place placement.position placement.tile := by
    simp [CriticalStepData3.after]
  have heq := Geometry.value_eq_end_on_walk_tail
    (descriptor.translate
      (Blocks.scaleVector scale ![delta, 0, 0])).toWindow route.northward
    (by
      intro x y hx hy hbond
      have hxAway : x ≠ placement.position := by
        intro heq
        apply route.child_not_mem_northward_tail
        simpa [heq] using hx
      have hyAway : y ≠ placement.position := by
        intro heq
        apply route.child_not_mem_northward_tail
        simpa [heq] using hy
      have hold : Bonded S.glue.interactionLaw before.1 x y := by
        have hbond' : Bonded S.glue.interactionLaw data.after.1 x y := hbond
        rw [hafter] at hbond'
        exact hbond'.of_place_of_away hxAway hyAway
      rcases route.northward_tail_kind hx with rfl | hxBox
      · rcases route.northward_tail_kind hy with rfl | hyBox
        · rfl
        · exact (ledger.second_bond_constant hyBox hold.symm).symm
      · exact ledger.second_bond_constant hxBox hold)
    p hp
  exact heq.trans (route.northOutside_second_eq_false ledger)

/-! ### The two port endpoints, read as planar Figure-7 exit addresses

The endpoint is a three-dimensional macroblock at an unknown clean-legal
macro-height.  What is named below is therefore the exit family of its
*horizontal projection*, which is precisely the input shape of
`ThreeD.forbiddenReplayColumn3`: that theorem forbids the whole vertical column
over an exit address, so a `z = ±1` landing is refuted by the same application
as a landing in the drawn plane.  No case analysis on the macro-height occurs
anywhere in these two proofs. -/

/-- The projected south route endpoint is one of the two planar columns in the
long upper arm's forbidden lower exit family. -/
theorem southOutside_project_mem_lowerExitFamily3
    (route : CriticalPortRoute3 data) :
    lowerExitFamily repeats
      (Blocks.SliceEmbedding.plane2In3.project
        (Blocks.blockIndex scale route.southOutside)) := by
  rw [project_blockIndex_point3]
  obtain ⟨hcolumn, -, -⟩ := portNeighbor_coords3 route.southOutside_block
  have hrow := route.southOutside_blockRow3
  obtain ⟨hcell, -, -, -⟩ :=
    (inCriticalBox3_iff_coords scale ((repeats : ℤ) + 1)
      route.southCell).mp route.southCell_in_box
  rcases hcell with hwest | heast
  · exact Or.inl (by rw [point_eq_point]; omega)
  · exact Or.inr (by unfold missingLower; rw [point_eq_point]; omega)

/-- After normalization, the projected north route endpoint is one of the two
planar columns in the shortened lower arm's forbidden upper exit family. -/
theorem normalizedNorthOutside_project_mem_upperExitFamily3
    (route : CriticalPortRoute3 data) {short : ℕ}
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    upperExitFamily short
      (Blocks.SliceEmbedding.plane2In3.project
        (Blocks.blockIndex scale (Movies.normalizePosition
          (Blocks.scaleVector scale ![delta, 0, 0]) route.northOutside))) := by
  rw [project_blockIndex_point3, blockColumn_normalize_horizontal3,
    blockRow_normalize_horizontal3]
  obtain ⟨hcolumn, -, -⟩ := portNeighbor_coords3 route.northOutside_block
  have hrow := route.northOutside_blockRow3
  obtain ⟨hcell, -, -, -⟩ :=
    (inCriticalBox3_iff_coords scale ((repeats : ℤ) + 1)
      route.northCell).mp route.northCell_in_box
  rcases hcell with hwest | heast
  · exact Or.inl (by rw [point_eq_point]; omega)
  · exact Or.inr (by unfold missingUpper; rw [point_eq_point]; omega)

/-- Endpoint reached by copying old prefix tiles after the critical tile.  Which
of the two directed halves is replayed is dictated by the retained parent, not
by a choice made after seeing where the copy lands. -/
def replayExitPosition3
    (route : CriticalPortRoute3 data)
    (anchor : CriticalReplayAnchor3 data descriptor.toWindow
      (Blocks.scaleVector scale ![delta, 0, 0])) :
    Geometry.Position 3 :=
  match anchor with
  | .left _ _ => route.southOutside
  | .right _ _ => Movies.normalizePosition
      (Blocks.scaleVector scale ![delta, 0, 0]) route.northOutside

/-- **Replay the critical tile and then only the old prefix tiles on the
discarded shore.**

The result is a genuine production from the hybrid whose last placement sits in
a macroblock whose horizontal projection is a genuine Figure-7 port exit
address.  Two points of discipline:

* the whole replayed list is old material — `LabeledContinuation3.old_values`
  rolled every value back to `before` — and each of its vacancy obligations is
  discharged against the *hybrid*, using `Figure4PrefixGeometry3`'s pumping
  eliminators, before the corresponding tile is placed;
* the exit address is named as the projection of the endpoint's macroblock, so
  the theorem makes no claim about which macro-height the replay landed at.
  `ThreeD.forbiddenReplayColumn3` forbids the whole column, so a `z = ±1`
  landing needs no separate treatment.

The empty-continuation case is the direct landing, where the critical tile is
itself the port endpoint. -/
theorem replay_to_forbiddenPort3
    (route : CriticalPortRoute3 data)
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (ledger : CriticalRouteWindow3 scale repeats cut delta
      S.glue.interactionLaw before.1 descriptor)
    (anchor : CriticalReplayAnchor3 data descriptor.toWindow
      (Blocks.scaleVector scale ![delta, 0, 0]))
    (htemperature : S.TemperatureOne)
    (hybrid : S.State)
    (hhybrid : hybrid.1 = Movies.hybridRaw descriptor.toWindow
      (Blocks.scaleVector scale ![delta, 0, 0]) before.1 before.1)
    {short : ℕ} (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    ∃ finish : S.State,
      S.FiniteProduces hybrid finish ∧
        ArmRowsUnchanged3 scale hybrid.1 finish.1 ∧
          Blocks.OccupiedBlock scale finish.1
            (Blocks.blockIndex scale (replayExitPosition3 route anchor)) ∧
            (upperExitFamily short
                (Blocks.SliceEmbedding.plane2In3.project
                  (Blocks.blockIndex scale
                    (replayExitPosition3 route anchor))) ∨
              lowerExitFamily repeats
                (Blocks.SliceEmbedding.plane2In3.project
                  (Blocks.blockIndex scale
                    (replayExitPosition3 route anchor)))) := by
  let shift := Blocks.scaleVector scale (![delta, 0, 0] : Geometry.Position 3)
  cases anchor with
  | left hparentSide hchildVacant =>
      let anchor : CriticalReplayAnchor3 data descriptor.toWindow shift :=
        .left hparentSide hchildVacant
      rcases anchor.replay htemperature hybrid hhybrid with
        ⟨next, hcritical, hchildNext, hnextRaw⟩
      rcases route.exists_southContinuation3 with ⟨continuation⟩
      have htailPosition : ∀ node ∈ continuation.tail,
          node.1 ∈ route.southward.support.tail := by
        intro node hnode
        rw [← continuation.positions]
        exact List.mem_map.mpr ⟨node, hnode, rfl⟩
      have hvacant : ∀ node ∈ continuation.tail,
          Configuration.Vacant next.1 node.1 := by
        intro node hnode
        have hpTail := htailPosition node hnode
        have hpRegion := route.southward_tail_inCriticalReplayRegion3 hpTail
        have hpSide := route.southward_tail_first_eq_true context ledger hpTail
        have hpForward := context.forwardReplayRegion_vacant hpRegion
        have hpHybrid : Configuration.Vacant hybrid.1 node.1 := by
          rw [hhybrid]
          change Movies.hybridRaw descriptor.toWindow shift
            before.1 before.1 node.1 = none
          rw [Movies.hybridRaw_of_true _ _ _ _ hpSide]
          have htranslate := Configuration.translate_apply (-shift) before.1
            (Geometry.Position.translate shift node.1)
          simpa [shift] using htranslate.trans hpForward
        have hpNe : node.1 ≠ placement.position := by
          intro heq
          apply route.child_not_mem_southward_tail
          simpa [heq] using hpTail
        rw [hnextRaw]
        simpa [CriticalReplayAnchor3.childPosition, anchor] using
          (show Configuration.Vacant
              (hybrid.1.place placement.position placement.tile) node.1 by
            change hybrid.1.place placement.position placement.tile node.1 =
              none
            rw [Configuration.place_of_ne hybrid.1 placement.tile hpNe]
            exact hpHybrid)
      rcases S.replayPositivePath htemperature next
          (placement.position, placement.tile) continuation.tail hchildNext
          continuation.chain continuation.positions_nodup
          continuation.inventory hvacant with
        ⟨finish, htailReplay, htailPlaced, htailUnchanged⟩
      have hnextFinish := htailReplay.isSubconfiguration S
      have hendValue : ∃ tile,
          finish.1 route.southOutside = some tile := by
        rcases continuation.parent_or_endpoint with hdirect | ⟨tile, htile⟩
        · exact ⟨placement.tile, hnextFinish _ _ (by
            rw [← hdirect]
            exact hchildNext)⟩
        · exact ⟨tile, htailPlaced _ htile⟩
      rcases hendValue with ⟨endpointTile, hendValue⟩
      have hoccupied : Blocks.OccupiedBlock scale finish.1
          (Blocks.blockIndex scale route.southOutside) :=
        (Blocks.occupiedBlock_iff_exists_physical finish.1
          (Blocks.blockIndex scale route.southOutside)).mpr
          ⟨route.southOutside,
            (Blocks.mem_cells_iff scale _ _).mpr rfl,
            by simp [Configuration.support, hendValue]⟩
      have hrows : ArmRowsUnchanged3 scale hybrid.1 finish.1 := by
        intro p hpRow
        have hpNotTail : p ∉ continuation.tail.map Prod.fst := by
          intro hpTail
          rcases List.mem_map.mp hpTail with ⟨node, hnode, hposition⟩
          have hrouteTail := htailPosition node hnode
          have hregion :=
            route.southward_tail_inCriticalReplayRegion3 hrouteTail
          have hrowNe := hregion.blockRow_ne_three
          have hpBlock := congrArg (fun q => Blocks.blockIndex scale q 1)
            hposition
          rcases hpRow with hpThree | hpNegThree
          · exact hrowNe.1 (hpBlock.trans hpThree)
          · exact hrowNe.2 (hpBlock.trans hpNegThree)
        have hpNotChild : p ≠ anchor.childPosition := by
          intro hpChild
          have hregion := data.child_inCriticalReplayRegion3
          have hrowNe := hregion.blockRow_ne_three
          have hpBlock := congrArg (fun q => Blocks.blockIndex scale q 1)
            hpChild
          rcases hpRow with hpThree | hpNegThree
          · exact hrowNe.1 (hpBlock.symm.trans hpThree)
          · exact hrowNe.2 (hpBlock.symm.trans hpNegThree)
        calc
          finish.1 p = next.1 p := htailUnchanged p hpNotTail
          _ = (hybrid.1.place anchor.childPosition placement.tile) p := by
            rw [hnextRaw]
          _ = hybrid.1 p :=
            Configuration.place_of_ne hybrid.1 placement.tile hpNotChild
      refine ⟨finish, hcritical.trans htailReplay, hrows, ?_, ?_⟩
      · simpa [replayExitPosition3, anchor] using hoccupied
      · exact Or.inr (by
          simpa [replayExitPosition3, anchor] using
            route.southOutside_project_mem_lowerExitFamily3)
  | right hparentSide hchildVacant =>
      let anchor : CriticalReplayAnchor3 data descriptor.toWindow shift :=
        .right hparentSide hchildVacant
      rcases anchor.replay htemperature hybrid hhybrid with
        ⟨next, hcritical, hchildNext, hnextRaw⟩
      rcases route.exists_northContinuation3 with ⟨continuation⟩
      let normalizedTail := continuation.tail.map fun node =>
        (Movies.normalizePosition shift node.1, node.2)
      have hnormalizedChain : PositiveLabeledPath S.glue.interactionLaw
          (Movies.normalizePosition shift placement.position, placement.tile)
          normalizedTail := by
        simpa [normalizedTail, Movies.normalizePosition] using
          continuation.chain.translate (-shift)
      have hnormalizedNodup : (normalizedTail.map Prod.fst).Nodup := by
        have hpositions : normalizedTail.map Prod.fst =
            (continuation.tail.map Prod.fst).map
              (Geometry.Position.translate (-shift)) := by
          simp [normalizedTail, Movies.normalizePosition, Function.comp_def]
        rw [hpositions, List.nodup_map_iff
          (Geometry.Position.translate_injective (-shift))]
        exact continuation.positions_nodup
      have hnormalizedInventory : ∀ node ∈ normalizedTail,
          node.2 ∈ S.tileSet := by
        intro node hnode
        rcases List.mem_map.mp hnode with ⟨source, hsource, rfl⟩
        exact continuation.inventory source hsource
      have hnormalizedVacant : ∀ node ∈ normalizedTail,
          Configuration.Vacant next.1 node.1 := by
        intro node hnode
        rcases List.mem_map.mp hnode with ⟨source, hsource, rfl⟩
        have hpTail : source.1 ∈ route.northward.support.tail := by
          rw [← continuation.positions]
          exact List.mem_map.mpr ⟨source, hsource, rfl⟩
        have hpRegion := route.northward_tail_inCriticalReplayRegion3 hpTail
        have hpSecondSide := route.northward_tail_second_eq_false ledger hpTail
        have hpSide : descriptor.toWindow
            (Movies.normalizePosition shift source.1) = false := by
          have htranslate :=
            Geometry.Window.FiniteOverride.toWindow_translate_apply shift
              (Movies.normalizePosition shift source.1) descriptor
          have hdescriptor :
              (descriptor.translate shift).toWindow source.1 =
                descriptor.toWindow
                  (Movies.normalizePosition shift source.1) := by
            simpa [shift] using htranslate
          calc
            descriptor.toWindow
                (Movies.normalizePosition shift source.1) =
                (descriptor.translate shift).toWindow source.1 :=
              hdescriptor.symm
            _ = false := hpSecondSide
        have hpBackward := context.backwardReplayRegion_vacant hpRegion
        have hpHybrid : Configuration.Vacant hybrid.1
            (Movies.normalizePosition shift source.1) := by
          rw [hhybrid]
          change Movies.hybridRaw descriptor.toWindow shift
            before.1 before.1 (Movies.normalizePosition shift source.1) = none
          rw [Movies.hybridRaw_of_false _ _ _ _ hpSide]
          exact hpBackward
        have hpNe : source.1 ≠ placement.position := by
          intro heq
          apply route.child_not_mem_northward_tail
          simpa [heq] using hpTail
        have hpNormalizedNe :
            Movies.normalizePosition shift source.1 ≠
              Movies.normalizePosition shift placement.position := by
          intro heq
          apply hpNe
          exact Geometry.Position.translate_injective (-shift) (by
            simpa [Movies.normalizePosition] using heq)
        rw [hnextRaw]
        simpa [CriticalReplayAnchor3.childPosition, anchor] using
          (show Configuration.Vacant
              (hybrid.1.place
                (Movies.normalizePosition shift placement.position)
                placement.tile)
              (Movies.normalizePosition shift source.1) by
            change hybrid.1.place
              (Movies.normalizePosition shift placement.position)
              placement.tile
              (Movies.normalizePosition shift source.1) = none
            rw [Configuration.place_of_ne hybrid.1 placement.tile
              hpNormalizedNe]
            exact hpHybrid)
      rcases S.replayPositivePath htemperature next
          (Movies.normalizePosition shift placement.position, placement.tile)
          normalizedTail hchildNext hnormalizedChain hnormalizedNodup
          hnormalizedInventory hnormalizedVacant with
        ⟨finish, htailReplay, htailPlaced, htailUnchanged⟩
      have hnextFinish := htailReplay.isSubconfiguration S
      have hendValue : ∃ tile,
          finish.1 (Movies.normalizePosition shift route.northOutside) =
            some tile := by
        rcases continuation.parent_or_endpoint with hdirect | ⟨tile, htile⟩
        · exact ⟨placement.tile, hnextFinish _ _ (by
            rw [← hdirect]
            exact hchildNext)⟩
        · exact ⟨tile, htailPlaced _
            (List.mem_map.mpr ⟨(route.northOutside, tile), htile, rfl⟩)⟩
      rcases hendValue with ⟨endpointTile, hendValue⟩
      have hoccupied : Blocks.OccupiedBlock scale finish.1
          (Blocks.blockIndex scale
            (Movies.normalizePosition shift route.northOutside)) :=
        (Blocks.occupiedBlock_iff_exists_physical finish.1
          (Blocks.blockIndex scale
            (Movies.normalizePosition shift route.northOutside))).mpr
          ⟨Movies.normalizePosition shift route.northOutside,
            (Blocks.mem_cells_iff scale _ _).mpr rfl,
            by simp [Configuration.support, hendValue]⟩
      have hrows : ArmRowsUnchanged3 scale hybrid.1 finish.1 := by
        intro p hpRow
        have hpNotTail : p ∉ normalizedTail.map Prod.fst := by
          intro hpTail
          rcases List.mem_map.mp hpTail with ⟨normalized, hnormalized,
            hposition⟩
          rcases List.mem_map.mp hnormalized with ⟨source, hsource,
            hnormalizedEq⟩
          have hsourceTail : source.1 ∈ route.northward.support.tail := by
            rw [← continuation.positions]
            exact List.mem_map.mpr ⟨source, hsource, rfl⟩
          have hregion :=
            route.northward_tail_inCriticalReplayRegion3 hsourceTail
          have hrowNe := hregion.blockRow_ne_three
          have hrowNormalized :=
            blockRow_normalize_horizontal3 scale delta source.1
          have hnormalizedPosition :
              Movies.normalizePosition shift source.1 = p := by
            calc
              Movies.normalizePosition shift source.1 = normalized.1 :=
                congrArg Prod.fst hnormalizedEq
              _ = p := hposition
          have hpBlock : Blocks.blockIndex scale p 1 =
              Blocks.blockIndex scale source.1 1 := by
            calc
              Blocks.blockIndex scale p 1 =
                  Blocks.blockIndex scale
                    (Movies.normalizePosition shift source.1) 1 := by
                rw [hnormalizedPosition]
              _ = Blocks.blockIndex scale source.1 1 := hrowNormalized
          rcases hpRow with hpThree | hpNegThree
          · exact hrowNe.1 (hpBlock.symm.trans hpThree)
          · exact hrowNe.2 (hpBlock.symm.trans hpNegThree)
        have hpNotChild : p ≠ anchor.childPosition := by
          intro hpChild
          have hregion := data.child_inCriticalReplayRegion3
          have hrowNe := hregion.blockRow_ne_three
          have hrowNormalized :=
            blockRow_normalize_horizontal3 scale delta placement.position
          have hpBlock : Blocks.blockIndex scale p 1 =
              Blocks.blockIndex scale placement.position 1 := by
            rw [hpChild]
            simpa [CriticalReplayAnchor3.childPosition, anchor, shift] using
              hrowNormalized
          rcases hpRow with hpThree | hpNegThree
          · exact hrowNe.1 (hpBlock.symm.trans hpThree)
          · exact hrowNe.2 (hpBlock.symm.trans hpNegThree)
        calc
          finish.1 p = next.1 p := htailUnchanged p hpNotTail
          _ = (hybrid.1.place anchor.childPosition placement.tile) p := by
            rw [hnextRaw]
          _ = hybrid.1 p :=
            Configuration.place_of_ne hybrid.1 placement.tile hpNotChild
      refine ⟨finish, hcritical.trans htailReplay, hrows, ?_, ?_⟩
      · simpa [replayExitPosition3, anchor, shift] using hoccupied
      · exact Or.inl (by
          simpa [replayExitPosition3, anchor, shift] using
            route.normalizedNorthOutside_project_mem_upperExitFamily3 hshort)

end Figure4Route

end CriticalPortRoute3

/-! ## 6. The flagpole event: the critical tile is already the endpoint

When the first critical event is condition (2) rather than condition (1), no
route is needed.  `CriticalStepData3.eastWrapSoleBreak3` puts the fresh tile
itself in the flagpole macro-column — at *some* clean-legal macro-height, which
the statement below never has to determine, because the tail exit family is a
planar predicate about the projection. -/

namespace CriticalReplayAnchor3

variable {Label : Type*} [DecidableEq Label]
  {S : System 3 Label} {scale : ℕ+} {repeats : ℕ} {cut delta : ℤ}
  {shape : Shape} {before : S.State} {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}
  {descriptor : Geometry.Window.FiniteOverride 3}
  {data : CriticalStepData3 S scale ((repeats : ℤ) + 1)
    before placement enabled}

/-- Build the retained anchor for the three-dimensional Figure-4 geometry.

Both vacancy halves come from the pumping eliminators of
`Figure4PrefixGeometry3`, which already cover the whole replay region including
its four off-slice shadows and the three flagpole shells.  The only fact left
to the sibling double-window module is the *parent agreement*: that the two
window copies assign the retained old parent the same side.  Isolating it here
records exactly one open interface point rather than importing an unfinished
module. -/
theorem exists_of_parent_agreement_of_context3
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (hparentAgreement : descriptor.toWindow data.parent =
      (descriptor.translate
        (Blocks.scaleVector scale ![delta, 0, 0])).toWindow data.parent) :
    Nonempty (CriticalReplayAnchor3 data descriptor.toWindow
      (Blocks.scaleVector scale ![delta, 0, 0])) := by
  have hchild := data.child_inCriticalReplayRegion3
  have hagreeWindow : descriptor.toWindow data.parent =
      (descriptor.toWindow.translate
        (Blocks.scaleVector scale ![delta, 0, 0])) data.parent := by
    rw [hparentAgreement,
      Geometry.Window.FiniteOverride.toWindow_translate]
  exact exists_of_parent_agreement hagreeWindow
    (context.forwardReplayRegion_vacant hchild)
    (context.backwardReplayRegion_vacant hchild)

/-- If the least critical event is entry into the flagpole macro-column, replay
of the critical tile itself already occupies a macroblock over one of the two
unequal-arm tail exit addresses.

The three-dimensional content is entirely in what is *not* said: the fresh tile
may sit in the flagpole column's upper or lower shadow, and the conclusion
names only the projection, so that shell is forbidden by the same
`ThreeD.forbiddenReplayColumn3` application as the drawn block.  Restricting
this statement to the decoded `z = 0` block would leave the east wrap live
through a shadow, which is the failure mode `InFlagpoleColumn3` was widened to
close. -/
theorem replay_flagpole_to_forbiddenTail3
    (hflagpole : FlagpoleColumnOccupied3 scale ((repeats : ℤ) + 1)
      data.after.1)
    (anchor : CriticalReplayAnchor3 data descriptor.toWindow
      (Blocks.scaleVector scale ![delta, 0, 0]))
    (htemperature : S.TemperatureOne)
    (hybrid : S.State)
    (hhybrid : hybrid.1 = Movies.hybridRaw descriptor.toWindow
      (Blocks.scaleVector scale ![delta, 0, 0]) before.1 before.1)
    {short : ℕ} (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    ∃ finish : S.State,
      S.FiniteProduces hybrid finish ∧
        ArmRowsUnchanged3 scale hybrid.1 finish.1 ∧
          Blocks.OccupiedBlock scale finish.1
            (Blocks.blockIndex scale anchor.childPosition) ∧
            tailExitFamily repeats short
              (Blocks.SliceEmbedding.plane2In3.project
                (Blocks.blockIndex scale anchor.childPosition)) := by
  let shift := Blocks.scaleVector scale (![delta, 0, 0] : Geometry.Position 3)
  obtain ⟨z, -, -, hsourceBlock⟩ := data.eastWrapSoleBreak3 hflagpole
  have hsourceColumn :
      Blocks.blockIndex scale placement.position 0 = (repeats : ℤ) + 2 := by
    rw [hsourceBlock]; simp; omega
  have hsourceRow :
      Blocks.blockIndex scale placement.position 1 = 0 := by
    rw [hsourceBlock]; simp
  cases anchor with
  | left hparentSide hchildVacant =>
      let anchor : CriticalReplayAnchor3 data descriptor.toWindow shift :=
        .left hparentSide hchildVacant
      rcases anchor.replay htemperature hybrid hhybrid with
        ⟨finish, hproduce, hchild, hraw⟩
      have hchildValue : finish.1 placement.position = some placement.tile := by
        simpa [CriticalReplayAnchor3.childPosition, anchor] using hchild
      have hoccupied : Blocks.OccupiedBlock scale finish.1
          (Blocks.blockIndex scale placement.position) :=
        (Blocks.occupiedBlock_iff_exists_physical finish.1
          (Blocks.blockIndex scale placement.position)).mpr
          ⟨placement.position, (Blocks.mem_cells_iff scale _ _).mpr rfl,
            by
              change finish.1 placement.position ≠ none
              rw [hchildValue]
              simp⟩
      have hrows : ArmRowsUnchanged3 scale hybrid.1 finish.1 := by
        intro p hpRow
        have hpNotChild : p ≠ anchor.childPosition := by
          intro hpChild
          have hrowNe := data.child_inCriticalReplayRegion3.blockRow_ne_three
          have hpBlock := congrArg (fun q => Blocks.blockIndex scale q 1)
            hpChild
          rcases hpRow with hpThree | hpNegThree
          · exact hrowNe.1 (hpBlock.symm.trans hpThree)
          · exact hrowNe.2 (hpBlock.symm.trans hpNegThree)
        rw [hraw]
        exact Configuration.place_of_ne hybrid.1 placement.tile hpNotChild
      refine ⟨finish, hproduce, hrows, ?_, ?_⟩
      · simpa [CriticalReplayAnchor3.childPosition, anchor] using hoccupied
      · left
        have hproject :
            Blocks.SliceEmbedding.plane2In3.project
                (Blocks.blockIndex scale placement.position) =
              point ((repeats : ℤ) + 2) 0 := by
          rw [project_blockIndex_point3, point_eq_point]
          omega
        simpa [CriticalReplayAnchor3.childPosition, anchor] using hproject
  | right hparentSide hchildVacant =>
      let anchor : CriticalReplayAnchor3 data descriptor.toWindow shift :=
        .right hparentSide hchildVacant
      rcases anchor.replay htemperature hybrid hhybrid with
        ⟨finish, hproduce, hchild, hraw⟩
      let endpoint := Movies.normalizePosition shift placement.position
      have hchildValue : finish.1 endpoint = some placement.tile := by
        simpa [endpoint, CriticalReplayAnchor3.childPosition, anchor] using
          hchild
      have hoccupied : Blocks.OccupiedBlock scale finish.1
          (Blocks.blockIndex scale endpoint) :=
        (Blocks.occupiedBlock_iff_exists_physical finish.1
          (Blocks.blockIndex scale endpoint)).mpr
          ⟨endpoint, (Blocks.mem_cells_iff scale _ _).mpr rfl,
            by
              change finish.1 endpoint ≠ none
              rw [hchildValue]
              simp⟩
      have hrows : ArmRowsUnchanged3 scale hybrid.1 finish.1 := by
        intro p hpRow
        have hpNotChild : p ≠ anchor.childPosition := by
          intro hpChild
          have hrowNe := data.child_inCriticalReplayRegion3.blockRow_ne_three
          have hrowNormalized :=
            blockRow_normalize_horizontal3 scale delta placement.position
          have hpBlock : Blocks.blockIndex scale p 1 =
              Blocks.blockIndex scale placement.position 1 := by
            rw [hpChild]
            simpa [CriticalReplayAnchor3.childPosition, anchor, shift] using
              hrowNormalized
          rcases hpRow with hpThree | hpNegThree
          · exact hrowNe.1 (hpBlock.symm.trans hpThree)
          · exact hrowNe.2 (hpBlock.symm.trans hpNegThree)
        rw [hraw]
        exact Configuration.place_of_ne hybrid.1 placement.tile hpNotChild
      refine ⟨finish, hproduce, hrows, ?_, ?_⟩
      · simpa [CriticalReplayAnchor3.childPosition, anchor, endpoint] using
          hoccupied
      · right
        -- The transport is horizontal: it moves the flagpole placement
        -- exactly `delta` macro-columns west and touches neither its
        -- macro-row nor its (unknown) macro-height.
        have hcolumn : Blocks.blockIndex scale endpoint 0 =
            Blocks.blockIndex scale placement.position 0 - delta :=
          blockColumn_normalize_horizontal3 scale delta placement.position
        have hrow : Blocks.blockIndex scale endpoint 1 =
            Blocks.blockIndex scale placement.position 1 :=
          blockRow_normalize_horizontal3 scale delta placement.position
        have hproject :
            Blocks.SliceEmbedding.plane2In3.project
                (Blocks.blockIndex scale endpoint) =
              point ((short : ℤ) + 2) 0 := by
          rw [project_blockIndex_point3, point_eq_point]
          omega
        simpa [CriticalReplayAnchor3.childPosition, anchor, endpoint] using
          hproject

end CriticalReplayAnchor3

/-! ## 7. The critical replay core

Both first events discharged at once.  This is the whole Figure-7 route
argument except for the splice that produces the hybrid: it takes the hybrid as
a hypothesis and returns a production from it whose endpoint macroblock stands
over a Figure-7 exit address.

That endpoint is exactly the input of `ThreeD.forbiddenReplayColumn3`: it is
named by its *projection*, so a landing in either `z = ±1` shadow is refuted by
the same application as a landing in the drawn plane, and no clause of this
theorem restricts the macro-height. -/

/-- **The three-dimensional critical replay core.**  Given the first critical
transition of a run, the Figure-4 prefix geometry, the window ledger and a
retained anchor, replaying from the hybrid reaches an occupied macroblock whose
horizontal projection is a Figure-7 exit address, without disturbing either arm
lane.

The two branches are the two conditions of the repaired critical event:
condition (1) is discharged by extracting the loop-erased route and replaying
one of its directed halves, condition (2) by replaying the critical tile alone,
which is already in the flagpole column. -/
theorem replay_firstCriticalEvent_to_figureSevenExit3
    {Label : Type*} [DecidableEq Label] {S : System 3 Label}
    {scale : ℕ+} {repeats short : ℕ} {cut delta : ℤ} {shape : Shape}
    {before : S.State} {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    {data : CriticalStepData3 S scale ((repeats : ℤ) + 1)
      before placement enabled}
    {descriptor : Geometry.Window.FiniteOverride 3}
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (ledger : CriticalRouteWindow3 scale repeats cut delta
      S.glue.interactionLaw before.1 descriptor)
    (anchor : CriticalReplayAnchor3 data descriptor.toWindow
      (Blocks.scaleVector scale ![delta, 0, 0]))
    (htemperature : S.TemperatureOne)
    (hybrid : S.State)
    (hhybrid : hybrid.1 = Movies.hybridRaw descriptor.toWindow
      (Blocks.scaleVector scale ![delta, 0, 0]) before.1 before.1)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    ∃ finish : S.State, ∃ endpoint : Geometry.Position 3,
      S.FiniteProduces hybrid finish ∧
        ArmRowsUnchanged3 scale hybrid.1 finish.1 ∧
          Blocks.OccupiedBlock scale finish.1
            (Blocks.blockIndex scale endpoint) ∧
            FigureSevenExit repeats short
              (Blocks.SliceEmbedding.plane2In3.project
                (Blocks.blockIndex scale endpoint)) := by
  rcases data.critical_after with hbox | hflagpole
  · -- Condition (1): a positive-bond component of the six-block region joins
    -- the two finger sides.  Extract the route and replay one directed half.
    rcases CriticalPortRoute3.exists_ofBoxCritical3 hbox with ⟨route⟩
    rcases route.replay_to_forbiddenPort3 context ledger anchor htemperature
        hybrid hhybrid hshort with ⟨finish, hreplay, hrows, hoccupied, hport⟩
    refine ⟨finish, CriticalPortRoute3.replayExitPosition3 route anchor,
      hreplay, hrows, hoccupied, ?_⟩
    rcases hport with hupper | hlower
    · exact Or.inl hupper
    · exact Or.inr (Or.inl hlower)
  · -- Condition (2): the fresh tile is already in a flagpole shell.
    rcases anchor.replay_flagpole_to_forbiddenTail3 hflagpole htemperature
        hybrid hhybrid hshort with ⟨finish, hreplay, hrows, hoccupied, htail⟩
    exact ⟨finish, anchor.childPosition, hreplay, hrows, hoccupied,
      Or.inr (Or.inr htail)⟩

/-! ## 8. Where this module stops

The remaining step of the two-dimensional chain is
`Negative.spliceAndReplay_toFigure7Forbidden`
(`Tile/Negative/PathReplay.lean:1400`), which consumes
`UniformDoubleWindow.splice_of_flatMovieSignature_eq` to *produce* the hybrid
that `replay_firstCriticalEvent_to_figureSevenExit3` takes as a hypothesis.
Its three-dimensional ingredients — the Figure-4 descriptor pair
`firstDescriptor`/`secondDescriptor`, their agreement at an occupied neighbour,
and the three-dimensional uniform double window — live in the sibling
double-window module that is being built in parallel, so that step is
deliberately not attempted here.

Everything on this side of the seam is complete and unconditional.  The sibling
module closes the gap with two one-line instantiations:

* `CriticalRouteWindow3` from its `firstDescriptor_bond_constant_from_critical`,
  `secondDescriptor_bond_constant_from_critical`, `firstDescriptor_offRow` and
  `secondDescriptor_offRow`;
* the hypothesis of `CriticalReplayAnchor3.exists_of_parent_agreement_of_context3`
  from its `descriptors_agree_at_occupied_neighbour`.
-/

end ThreeD
end Negative
end Tile
