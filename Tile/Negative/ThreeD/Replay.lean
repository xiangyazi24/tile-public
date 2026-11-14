/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.ThreeD.Confinement

@[expose] public section


/-!
# The three-dimensional replay endpoint layer

The Figure-7 argument ends by pointing at a macroblock and saying "this one
cannot be occupied".  In two dimensions that sentence is unambiguous: the
target macroblock address *is* the simulator macroblock address.  For a
three-dimensional simulator decoded through the canonical plane
`Blocks.SliceEmbedding.plane2In3` (`embed p = ![p 0, p 1, 0]`) the sentence is
ambiguous, and the existing endpoint theorems resolve the ambiguity in the
weaker of the two possible ways.

`Tile/Negative/ForbiddenReplay.lean:53` and `:84` are already generic in the
simulator dimension, but their conclusion is

```
¬Blocks.OccupiedBlock scale simulator (slice.embed p)
```

i.e. they forbid occupancy of the **`z = 0` block only**.  That is not enough
in three dimensions.  Clean mapping measures distance in the *simulator*
macrogrid — this is `Blocks.MapsCleanlyTo`, the library's conservative typed
repair of Definition 2.1(3), whose printed form is ill-typed and, read
literally, bounds no macro-height at all; see the preamble of
`ThreeD/Clean.lean`.  So whenever the target cell under an exit-family
address is represented, its two vertical shadows at `z = ±1` are legal clean
fuzz; a replay endpoint is free to land in a shadow while the drawn `z = 0`
block stays empty.  A negative argument that only empties the plane therefore
has a hole exactly the height of the simulator.

This module closes that hole.  It supplies:

1. `ArmRowsUnchanged3`, the three-dimensional arm-row agreement invariant
   (`Tile/Negative/PathReplay.lean:23` in two dimensions), together with the
   geometric argument — not a guess — for why it must *not* carry a
   macro-height restriction, and a lemma converting the height-restricted
   variant into it under cleanliness;
2. the three forbidden exit families lifted to a three-dimensional simulator in
   **whole-column** form: for an exit address `p` no simulator macroblock whose
   horizontal projection is `p` is occupiable, at any macro-height at all.
   Two of the three are the Figure-7 arm exits; the third, `tailExitFamily`, is
   the flagpole endpoint of condition (2) and comes from the paragraph
   preceding Figure 7, so the source does not state three Figure-7 families;
3. one packaged endpoint theorem covering all three families and all heights
   at once, in both the `MapsCleanlyTo` and the `EquivalentProductions` calling
   conventions, which is what a three-dimensional capstone consumes.

The tool for (2) is `ThreeD.Clean.not_occupiedBlock_of_project_eq_of_forall_not_withinOneFace`,
which was written for exactly this purpose: it reduces emptiness of a
three-dimensional macroblock to a purely planar distance statement about its
projection, having already discharged all three height regimes (`z = 0` by
metric reflection, `z = ±1` by the no-diagonal-fuzz shadow rule, `|z| ≥ 2` by
derived height confinement).  The planar distance statements are the
dimension-free target-side facts
`Shape.NoTailBackbones.no_target_neighbor_exitFamily` and
`.no_target_neighbor_tailExitFamily` of `Tile/Witness/T18/Envelope.lean`, used
verbatim: nothing about the target changes when the simulator gains an axis.

**Scope.** This is the *endpoint* layer only.  The splice-dependent replay
route — loop-erasing the internal north–south connection of a first critical
placement and transporting it across a translated double window — needs the
three-dimensional double window and is deliberately not attempted here.
-/

namespace Tile
namespace Negative
namespace ThreeD

open ATAM
open Witness.T18

/-! ## 1. Arm-row agreement for a three-dimensional simulator

The two horizontal arm lanes of the Figure-4 prefix are the macro-rows `3` and
`-3`.  The replay route lives in macro-rows `-1 .. 1`, so a replay leaves the
arms untouched; exposing that as an invariant is what lets the later arm
classification avoid appealing to a picture of undisturbed arms. -/

/-- **Arm-row agreement in three dimensions.**  Two physical simulator
assemblies agree at every cell whose macroblock lies in one of the two arm
macro-rows.

*Why there is no macro-height quantifier, argued from the geometry.*  The
condition selects cells by their macro-**row** `Blocks.blockIndex scale p 1`
alone, and `p` ranges over all of `ℤ³`; the predicate therefore already
quantifies over every macro-height, including the two shadow heights `z = ±1`
and the remote heights `|z| ≥ 2`.  Adding a height hypothesis would *weaken*
the invariant, and weaken it in precisely the direction this module exists to
repair: a shadow cell of an arm block would be allowed to change silently.

Nor is the unrestricted form harder to establish.  The obligation a replay
discharges is that its placements all lie in macro-rows `-1 .. 1`; that
statement is about the row coordinate only and is insensitive to the height,
so the proof that arms are untouched never inspects `z`.  The height enters the
argument from the opposite side — cleanliness bounds it — and
`armRowsUnchanged3_of_nearSlice` below shows the two forms coincide for clean
assemblies anyway.  The correct choice is thus the strong one. -/
def ArmRowsUnchanged3 {Label : Type*} (scale : ℕ+)
    (before after : RawAssembly 3 (GluePort Label)) : Prop :=
  ∀ p, (Blocks.blockIndex scale p 1 = 3 ∨
      Blocks.blockIndex scale p 1 = -3) →
    after p = before p

/-- The height-restricted variant, recorded so that the comparison in
`ArmRowsUnchanged3` is a theorem rather than a claim.  It demands agreement
only at the three clean-legal macro-heights `-1, 0, 1`. -/
def ArmRowsUnchangedNearSlice3 {Label : Type*} (scale : ℕ+)
    (before after : RawAssembly 3 (GluePort Label)) : Prop :=
  ∀ p, (Blocks.blockIndex scale p 1 = 3 ∨
      Blocks.blockIndex scale p 1 = -3) →
    (-1 ≤ Blocks.blockIndex scale p 2 ∧ Blocks.blockIndex scale p 2 ≤ 1) →
    after p = before p

/-- Restricting arm-row agreement to the clean-legal heights loses nothing:
for two assemblies that both map cleanly onto the plane, a cell at a remote
macro-height is vacant in both, so the two forms of the invariant agree.

This is the promised justification: the strong, height-free `ArmRowsUnchanged3`
is not a stronger *assumption* in the situation where it is used, only a
stronger *statement*, so taking it costs nothing and prevents a shadow-height
loophole downstream. -/
theorem armRowsUnchanged3_of_nearSlice {Label : Type*} {scale : ℕ+}
    {TargetTile : Type*}
    {before after : RawAssembly 3 (GluePort Label)}
    {targetBefore targetAfter : Configuration (Geometry.Position 2) TargetTile}
    (hbefore : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      before targetBefore)
    (hafter : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      after targetAfter)
    (hnear : ArmRowsUnchangedNearSlice3 scale before after) :
    ArmRowsUnchanged3 scale before after := by
  intro p hrow
  by_cases hheight : -1 ≤ Blocks.blockIndex scale p 2 ∧
      Blocks.blockIndex scale p 2 ≤ 1
  · exact hnear p hrow hheight
  · -- Remote macro-height: cleanliness forbids any tile there, in either
    -- assembly, so both sides of the equation are `none`.
    have hbeforeNone : before p = none := by
      by_contra hne
      exact hheight (blockHeight_bounds_of_mem_support hbefore
        ((Configuration.mem_support before p).mpr hne))
    have hafterNone : after p = none := by
      by_contra hne
      exact hheight (blockHeight_bounds_of_mem_support hafter
        ((Configuration.mem_support after p).mpr hne))
    rw [hbeforeNone, hafterNone]

/-- Cell-level agreement on one three-dimensional macroblock gives equality of
the finite contents a representation decodes.  The two-dimensional statement
`Negative.extract_eq_of_agree_on_block` (`ArmClassification.lean:284`) is
hardwired to `RawAssembly 2`; its body is dimension-agnostic, so it is restated
here for the three-dimensional macrogrid rather than duplicated conceptually. -/
private theorem extract_eq_of_agree_on_block3 {Label : Type*} (scale : ℕ+)
    {first second : RawAssembly 3 (GluePort Label)}
    (q : Geometry.Position 3)
    (hagree : ∀ p, Blocks.blockIndex scale p = q → first p = second p) :
    Blocks.extract scale first q = Blocks.extract scale second q := by
  funext r
  exact hagree (Blocks.cellOf scale q r) (Blocks.blockIndex_cellOf scale q r)

/-- **Transfer along `ArmRowsUnchanged3`.**  Arm-row agreement of the physical
three-dimensional assemblies gives arm-row agreement of the *decoded* target
tiles.

Only the `z = 0` block over an arm address is sampled by
`Blocks.Representation.represented`, since the decoder reads
`plane2In3.embed q = ![q 0, q 1, 0]`.  The invariant nevertheless has to hold at
the shadow heights as well: a shadow cell over an arm block is a physical
simulator cell, it participates in bonds, and the replay route must be shown not
to disturb it.  Decoding is where the height collapses, not where the
obligation does. -/
theorem ArmRowsUnchanged3.represented_eq {Label : Type*} {scale : ℕ+}
    {before after : RawAssembly 3 (GluePort Label)}
    (harm : ArmRowsUnchanged3 scale before after)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label)) (TileType 2 (GluePort Glue)))
    {q : Geometry.Position 2} (hrow : q 1 = 3 ∨ q 1 = -3) :
    R.represented Blocks.SliceEmbedding.plane2In3 after q =
      R.represented Blocks.SliceEmbedding.plane2In3 before q := by
  refine congrArg R.decode (extract_eq_of_agree_on_block3 scale _ ?_)
  intro p hp
  refine harm p ?_
  have hrow' : Blocks.blockIndex scale p 1 = q 1 := by
    rw [hp]
    simp [Blocks.SliceEmbedding.plane2In3]
  rcases hrow with hrow | hrow
  · exact Or.inl (by rw [hrow']; exact hrow)
  · exact Or.inr (by rw [hrow']; exact hrow)

/-! ## 2. The vertical column over a planar macroblock address

Every planar macroblock address `p` of the page-20 picture names a *column* of
three clean-legal simulator macroblocks: the drawn one at `z = 0`, which is
`plane2In3.embed p`, and its two shadows at `z = ±1`.  The shadows are not
pathological — they are exactly the fuzz that Definition 2.1(3) grants above
and below represented support — so an argument that empties only the drawn
block leaves two thirds of the column available to a replay endpoint. -/

/-- The simulator macroblock at macro-height `z` over the planar macroblock
address `p`.  At `z = 0` this is the decoded block `plane2In3.embed p`; at
`z = ±1` it is one of the two vertical shadows permitted by clean mapping. -/
def shadowBlock (p : Geometry.Position 2) (z : ℤ) : Geometry.Position 3 :=
  ![p 0, p 1, z]

/-- The whole column over `p` projects back to `p`: the shadows carry no
horizontal displacement, which is what makes a purely planar distance fact
sufficient to empty all of them at once. -/
@[simp]
theorem project_shadowBlock (p : Geometry.Position 2) (z : ℤ) :
    Blocks.SliceEmbedding.plane2In3.project (shadowBlock p z) = p := by
  funext i
  fin_cases i <;> simp [shadowBlock, Blocks.SliceEmbedding.plane2In3]

/-- The drawn member of the column is the decoded block, so every statement
proved for the column specialises to the two-dimensional statement. -/
@[simp]
theorem shadowBlock_zero (p : Geometry.Position 2) :
    shadowBlock p 0 = Blocks.SliceEmbedding.plane2In3.embed p := by
  funext i
  fin_cases i <;> simp [shadowBlock, Blocks.SliceEmbedding.plane2In3]

/-- Macro-height of a column member, recorded for the height case analyses of
later modules. -/
@[simp]
theorem shadowBlock_apply_two (p : Geometry.Position 2) (z : ℤ) :
    shadowBlock p z 2 = z := rfl

/-! ## 3. The forbidden exit families, lifted to a three-dimensional simulator

The target-side content of Figure 7 is unchanged and is not re-proved here:
`Shape.NoTailBackbones.no_target_neighbor_exitFamily` and
`.no_target_neighbor_tailExitFamily` (`Tile/Witness/T18/Envelope.lean:669,686`)
already say that an exit address is farther than one *target* face from the
entire unequal-arm envelope, and they are statements about `Geometry.Position 2`
with no simulator in them at all.

What changes is the elimination step.  The two-dimensional endpoint uses
`Blocks.MapsCleanlyTo.not_occupiedBlock_of_forall_not_withinOneFace`, whose
distance hypothesis lives in the simulator macrogrid and which therefore only
speaks about `plane2In3.embed p`.  Here we use the three-dimensional eliminator
`ThreeD.Clean.not_occupiedBlock_of_project_eq_of_forall_not_withinOneFace`,
whose distance hypothesis lives in the *target* macrogrid and which accepts any
simulator block projecting to the exit address.  The conclusion is consequently
about the whole vertical column, and no separate shadow argument is needed. -/

section ExitFamilies

variable {scale : ℕ+} {SimulatorLabel : Type*}
  (R : Blocks.Representation 3 2 scale
    (TileType 3 (GluePort SimulatorLabel)) (TileType 2 (GluePort Glue)))
  (simulator : RawAssembly 3 (GluePort SimulatorLabel))
  (shape : Shape) {top bottom : ℕ}

/-- Unfolding of the representation-level cleanliness produced by
`Simulation.EquivalentProductions.clean` at a known represented image.  Isolated
so that the endpoint theorems below read as pure geometry. -/
private theorem mapsCleanlyTo_shapeAssembly
    (hrepresented : R.represented Blocks.SliceEmbedding.plane2In3 simulator =
      shapeAssembly shape)
    (hclean : R.MapsCleanly Blocks.SliceEmbedding.plane2In3 simulator) :
    Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3 simulator
      (shapeAssembly shape) := by
  unfold Blocks.Representation.MapsCleanly at hclean
  simpa only [hrepresented] using hclean

/-- **Whole-column endpoint for the two port-exit families.**  For a clean
three-dimensional simulator whose decoded image is a no-tail prefix with the
unequal arms, *no* simulator macroblock whose horizontal projection is an
upper- or lower-exit address is occupied — at any macro-height whatsoever.

This is strictly stronger than
`Negative.not_occupied_exitBlock_of_mapsCleanly` specialised to `plane2In3`,
which forbids only the `z = 0` member of the column. -/
theorem not_occupiedBlock_exitColumn_of_mapsCleanly
    (hrepresented : R.represented Blocks.SliceEmbedding.plane2In3 simulator =
      shapeAssembly shape)
    (hclean : R.MapsCleanly Blocks.SliceEmbedding.plane2In3 simulator)
    (hshape : shape.NoTailBackbones top bottom)
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2}
    (hexit : upperExitFamily bottom p ∨ lowerExitFamily top p)
    {b : Geometry.Position 3}
    (hproject : Blocks.SliceEmbedding.plane2In3.project b = p) :
    ¬Blocks.OccupiedBlock scale simulator b := by
  -- The exit address is not the origin macroblock, so the origin-pinned
  -- exceptional branch of Definition 2.1(3) is unavailable to the fuzz.
  have hnonorigin : p ≠ Geometry.Position.origin := by
    rcases hexit with hupper | hlower
    · exact upperExitFamily_ne_origin hmargin hupper
    · exact lowerExitFamily_ne_origin hmargin hgap hlower
  exact not_occupiedBlock_of_project_eq_of_forall_not_withinOneFace
    (mapsCleanlyTo_shapeAssembly R simulator shape hrepresented hclean)
    hnonorigin
    (hshape.no_target_neighbor_exitFamily hmargin hgap hexit) hproject

/-- **Whole-column endpoint for the flagpole-tail exit family.**  Same
statement for the two normalized locations of a first placement in the flagpole
macroblock. -/
theorem not_occupiedBlock_tailExitColumn_of_mapsCleanly
    (hrepresented : R.represented Blocks.SliceEmbedding.plane2In3 simulator =
      shapeAssembly shape)
    (hclean : R.MapsCleanly Blocks.SliceEmbedding.plane2In3 simulator)
    (hshape : shape.NoTailBackbones top bottom)
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hexit : tailExitFamily top bottom p)
    {b : Geometry.Position 3}
    (hproject : Blocks.SliceEmbedding.plane2In3.project b = p) :
    ¬Blocks.OccupiedBlock scale simulator b :=
  not_occupiedBlock_of_project_eq_of_forall_not_withinOneFace
    (mapsCleanlyTo_shapeAssembly R simulator shape hrepresented hclean)
    (tailExitFamily_ne_origin hmargin hexit)
    (hshape.no_target_neighbor_tailExitFamily hmargin hgap hexit) hproject

end ExitFamilies

/-! ## 4. One packaged endpoint, forbidden at every legal height

The three families are used together by the first-critical-event case analysis,
which does not know in advance which of them the endpoint belongs to.  They are
therefore packaged into a single predicate and a single theorem here, so that
the eventual three-dimensional capstone has exactly one endpoint fact to
consume. -/

/-- The union of the three forbidden exit families: the two north-port columns
of the shortened keystone box, the two south-port columns of the original
keystone box, and the two normalized first-placement locations in the flagpole
block.  Only the first two are the arm exits the source reads off Figure 7; the
flagpole family is the condition-(2) endpoint from the preceding paragraph. -/
def FigureSevenExit (top bottom : ℕ) (p : Geometry.Position 2) : Prop :=
  upperExitFamily bottom p ∨ lowerExitFamily top p ∨
    tailExitFamily top bottom p

section Packaged

variable {scale : ℕ+} {SimulatorLabel : Type*}
  (R : Blocks.Representation 3 2 scale
    (TileType 3 (GluePort SimulatorLabel)) (TileType 2 (GluePort Glue)))
  (simulator : RawAssembly 3 (GluePort SimulatorLabel))
  (shape : Shape) {top bottom : ℕ}

/-- **The three-dimensional Figure-7 endpoint.**  Let a three-dimensional
simulator map cleanly onto the plane and decode to a no-tail Figure-4 prefix
whose two arm backbones satisfy the separation margins.  Then no simulator
macroblock whose horizontal projection lies in any of the three forbidden
families — the two Figure-7 arm exits together with the separate condition-(2)
tail exit — is occupied: the drawn block at `z = 0` and both shadows at `z = ±1` alike,
and in fact at every macro-height, since heights `|z| ≥ 2` are already
eliminated by derived confinement.

This is the statement a three-dimensional capstone consumes, and it is strictly
stronger than its two-dimensional ancestor: the latter is the special case
`b = plane2In3.embed p` recovered in `not_occupiedBlock_figureSevenExit_embed`
below. -/
theorem not_occupiedBlock_figureSevenExit_of_mapsCleanly
    (hrepresented : R.represented Blocks.SliceEmbedding.plane2In3 simulator =
      shapeAssembly shape)
    (hclean : R.MapsCleanly Blocks.SliceEmbedding.plane2In3 simulator)
    (hshape : shape.NoTailBackbones top bottom)
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hexit : FigureSevenExit top bottom p)
    {b : Geometry.Position 3}
    (hproject : Blocks.SliceEmbedding.plane2In3.project b = p) :
    ¬Blocks.OccupiedBlock scale simulator b := by
  rcases hexit with hupper | hlower | htail
  · exact not_occupiedBlock_exitColumn_of_mapsCleanly R simulator shape
      hrepresented hclean hshape hmargin hgap (Or.inl hupper) hproject
  · exact not_occupiedBlock_exitColumn_of_mapsCleanly R simulator shape
      hrepresented hclean hshape hmargin hgap (Or.inr hlower) hproject
  · exact not_occupiedBlock_tailExitColumn_of_mapsCleanly R simulator shape
      hrepresented hclean hshape hmargin hgap htail hproject

/-- Explicit-height form: the shadow at macro-height `z` over an exit address is
unoccupiable.  Taking `z = -1` and `z = 1` gives precisely the two shadow blocks
that the planar page-20 reading leaves unaccounted for. -/
theorem not_occupiedBlock_figureSevenExit_shadow
    (hrepresented : R.represented Blocks.SliceEmbedding.plane2In3 simulator =
      shapeAssembly shape)
    (hclean : R.MapsCleanly Blocks.SliceEmbedding.plane2In3 simulator)
    (hshape : shape.NoTailBackbones top bottom)
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hexit : FigureSevenExit top bottom p) (z : ℤ) :
    ¬Blocks.OccupiedBlock scale simulator (shadowBlock p z) :=
  not_occupiedBlock_figureSevenExit_of_mapsCleanly R simulator shape
    hrepresented hclean hshape hmargin hgap hexit (project_shadowBlock p z)

/-- The two-dimensional endpoint recovered as the `z = 0` case, confirming that
nothing was lost in the lift. -/
theorem not_occupiedBlock_figureSevenExit_embed
    (hrepresented : R.represented Blocks.SliceEmbedding.plane2In3 simulator =
      shapeAssembly shape)
    (hclean : R.MapsCleanly Blocks.SliceEmbedding.plane2In3 simulator)
    (hshape : shape.NoTailBackbones top bottom)
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hexit : FigureSevenExit top bottom p) :
    ¬Blocks.OccupiedBlock scale simulator
      (Blocks.SliceEmbedding.plane2In3.embed p) := by
  have h := not_occupiedBlock_figureSevenExit_shadow R simulator shape
    hrepresented hclean hshape hmargin hgap hexit 0
  rwa [shadowBlock_zero] at h

/-- **Physical-cell form.**  No simulator tile occupies any cell whose
macroblock has the horizontal coordinates of an exit address, whatever the
macro-height of that cell's macroblock.

The window, movie and bond layers reason about cells rather than blocks, so
this is the shape in which they meet the endpoint. -/
theorem not_mem_support_of_blockIndex_figureSevenExit
    (hrepresented : R.represented Blocks.SliceEmbedding.plane2In3 simulator =
      shapeAssembly shape)
    (hclean : R.MapsCleanly Blocks.SliceEmbedding.plane2In3 simulator)
    (hshape : shape.NoTailBackbones top bottom)
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hexit : FigureSevenExit top bottom p)
    {cell : Geometry.Position 3}
    (hcolumn : Blocks.blockIndex scale cell 0 = p 0)
    (hrow : Blocks.blockIndex scale cell 1 = p 1) :
    cell ∉ simulator.support := by
  intro hcell
  have hoccupied : Blocks.OccupiedBlock scale simulator
      (Blocks.blockIndex scale cell) :=
    (Blocks.occupiedBlock_iff_exists_physical simulator
      (Blocks.blockIndex scale cell)).mpr
      ⟨cell, (Blocks.mem_cells_iff scale (Blocks.blockIndex scale cell) cell).mpr rfl,
        hcell⟩
  refine not_occupiedBlock_figureSevenExit_of_mapsCleanly R simulator shape
    hrepresented hclean hshape hmargin hgap hexit ?_ hoccupied
  funext i
  fin_cases i
  · simpa [Blocks.SliceEmbedding.plane2In3] using hcolumn
  · simpa [Blocks.SliceEmbedding.plane2In3] using hrow

end Packaged

/-! ## 5. Production-level calling convention

The capstone never holds `MapsCleanlyTo` directly; it holds a simulation, from
which the production-only core `Simulation.ProductionCore` supplies cleanliness
for every producible source state.  The wrappers below are the three-dimensional
analogues of `Negative.forbiddenReplayRow` and `.forbiddenReplayTail`, stated
against the weaker `ProductionCore` premise (full `EquivalentProductions`
supplies it through `Simulation.EquivalentProductions.productionCore`).

No terminality, decoder-observability or step-simulation clause is used. -/

section Productions

variable {scale : ℕ+} {SimulatorLabel : Type*} [DecidableEq SimulatorLabel]
  {simulatorSystem : System 3 SimulatorLabel}
  {R : Blocks.Representation 3 2 scale
    (TileType 3 (GluePort SimulatorLabel)) (TileType 2 (GluePort Glue))}

/-- **The three-dimensional forbidden replay column.**  In a simulation of the
planar temperature-two witness by a three-dimensional simulator, a producible
source state whose decoded image is a no-tail unequal-arm prefix cannot have an
occupied macroblock over any Figure-7 exit address, at any macro-height.

This is the contradiction the three-dimensional first-critical-event analysis
closes with: it no longer matters whether the replay endpoint landed in the
drawn plane or in one of its two legal shadows. -/
theorem forbiddenReplayColumn3
    (core : Simulation.ProductionCore R Blocks.SliceEmbedding.plane2In3
      simulatorSystem Witness.T18.system)
    {source : simulatorSystem.State}
    (hsource : simulatorSystem.Producible source)
    (shape : Shape) {top bottom : ℕ}
    (hrepresented : R.represented Blocks.SliceEmbedding.plane2In3 source.1 =
      shapeAssembly shape)
    (hshape : shape.NoTailBackbones top bottom)
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hexit : FigureSevenExit top bottom p)
    {b : Geometry.Position 3}
    (hproject : Blocks.SliceEmbedding.plane2In3.project b = p)
    (hoccupied : Blocks.OccupiedBlock scale source.1 b) : False :=
  not_occupiedBlock_figureSevenExit_of_mapsCleanly R source.1 shape
    hrepresented (core.clean source hsource) hshape hmargin hgap hexit hproject
    hoccupied

/-- Shadow-indexed restatement, the form in which a height case analysis meets
the endpoint: for every macro-height `z`, the block over an exit address at that
height is vacant. -/
theorem forbiddenReplayShadow3
    (core : Simulation.ProductionCore R Blocks.SliceEmbedding.plane2In3
      simulatorSystem Witness.T18.system)
    {source : simulatorSystem.State}
    (hsource : simulatorSystem.Producible source)
    (shape : Shape) {top bottom : ℕ}
    (hrepresented : R.represented Blocks.SliceEmbedding.plane2In3 source.1 =
      shapeAssembly shape)
    (hshape : shape.NoTailBackbones top bottom)
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hexit : FigureSevenExit top bottom p) (z : ℤ)
    (hoccupied : Blocks.OccupiedBlock scale source.1 (shadowBlock p z)) :
    False :=
  forbiddenReplayColumn3 core hsource shape hrepresented hshape hmargin hgap
    hexit (project_shadowBlock p z) hoccupied

/-- Cell-level restatement: no producible source state places a tile in a cell
whose macroblock stands over a Figure-7 exit address. -/
theorem forbiddenReplayCell3
    (core : Simulation.ProductionCore R Blocks.SliceEmbedding.plane2In3
      simulatorSystem Witness.T18.system)
    {source : simulatorSystem.State}
    (hsource : simulatorSystem.Producible source)
    (shape : Shape) {top bottom : ℕ}
    (hrepresented : R.represented Blocks.SliceEmbedding.plane2In3 source.1 =
      shapeAssembly shape)
    (hshape : shape.NoTailBackbones top bottom)
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hexit : FigureSevenExit top bottom p)
    {cell : Geometry.Position 3}
    (hcolumn : Blocks.blockIndex scale cell 0 = p 0)
    (hrow : Blocks.blockIndex scale cell 1 = p 1) :
    cell ∉ source.1.support :=
  not_mem_support_of_blockIndex_figureSevenExit R source.1 shape hrepresented
    (core.clean source hsource) hshape hmargin hgap hexit hcolumn hrow

end Productions

/-! ## 6. What this module deliberately does not do

The full Figure-7 replay has two halves.  The half above is the *endpoint*: a
named macroblock column is shown unoccupiable.  The other half is the *route* —
loop-erasing the internal north–south connection of a first box-critical
placement, restoring its two port bonds, and transporting the resulting simple
path across an exactly translated copy of a double window
(`Tile/Negative/PathReplay.lean`).  That half consumes the three-dimensional
double window and its splice, which are not available here, and it is therefore
not attempted in this module.  `ArmRowsUnchanged3` and its transfer lemma are
the interface the route half will hand back to the arm classification. -/

end ThreeD
end Negative
end Tile
