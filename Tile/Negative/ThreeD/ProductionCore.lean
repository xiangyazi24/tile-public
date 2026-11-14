/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.ProductionCore
public import Tile.Negative.ThreeD.Confinement
public import Tile.Simulation.Productions
public import Tile.Witness.T18.Frontier
public import Tile.Witness.T18.Envelope

@[expose] public section


/-!
# Selecting the first critical run of a three-dimensional simulator

This module is the *simulator-side* half of `Tile.Negative.ProductionCore`,
ported to a three-dimensional simulator decoded through
`Blocks.SliceEmbedding.plane2In3`.

The target system is unchanged: it is still the planar temperature-two witness
`Witness.T18.system`, and every statement about Figure-4 shapes, arm
backbones, the keystone, the flagpole and the two Figure-7 arm exits lives
in `Geometry.Position 2` exactly as before.  Consequently the whole
target-side half of the two-dimensional file — `equalFlaggedShape`,
`Branch.hasBackbone_*`, `Shape.*Backbone_*`, `near_*ExitFamily_*`,
`Shape.preFlagpole_of_backbones_of_flagpole_vacant` — is imported and reused
*verbatim*; it is not restated and not re-proved here.  What has to be redone
is precisely the part that mentions the simulator lattice: bonds, macroblocks,
occupancy, placement runs and the clean map.

## What genuinely changes in three dimensions

1. **Occupancy has a height.**  A north or south port of the repaired
   six-block critical region exposes an occupied *three-dimensional*
   macroblock `![x, ±1, z]`, and `z` is not known to be `0`.  The clean-fuzz
   witness must therefore be recovered from the *projection* of that block,
   which is what `exists_nearRepresented_project_of_occupiedBlock` below does:
   for `z = 0` by metric reflection through the plane, for `z = ±1` by the
   shadow rule.  Both are already proved in `ThreeD/Clean.lean`; here they are
   packaged in the positive `∃`-form the port lemmas consume.

2. **Both critical events are macro-columns, not macroblocks.**  The
   first-event case analysis below therefore covers the flagpole column at all
   three macro-heights `z ∈ {-1, 0, 1}` and all six blocks of the critical
   region.  No case is restricted to `z = 0`, and no case *assumes* a height:
   the height bound always arrives from `MapsCleanlyTo` via
   `ThreeD/Confinement.lean`, never as a hypothesis.

3. **Rollback is a macro-row fact, not a macro-height fact.**  The two arm
   lanes sit at macro-rows `±3`, and the replay region is confined to
   macro-rows `-1, 0, 1` by `InCriticalReplayRegion3.blockRow_bounds`.  That
   separation is height-independent, so the rollback lemmas transfer unchanged
   and, importantly, do not need cleanliness.

## Repair lane

The six-block critical region of `ThreeD/Critical.lean` is the repair of the
paper's page-20 planar picture: a represented keystone makes the keystone
column's `z = ±1` macroblock shadows legal clean fuzz, so a positive-bond
chain may bypass the drawn planar region.  Everything below is stated against
that repaired region; nothing here silently reintroduces the `z = 0`
restriction.
-/

namespace Tile
namespace Negative
namespace ThreeD

open ATAM
open Witness.T18

/-! ## 1. Coordinate bridge between the planar target and the simulator grid

Two throwaway normal-form lemmas.  The planar witness writes coordinates with
`Witness.T18.point`, the three-dimensional modules write them as explicit
`![x, y, z]` vectors, and `plane2In3` translates between the two.  Isolating
the translation here keeps every later proof free of `funext`/`fin_cases`
noise. -/

/-- The canonical embedding of a planar target macroblock address. -/
@[simp]
theorem embed_point (x y : ℤ) :
    Blocks.SliceEmbedding.plane2In3.embed (point x y) = ![x, y, 0] := rfl

/-- The horizontal projection of an explicit three-dimensional macroblock
address.  The macro-height is discarded, which is exactly why a shadow block
at `z = ±1` and the decoded block at `z = 0` produce the *same* planar
address — the reason the critical region had to be widened in `z`. -/
@[simp]
theorem project_vec (a b c : ℤ) :
    Blocks.SliceEmbedding.plane2In3.project ![a, b, c] = point a b := by
  funext i
  fin_cases i <;> simp

/-! ## 2. Clean fuzz, read horizontally

In two dimensions an occupied non-origin macroblock is *itself* within one
face of a represented target cell, and the two-dimensional chain uses that
witness directly.  In three dimensions the occupied block may be a shadow at
`z = ±1`, so the useful statement is about its horizontal projection. -/

/-- **Positive form of the three-dimensional clean-fuzz rule.**  Every
occupied non-origin macroblock of a clean simulator has a represented target
cell within one *planar* face of its horizontal projection.

This is the exact converse of the eliminator
`ThreeD.not_occupiedBlock_of_project_eq_of_forall_not_withinOneFace`, and it
is proved from the same trichotomy: at `z = 0` the block is the embedded image
of its projection and `plane2In3_reflectsFaceNeighborhood` transports the
witness back to the plane; at `z = ±1` the shadow rule says the projection is
*itself* represented, so the projection serves as its own witness at distance
zero.  Heights `|z| ≥ 2` never occur.

The `z = ±1` branch is where the planar reading of the paper fails: the
witness supplied there is the target cell under the shadow, which for a
represented keystone is the keystone itself. -/
theorem exists_nearRepresented_project_of_occupiedBlock
    {scale : ℕ+} {SimulatorTile TargetTile : Type*}
    {simulator : Configuration (Geometry.Position 3) SimulatorTile}
    {target : Configuration (Geometry.Position 2) TargetTile}
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {b : Geometry.Position 3} (hnonorigin : b ≠ Geometry.Position.origin)
    (hoccupied : Blocks.OccupiedBlock scale simulator b) :
    ∃ q, q ∈ target.support ∧
      Blocks.WithinOneFace (Blocks.SliceEmbedding.plane2In3.project b) q := by
  rcases occupiedBlock_trichotomy_of_mapsCleanly hclean hoccupied with
    horigin | ⟨_, hnear⟩ | ⟨_, hmem⟩
  · exact (hnonorigin horigin).elim
  · exact hnear
  · exact ⟨Blocks.SliceEmbedding.plane2In3.project b, hmem,
      Blocks.WithinOneFace.refl _⟩

/-! ## 3. From a physical bond to an occupied macroblock -/

/-- Either endpoint of a positive binding edge occupies its canonical
macroblock.  We state the right-endpoint form used for the external port
neighbour; no geometric occupancy is inferred merely from adjacency, the
witness is the neighbour's own tile.

This is the dimension-three instance of
`Tile.Negative.occupiedBlock_of_bonded_right`; the two-dimensional statement
is hard-wired to `RawAssembly 2` and cannot be reused as-is. -/
theorem occupiedBlock3_of_bonded_right
    {Label : Type*} [DecidableEq Label] {scale : ℕ+}
    {law : Model.InteractionLaw (GluePort Label)}
    {assembly : RawAssembly 3 (GluePort Label)}
    {first second : Geometry.Position 3}
    (hbond : Bonded law assembly first second) :
    Blocks.OccupiedBlock scale assembly (Blocks.blockIndex scale second) := by
  rcases hbond with ⟨face, _hfirst, hsecond, hpositive⟩
  rcases exists_neighbor_tile_of_positiveBond hpositive with
    ⟨neighborTile, hneighbor⟩
  apply (Blocks.occupiedBlock_iff_exists_physical assembly
    (Blocks.blockIndex scale second)).mpr
  refine ⟨second,
    (Blocks.mem_cells_iff scale (Blocks.blockIndex scale second) second).mpr
      rfl, ?_⟩
  change assembly second ≠ none
  rw [← hsecond, hneighbor]
  simp

/-! ## 4. Port families of the repaired region

A north or south port of the six-block region exposes an occupied external
macroblock.  In three dimensions that block is `![x, ±1, z]` with `x` in the
two critical columns and `z` an *unknown* clean-legal macro-height, so the
statement records the planar exit family of its **projection**: the target
geometry of Figure 7 lives in the plane, and the shadow at `z = ±1` sits over
the very same planar exit cell as the decoded block at `z = 0`.

Consequently these two lemmas already cover all six blocks of the repaired
region: the case split below is on the macro-column only, and the macro-height
`z` is carried through untouched. -/

/-- A north port of the repaired region exposes an occupied external
macroblock whose horizontal projection lies in the upper Figure-7 exit family.

The port displacement `![0, 1, 0]` changes the macro-row and preserves the
macro-height, so the external block sits at the *same* shadow level as the
port cell; the projection therefore forgets exactly the coordinate that the
planar target does not have. -/
theorem northPort3_externalBlock
    {Label : Type*} [DecidableEq Label] {scale : ℕ+} {repeats : ℕ}
    {law : Model.InteractionLaw (GluePort Label)}
    {assembly : RawAssembly 3 (GluePort Label)} {cell : Geometry.Position 3}
    (hport : IsNorthPort3 scale ((repeats : ℤ) + 1) law assembly cell) :
    ∃ block : Geometry.Position 3,
      upperExitFamily repeats
          (Blocks.SliceEmbedding.plane2In3.project block) ∧
        Blocks.OccupiedBlock scale assembly block := by
  obtain ⟨hcellBox, neighbor, hbond, hneighborBlock⟩ := hport
  refine ⟨Blocks.blockIndex scale neighbor, ?_,
    occupiedBlock3_of_bonded_right (scale := scale) hbond⟩
  obtain ⟨z, _, _, hwest | heast⟩ := hcellBox
  · -- Western critical column `column - 1 = repeats`: the drawn upper port.
    left
    rw [hneighborBlock, hwest]
    funext i
    fin_cases i <;>
      simp [Geometry.Position.translate, Geometry.AxisSign.coefficient]
  · -- Eastern critical column `column = repeats + 1`: `missingUpper`.
    right
    unfold missingUpper
    rw [hneighborBlock, heast]
    funext i
    fin_cases i <;>
      simp [Geometry.Position.translate, Geometry.AxisSign.coefficient]

/-- South-port counterpart of `northPort3_externalBlock`. -/
theorem southPort3_externalBlock
    {Label : Type*} [DecidableEq Label] {scale : ℕ+} {repeats : ℕ}
    {law : Model.InteractionLaw (GluePort Label)}
    {assembly : RawAssembly 3 (GluePort Label)} {cell : Geometry.Position 3}
    (hport : IsSouthPort3 scale ((repeats : ℤ) + 1) law assembly cell) :
    ∃ block : Geometry.Position 3,
      lowerExitFamily repeats
          (Blocks.SliceEmbedding.plane2In3.project block) ∧
        Blocks.OccupiedBlock scale assembly block := by
  obtain ⟨hcellBox, neighbor, hbond, hneighborBlock⟩ := hport
  refine ⟨Blocks.blockIndex scale neighbor, ?_,
    occupiedBlock3_of_bonded_right (scale := scale) hbond⟩
  obtain ⟨z, _, _, hwest | heast⟩ := hcellBox
  · left
    rw [hneighborBlock, hwest]
    funext i
    fin_cases i <;>
      simp [Geometry.Position.translate, Geometry.AxisSign.coefficient]
  · right
    unfold missingLower
    rw [hneighborBlock, heast]
    funext i
    fin_cases i <;>
      simp [Geometry.Position.translate, Geometry.AxisSign.coefficient]

/-! ## 5. Moving the critical column beyond the fixed seed

The paper chooses a sufficiently long arm and then treats the seed as visibly
far to its west.  As in two dimensions the picture is replaced by two logical
ingredients: finite support bounds the seed's macro-column, and either
critical event occupies a block at or east of the chosen arm length.

The only three-dimensional content is that the bound is taken on axis `0` of a
three-axis grid and that the flagpole event now ranges over a whole
macro-column; the macro-height is irrelevant to an `x`-coordinate bound, which
is exactly why the repair costs nothing here. -/

/-- A macroblock whose horizontal projection is not the planar origin block is
not the three-dimensional origin block either, at any macro-height.

This is how the origin exception of `MapsCleanlyTo` is discharged throughout
the file: the planar non-origin facts of the Figure-7 exit families
(`upperExitFamily_ne_origin` and friends) are reused verbatim and lifted here,
rather than being restated in three dimensions. -/
theorem ne_origin_of_project_ne_origin {b : Geometry.Position 3}
    (hproject : Blocks.SliceEmbedding.plane2In3.project b ≠
      Geometry.Position.origin) :
    b ≠ Geometry.Position.origin := by
  intro heq
  exact hproject (by rw [heq]; exact project_origin)

/-- A macro-column bound on the seed excludes both kinds of critical event
strictly beyond that bound.  The box case uses an actual positive north-port
bond to obtain an occupied external block; adjacency alone would not justify
occupancy.  The flagpole case now has to dismiss all three shells of the
flagpole macro-column, which the `x`-coordinate bound does uniformly. -/
theorem not_seedCriticalEvent3_of_blockBound
    {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+) {bound : ℤ} {repeats : ℕ}
    (hbound : ∀ cell ∈ S.seed.support,
      Blocks.blockIndex scale cell 0 ≤ bound)
    (hfar : bound < (repeats : ℤ)) :
    ¬CriticalEvent3 scale ((repeats : ℤ) + 1)
      S.glue.interactionLaw S.seed := by
  intro hcritical
  rcases hcritical with hbox | hflagpole
  · obtain ⟨northCell, _southCell, hnorth, _hsouth, _hpath⟩ := hbox
    obtain ⟨block, hfamily, hoccupied⟩ :=
      northPort3_externalBlock (repeats := repeats) hnorth
    have hblockFar : bound < block 0 := by
      rcases hfamily with hwest | heast
      · have h0 := congrFun hwest 0
        simp at h0
        omega
      · have h0 := congrFun heast 0
        simp [missingUpper] at h0
        omega
    exact (Blocks.not_occupiedBlock_of_axis_gt_upperBound
      (axis := (0 : Fin 3)) hbound hblockFar) hoccupied
  · obtain ⟨z, _, _, hoccupied⟩ := hflagpole
    have hblockFar : bound < (![(repeats : ℤ) + 1 + 1, 0, z]) 0 := by
      simp
      omega
    exact (Blocks.not_occupiedBlock_of_axis_gt_upperBound
      (axis := (0 : Fin 3)) hbound hblockFar) hoccupied

/-- For every requested margin there is an arm length whose prospective
critical event is absent from the fixed seed.  This is the quantified form of
“choose the Figure-4 construction sufficiently far east”, and it is the only
place where finiteness of the three-dimensional seed is used. -/
theorem exists_seedCriticalClear3_ge
    {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+) (minimum : ℕ) :
    ∃ repeats : ℕ, minimum ≤ repeats ∧
      ¬CriticalEvent3 scale ((repeats : ℤ) + 1)
        S.glue.interactionLaw S.seed := by
  obtain ⟨bound, hbound⟩ :=
    Blocks.exists_blockIndex_axis_upperBound S.seed_finite scale (0 : Fin 3)
  let repeats := max minimum (Int.natAbs bound + 1)
  have hminimum : minimum ≤ repeats := Nat.le_max_left _ _
  have habs : bound ≤ (Int.natAbs bound : ℤ) := Int.le_natAbs
  have hnat : Int.natAbs bound + 1 ≤ repeats := Nat.le_max_right _ _
  have hnatCast : ((Int.natAbs bound + 1 : ℕ) : ℤ) ≤ (repeats : ℤ) := by
    exact_mod_cast hnat
  have hfar : bound < (repeats : ℤ) := by omega
  exact ⟨repeats, hminimum,
    not_seedCriticalEvent3_of_blockBound S scale hbound hfar⟩

/-! ## 6. Reading a Figure-4 control state off a three-dimensional prefix -/

/-- Production soundness plus finite physical support exposes the exact
Figure-4 control state represented by a three-dimensional simulator prefix.

Only the slice changes relative to the two-dimensional statement: finiteness of
the decoded image is still proved from occupied canonical blocks (now the
embedded `z = 0` blocks), never inferred from a finite drawing, and the target
side is the unchanged planar witness. -/
theorem exists_reachableShape3_of_productionCore
    {Label : Type*} [DecidableEq Label]
    {S : System 3 Label} {scale : ℕ+}
    {R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue))}
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    (hempty : R.EmptyUndefined) {source : S.State}
    (hsource : S.Producible source) (hfinite : source.1.support.Finite) :
    ∃ shape : Shape, ShapeReachable shape ∧
      R.represented Blocks.SliceEmbedding.plane2In3 source.1 =
        shapeAssembly shape := by
  obtain ⟨targetState, htargetProducible, htargetRaw⟩ := core.sound source hsource
  have hrepresentedFinite :=
    R.finite_represented_support_of_finite_support
      Blocks.SliceEmbedding.plane2In3 source.1 hempty hfinite
  have htargetFinite : targetState.1.support.Finite := by
    rw [htargetRaw]
    exact hrepresentedFinite
  have htargetFiniteProduces :=
    htargetProducible.toFiniteProduces_of_finite_result
      Witness.T18.system htargetFinite
  obtain ⟨shape, hreachable, hshapeRaw⟩ :=
    Witness.T18.FiniteProduces.exists_reachableShape htargetFiniteProduces
  exact ⟨shape, hreachable, htargetRaw.symm.trans hshapeRaw⟩

/-- Data retained after coverage, finite-stage capture, and least-critical
selection, for a three-dimensional simulator.

The stored critical run is selected against `CriticalEvent3`, i.e. against the
*repaired* six-block region and the three-shell flagpole column, so the
`before` state of `critical` is genuinely free of every off-slice bypass — not
merely of the planar event drawn on page 20. -/
structure CoveredFirstCriticalRun3
    {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+) (repeats : ℕ)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue))) where
  critical : FirstCriticalRunData3 S scale ((repeats : ℤ) + 1)
  final_producible : S.Producible critical.final
  represented_final :
    R.represented Blocks.SliceEmbedding.plane2In3 critical.final.1 =
      shapeAssembly (equalFlaggedShape repeats)
  emptyUndefined : R.EmptyUndefined

/-! ## 7. Rollback across the first critical placement

The two arm lanes are at macro-rows `±3` and the whole replay region is
confined to macro-rows `-1, 0, 1`.  That separation is a statement about the
`y` axis alone, so it survives the `z`-widening of the region untouched — and,
being definitional, it needs no cleanliness hypothesis. -/

/-- The first critical placement lies in the replay region, whose macro-rows
are `-1, 0, 1`, so it cannot modify the canonical upper-arm macroblock at
macro-row `3`.  This is the exact block-level rollback fact hidden by the
spatial separation in Figure 5.

The excluded block is the *embedded* target block `![repeats, 3, 0]`: it is
the only block the decoder samples over that target address, so this is
precisely the hypothesis that the decode of the upper arm cannot change. -/
theorem CriticalStepData3.child_block_ne_topArm
    {Label : Type*} [DecidableEq Label] {S : System 3 Label}
    {scale : ℕ+} {repeats : ℕ} {before : S.State}
    {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData3 S scale ((repeats : ℤ) + 1)
      before placement enabled) :
    Blocks.blockIndex scale placement.position ≠
      Blocks.SliceEmbedding.plane2In3.embed (point (repeats : ℤ) 3) := by
  intro htop
  have hbounds :=
    InCriticalReplayRegion3.blockRow_bounds data.child_inCriticalReplayRegion3
  rw [htop] at hbounds
  simp at hbounds

/-- Symmetric lower-arm rollback block, at macro-row `-3`. -/
theorem CriticalStepData3.child_block_ne_bottomArm
    {Label : Type*} [DecidableEq Label] {S : System 3 Label}
    {scale : ℕ+} {repeats : ℕ} {before : S.State}
    {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData3 S scale ((repeats : ℤ) + 1)
      before placement enabled) :
    Blocks.blockIndex scale placement.position ≠
      Blocks.SliceEmbedding.plane2In3.embed (point (repeats : ℤ) (-3)) := by
  intro hbottom
  have hbounds :=
    InCriticalReplayRegion3.blockRow_bounds data.child_inCriticalReplayRegion3
  rw [hbottom] at hbounds
  simp at hbounds

/-- A critical placement outside the canonical simulator block of a target
address leaves that address's decoded value literally unchanged.  This is block
locality plus the Euclidean address partition; it does not assume a global
one-target-tile simulation step.

In three dimensions the sampled block is `plane2In3.embed q`, so the
hypothesis is a statement about the *embedded* block only: off-slice growth at
`z = ±1` is irrelevant here precisely because the decoder never samples it. -/
theorem CriticalStepData3.represented_eq_before_of_child_block_ne
    {Label : Type*} [DecidableEq Label] {S : System 3 Label}
    {scale : ℕ+} {column : ℤ} {before : S.State}
    {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData3 S scale column before placement enabled)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label)) (TileType 2 (GluePort Glue)))
    (q : Geometry.Position 2)
    (hblock : Blocks.blockIndex scale placement.position ≠
      Blocks.SliceEmbedding.plane2In3.embed q) :
    R.represented Blocks.SliceEmbedding.plane2In3 data.after.1 q =
      R.represented Blocks.SliceEmbedding.plane2In3 before.1 q := by
  change R.decode (Blocks.extract scale data.after.1
      (Blocks.SliceEmbedding.plane2In3.embed q)) =
    R.decode (Blocks.extract scale before.1
      (Blocks.SliceEmbedding.plane2In3.embed q))
  rw [CriticalStepData3.after, S.attachState_val]
  rw [Blocks.extract_place_of_blockIndex_ne scale before.1
    placement.position placement.tile
    (Blocks.SliceEmbedding.plane2In3.embed q) hblock]

/-! ## 8. The decoded successor of the first critical event

This is the first-event case analysis proper.  It has to cover, without
restricting any case to `z = 0`:

* a box event out of any of the **six** blocks of the repaired region, north
  or south, at macro-height `-1`, `0` or `1`;
* a flagpole event in any of the **three** shells of the flagpole
  macro-column.

In every case the macro-height is supplied by the region predicate or by
cleanliness — it is never assumed — and the clean-fuzz witness is recovered
horizontally by `exists_nearRepresented_project_of_occupiedBlock`, so a shadow
block and the decoded block feed the *same* planar target lemma. -/

/-- Production semantics and clean mapping force both completed target arms in
the decoded successor of the first physical critical event.  The box branch
uses its two actual external port bonds; the flagpole branch uses its actual
occupied flagpole macroblock at whichever shell it fired in. -/
theorem CoveredFirstCriticalRun3.after_hasBackbones
    {Label : Type*} [DecidableEq Label]
    {S : System 3 Label} {scale : ℕ+} {repeats : ℕ}
    {R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue))}
    (data : CoveredFirstCriticalRun3 S scale repeats R)
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    (hmargin : 2 ≤ repeats) :
    ∃ shape : Shape, ShapeReachable shape ∧
      R.represented Blocks.SliceEmbedding.plane2In3
          data.critical.step.after.1 = shapeAssembly shape ∧
        shape.top.HasBackbone repeats ∧
          shape.bottom.HasBackbone repeats := by
  have hafterRun : S.PlacementRun S.seedState
      (data.critical.leading ++ [data.critical.placement])
      data.critical.step.after :=
    data.critical.leading_run.snoc S data.critical.enabled rfl
  have hafterFinite : S.FiniteProduces S.seedState
      data.critical.step.after := hafterRun.toFiniteProduces S
  have hafterProducible : S.Producible data.critical.step.after :=
    hafterFinite.toProduces S
  have hafterSupportFinite : data.critical.step.after.1.support.Finite :=
    hafterFinite.finite_support_of_seed S
  obtain ⟨shape, hreachable, hshapeRaw⟩ :=
    exists_reachableShape3_of_productionCore core data.emptyUndefined
      hafterProducible hafterSupportFinite
  -- The decoded successor is a subconfiguration of the decoded final image.
  have hdecodedSub := R.represented_mono
    Blocks.SliceEmbedding.plane2In3
    (data.critical.trailing_run.isSubconfiguration S)
  rw [hshapeRaw, data.represented_final] at hdecodedSub
  have hclean := core.clean data.critical.step.after hafterProducible
  change Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
    data.critical.step.after.1
      (R.represented Blocks.SliceEmbedding.plane2In3
        data.critical.step.after.1) at hclean
  have hbackbones : shape.top.HasBackbone repeats ∧
      shape.bottom.HasBackbone repeats := by
    rcases data.critical.step.critical_after with hbox | hflagpole
    · -- Condition (1): a positive-bond component of the six-block region is
      -- attached across both the north and the south macroblock face.
      obtain ⟨northCell, southCell, hnorth, hsouth, _hpath⟩ := hbox
      obtain ⟨northBlock, hnorthFamily, hnorthOccupied⟩ :=
        northPort3_externalBlock hnorth
      obtain ⟨southBlock, hsouthFamily, hsouthOccupied⟩ :=
        southPort3_externalBlock hsouth
      -- Both external blocks are far east, hence never the origin block, at
      -- any of the three macro-heights they may have fired at.
      have hnorthNonorigin : northBlock ≠ Geometry.Position.origin :=
        ne_origin_of_project_ne_origin
          (upperExitFamily_ne_origin hmargin hnorthFamily)
      have hsouthNonorigin : southBlock ≠ Geometry.Position.origin :=
        ne_origin_of_project_ne_origin
          (Tile.Negative.lowerExitFamily_ne_origin_equal hmargin hsouthFamily)
      obtain ⟨northWitness, hnorthSupport, hnorthFace⟩ :=
        exists_nearRepresented_project_of_occupiedBlock hclean
          hnorthNonorigin hnorthOccupied
      obtain ⟨southWitness, hsouthSupport, hsouthFace⟩ :=
        exists_nearRepresented_project_of_occupiedBlock hclean
          hsouthNonorigin hsouthOccupied
      rw [hshapeRaw] at hnorthSupport hsouthSupport
      exact ⟨
        Tile.Negative.Shape.topBackbone_of_upperPortWitness
          hmargin hreachable.valid hdecodedSub hnorthFamily
          hnorthSupport hnorthFace,
        Tile.Negative.Shape.bottomBackbone_of_lowerPortWitness
          hmargin hreachable.valid hdecodedSub hsouthFamily
          hsouthSupport hsouthFace⟩
    · -- Condition (2): the flagpole macro-column is occupied at some shell
      -- `z ∈ {-1, 0, 1}`.  The shell index is discarded by projection, which
      -- is exactly the point of the three-shell repair: all three shells lead
      -- to the same planar flagpole witness.
      obtain ⟨z, _hzlower, _hzupper, hocc⟩ := hflagpole
      have hx : (repeats : ℤ) + 1 + 1 = (repeats : ℤ) + 2 := by omega
      rw [hx] at hocc
      have hprojectNonorigin :
          Blocks.SliceEmbedding.plane2In3.project
              ![(repeats : ℤ) + 2, 0, z] ≠ Geometry.Position.origin := by
        rw [project_vec]
        intro heq
        have h0 := congrFun heq 0
        simp [Geometry.Position.origin] at h0
        omega
      obtain ⟨witness, hwitnessSupport, hwitnessFace⟩ :=
        exists_nearRepresented_project_of_occupiedBlock hclean
          (ne_origin_of_project_ne_origin hprojectNonorigin) hocc
      rw [project_vec] at hwitnessFace
      rw [hshapeRaw] at hwitnessSupport
      exact Tile.Negative.Shape.backbones_of_flagpoleBlockWitness
        hreachable.valid hdecodedSub hwitnessSupport hwitnessFace
  exact ⟨shape, hreachable, hshapeRaw, hbackbones⟩

/-! ## 9. The decoded predecessor is a `PreFlagpole` normal form -/

/-- The arm core rolls back across the first critical source placement, and
first-event minimality rules out the flagpole and flag tail stages.  Thus the
decoded predecessor is exactly a `PreFlagpole` normal form, the target-side
hypothesis consumed by the window and elimination layers.

Two three-dimensional points deserve naming.  First, the rollback uses only
the macro-*row* separation, so it is untouched by the `z`-widening of the
region.  Second, the vacancy of the decoded flagpole cell is obtained from the
minimality of the *repaired* event: `not_before` says all three shells of the
flagpole macro-column were empty, and the decoded `z = 0` shell — the only one
the decoder samples — is one of them.  Deriving vacancy from a planar-only
event would have been the page-20 gap. -/
theorem CoveredFirstCriticalRun3.before_isPreFlagpole
    {Label : Type*} [DecidableEq Label]
    {S : System 3 Label} {scale : ℕ+} {repeats : ℕ}
    {R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue))}
    (data : CoveredFirstCriticalRun3 S scale repeats R)
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    (hmargin : 2 ≤ repeats) :
    ∃ shape : Shape, ShapeReachable shape ∧
      R.represented Blocks.SliceEmbedding.plane2In3
          data.critical.before.1 = shapeAssembly shape ∧
        shape.PreFlagpole repeats := by
  obtain ⟨afterShape, hafterReachable, hafterRaw, hafterBackbones⟩ :=
    CoveredFirstCriticalRun3.after_hasBackbones data core hmargin
  have hbeforeFinite : S.FiniteProduces S.seedState data.critical.before :=
    data.critical.leading_run.toFiniteProduces S
  have hbeforeProducible : S.Producible data.critical.before :=
    hbeforeFinite.toProduces S
  have hbeforeSupportFinite : data.critical.before.1.support.Finite :=
    hbeforeFinite.finite_support_of_seed S
  obtain ⟨beforeShape, hbeforeReachable, hbeforeRaw⟩ :=
    exists_reachableShape3_of_productionCore core data.emptyUndefined
      hbeforeProducible hbeforeSupportFinite
  have hsourceBeforeAfter :=
    (S.canAttach_oneStep data.critical.before
      data.critical.placement.position data.critical.placement.tile
      data.critical.enabled).isSubconfiguration S
  have hdecodedBeforeAfter := R.represented_mono
    Blocks.SliceEmbedding.plane2In3 hsourceBeforeAfter
  change Configuration.IsSubconfiguration
    (R.represented Blocks.SliceEmbedding.plane2In3 data.critical.before.1)
    (R.represented Blocks.SliceEmbedding.plane2In3
      data.critical.step.after.1) at hdecodedBeforeAfter
  rw [hbeforeRaw, hafterRaw] at hdecodedBeforeAfter
  have hsourceBeforeFinal := hsourceBeforeAfter.trans
    (data.critical.trailing_run.isSubconfiguration S)
  have hdecodedBeforeFinal := R.represented_mono
    Blocks.SliceEmbedding.plane2In3 hsourceBeforeFinal
  rw [hbeforeRaw, data.represented_final] at hdecodedBeforeFinal
  have hpositive : 1 ≤ repeats := by omega
  -- Upper arm: the last advertised repeat cell is decoded after the event and
  -- its canonical block is untouched by the critical placement, so it was
  -- already decoded before the event.
  have hafterTopValue :=
    Branch.topArmRepeat_at_of_hasBackbone hpositive hafterBackbones.1
  have hafterTopRole := roleAt_eq_some_of_topValue
    (shape := afterShape) hafterTopValue
  have htopUnchanged :=
    CriticalStepData3.represented_eq_before_of_child_block_ne
      data.critical.step R (point (repeats : ℤ) 3)
      data.critical.step.child_block_ne_topArm
  rw [hafterRaw, hbeforeRaw] at htopUnchanged
  have hbeforeTopMem : point (repeats : ℤ) 3 ∈
      (shapeAssembly beforeShape).support := by
    change shapeAssembly beforeShape (point (repeats : ℤ) 3) ≠ none
    rw [← htopUnchanged]
    simp [shapeAssembly, hafterTopRole]
  have hbeforeTopRole := roleAt_eq_of_shapeAssembly_subconfiguration
    hdecodedBeforeAfter hbeforeTopMem hafterTopRole
  have hbeforeTopBackbone :=
    Tile.Negative.Shape.topBackbone_of_armRepeat_at
      hdecodedBeforeFinal hbeforeTopRole
  -- Lower arm: the mirror image at macro-row `-3`.
  have hafterBottomValue :=
    Branch.bottomArmRepeat_at_of_hasBackbone hpositive hafterBackbones.2
  have hafterBottomRole := roleAt_eq_some_of_bottomValue
    (shape := afterShape) hafterBottomValue
  have hbottomUnchanged :=
    CriticalStepData3.represented_eq_before_of_child_block_ne
      data.critical.step R (point (repeats : ℤ) (-3))
      data.critical.step.child_block_ne_bottomArm
  rw [hafterRaw, hbeforeRaw] at hbottomUnchanged
  have hbeforeBottomMem : point (repeats : ℤ) (-3) ∈
      (shapeAssembly beforeShape).support := by
    change shapeAssembly beforeShape (point (repeats : ℤ) (-3)) ≠ none
    rw [← hbottomUnchanged]
    simp [shapeAssembly, hafterBottomRole]
  have hbeforeBottomRole := roleAt_eq_of_shapeAssembly_subconfiguration
    hdecodedBeforeAfter hbeforeBottomMem hafterBottomRole
  have hbeforeBottomBackbone :=
    Tile.Negative.Shape.bottomBackbone_of_armRepeat_at
      hdecodedBeforeFinal hbeforeBottomRole
  -- The decoded flagpole cell is vacant before the event.  Its canonical
  -- block is the `z = 0` shell of the flagpole macro-column, which
  -- first-event minimality of the three-shell condition (2) forbids.
  have hflagpolePhysicallyVacant : ¬Blocks.OccupiedBlock scale
      data.critical.before.1
      (Blocks.SliceEmbedding.plane2In3.embed
        (point ((repeats : ℤ) + 2) 0)) := by
    intro hoccupied
    apply data.critical.step.not_before
    refine Or.inr ⟨0, by omega, by omega, ?_⟩
    have hx : (repeats : ℤ) + 1 + 1 = (repeats : ℤ) + 2 := by omega
    rw [hx]
    simpa using hoccupied
  have hflagpoleRepresentedVacant : point ((repeats : ℤ) + 2) 0 ∉
      (shapeAssembly beforeShape).support := by
    intro hrepresented
    have hrepresented' : point ((repeats : ℤ) + 2) 0 ∈
        (R.represented Blocks.SliceEmbedding.plane2In3
          data.critical.before.1).support := by
      rw [hbeforeRaw]
      exact hrepresented
    exact hflagpolePhysicallyVacant
      (R.occupiedBlock_of_mem_represented_support
        Blocks.SliceEmbedding.plane2In3 data.critical.before.1
        data.emptyUndefined hrepresented')
  have hpreFlagpole :=
    Tile.Negative.Shape.preFlagpole_of_backbones_of_flagpole_vacant
      hbeforeReachable.valid
      ⟨hbeforeTopBackbone, hbeforeBottomBackbone⟩
      hflagpoleRepresentedVacant
  exact ⟨beforeShape, hbeforeReachable, hbeforeRaw, hpreFlagpole⟩

/-! ## 10. Selecting the run from production coverage

The three-dimensional selection is `Tile.Negative.coveredFirstCriticalRun_of_productionCore`
with two substitutions: the finiteness of the simulator prefix now comes from
`Blocks.finite_support_of_mapsCleanlyTo` through the plane (an occupied
macroblock is charged to a *planar* represented cell within one face, shadows
included), and the trigger event is the three-shell flagpole column rather than
a single macroblock.

`FirstCriticalRunData3` and `firstCriticalRunData3_of_placementRun` are the
selection machinery themselves; they already exist in
`Tile.Negative.ThreeD.Critical` and are used here, not restated. -/

/-- ProductionCore selects a finite seed-to-flagged run of the
three-dimensional simulator together with its exact first critical
transition, provided the chosen far-east event is absent from the fixed seed.

The event that is guaranteed to fire is condition (2) at the decoded shell: the
final decoded image is the equal-arm flagged assembly, whose flagpole cell is
represented, and a represented cell is backed by an occupied canonical
macroblock — which is `![repeats + 2, 0, 0]`, the `z = 0` member of the
flagpole macro-column.  Selection is nevertheless run against the full
three-shell event, so the returned `before` state is free of shadow bypasses
as well. -/
theorem coveredFirstCriticalRun3_of_productionCore
    {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue)))
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    (htemperature : S.TemperatureOne) (repeats : ℕ)
    (hseed : ¬CriticalEvent3 scale ((repeats : ℤ) + 1)
      S.glue.interactionLaw S.seed) :
    Nonempty (CoveredFirstCriticalRun3 S scale repeats R) := by
  obtain ⟨targetState, htargetFinite, htargetRaw⟩ :=
    Tile.Negative.exists_equalFlaggedState repeats
  have htargetProducible : Witness.T18.system.Producible targetState :=
    htargetFinite.toProduces Witness.T18.system
  obtain ⟨final, hfinalProducible, hrepresentedFinal⟩ :=
    core.complete targetState htargetProducible
  have htargetSupportFinite : targetState.1.support.Finite :=
    htargetFinite.finite_support_of_seed Witness.T18.system
  have hrepresentedSupportFinite :
      (R.represented Blocks.SliceEmbedding.plane2In3 final.1).support.Finite := by
    rw [hrepresentedFinal]
    exact htargetSupportFinite
  have hfinalClean := core.clean final hfinalProducible
  -- Cleanliness through the plane bounds the whole three-dimensional prefix,
  -- shadows included: this is where "no off-slice growth" is *derived*.
  have hfinalSupportFinite : final.1.support.Finite := by
    unfold Blocks.Representation.MapsCleanly at hfinalClean
    exact Blocks.finite_support_of_mapsCleanlyTo hfinalClean
      hrepresentedSupportFinite
  have hfinalFinite : S.FiniteProduces S.seedState final :=
    hfinalProducible.toFiniteProduces_of_finite_result S hfinalSupportFinite
  obtain ⟨placements, run⟩ :=
    ATAM.System.PlacementRun.exists_of_finiteProduces S hfinalFinite
  have hempty : R.EmptyUndefined :=
    R.emptyUndefined_of_finite_supports Blocks.SliceEmbedding.plane2In3
      final.1 hfinalSupportFinite hrepresentedSupportFinite
  have hflagpoleRepresented : point ((repeats : ℤ) + 2) 0 ∈
      (R.represented Blocks.SliceEmbedding.plane2In3 final.1).support := by
    rw [hrepresentedFinal, htargetRaw]
    exact Tile.Negative.flagpole_mem_equalFlaggedShape repeats
  have hflagpoleOccupied : FlagpoleColumnOccupied3 scale
      ((repeats : ℤ) + 1) final.1 := by
    refine ⟨0, by omega, by omega, ?_⟩
    have hx : (repeats : ℤ) + 1 + 1 = (repeats : ℤ) + 2 := by omega
    rw [hx]
    simpa using R.occupiedBlock_of_mem_represented_support
      Blocks.SliceEmbedding.plane2In3 final.1 hempty hflagpoleRepresented
  obtain ⟨critical, hcriticalFinal⟩ :=
    firstCriticalRunData3_of_placementRun S htemperature scale
      ((repeats : ℤ) + 1) run hseed (Or.inr hflagpoleOccupied)
  have hcriticalProducible : S.Producible critical.final := by
    rw [hcriticalFinal]
    exact hfinalProducible
  have hcriticalRepresented :
      R.represented Blocks.SliceEmbedding.plane2In3 critical.final.1 =
        shapeAssembly (equalFlaggedShape repeats) := by
    rw [hcriticalFinal]
    exact hrepresentedFinal.trans htargetRaw
  exact ⟨{
    critical := critical
    final_producible := hcriticalProducible
    represented_final := hcriticalRepresented
    emptyUndefined := hempty
  }⟩

/-- Production coverage supplies a first-critical run of the three-dimensional
simulator at an arbitrarily large arm length.  Finiteness of the simulator seed
discharges the only clearance hypothesis of
`coveredFirstCriticalRun3_of_productionCore`; no diagram-relative placement
convention, planarity, or flatness is assumed anywhere. -/
theorem exists_coveredFirstCriticalRun3_ge
    {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue)))
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    (htemperature : S.TemperatureOne) (minimum : ℕ) :
    ∃ repeats : ℕ, minimum ≤ repeats ∧
      Nonempty (CoveredFirstCriticalRun3 S scale repeats R) := by
  obtain ⟨repeats, hminimum, hseed⟩ := exists_seedCriticalClear3_ge S scale minimum
  exact ⟨repeats, hminimum,
    coveredFirstCriticalRun3_of_productionCore S scale R core htemperature
      repeats hseed⟩

end ThreeD
end Negative
end Tile
