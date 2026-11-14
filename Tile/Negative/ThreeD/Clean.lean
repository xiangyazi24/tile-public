/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.ForbiddenReplay
public import Tile.Blocks.Clean

@[expose] public section


/-!
# The z-elimination layer for a three-dimensional simulator

The paper's Theorem 1.6 lets the simulator live in `ℤ³` while the target stays
the two-dimensional temperature-two witness `Witness.T18.system`, decoded
through the canonical macroblock plane `Blocks.SliceEmbedding.plane2In3`
(`embed p = ![p 0, p 1, 0]`).  Every picture on page 20 is drawn in that plane,
so every later step of the negative argument silently reads the simulator as if
it were planar.  It is not: clean mapping permits a nonempty macroblock
anywhere within one *simulator* grid face of a represented macroblock, and a
face step along the new `z` axis leaves the plane.

## Which clean-mapping predicate this module is about

`Blocks.MapsCleanlyTo` is a **conservative typed repair** of the source's
Definition 2.1(3), not a transcription of it, and every height statement below
depends on that distinction.

The printed condition (page 11) is stated with a cross-dimensional `f` that
sets the last coordinate to `0` and is then applied to a tuple of the other
dimension; as written it is ill-typed, and on the reading where `f` is applied
literally it annihilates the third coordinate of both the block index and the
offset, so it constrains macro-height not at all.  The repository's predicate
instead measures the whole one-face allowance **before** projection, in the
simulator macrogrid — "simulator-L1 cleanliness" — which is the repair recorded
at `UNDERSTANDING.md:1117` and named in `Tile/Blocks/Clean.lean:394`.

Consequently the three facts below are **theorems of the repaired predicate,
not literal consequences of the printed formula**.  Under the printed reading
there would be nothing to eliminate and nothing that eliminates it. Later
modules use the shorthand "clean mapping (Definition 2.1(3))"; that shorthand
is licensed by this paragraph and must not be read as a claim about the printed
text.

This module supplies, once and for all, the three facts that make the planar
reading legitimate.  None of them is assumed; each is derived from
`Blocks.MapsCleanlyTo`:

1. **Height confinement.**  No macroblock at macro-height `|z| ≥ 2` is ever
   occupied.  This is the theorem that replaces the forbidden "no off-slice
   growth" hypothesis: off-slice growth is allowed by the model and is
   *eliminated* here, not legislated away.
2. **No diagonal fuzz above or below the plane.**  An occupied macroblock at
   macro-height `z = ±1` has its horizontal projection *literally represented*
   in the target — the `z = ±1` shadow of a block is legal only directly above
   or directly below represented support, never diagonally offset from it.
3. **`plane2In3` reflects the unit metric.**  Face-nearness of two embedded
   target macroblocks in `ℤ³` implies face-nearness of the originals in `ℤ²`.
   This is the property `Negative.ReflectsFaceNeighborhood`, the single
   geometric hypothesis of the already dimension-generic forbidden-block
   theorems in `Tile/Negative/ForbiddenReplay.lean`; supplying it for
   `plane2In3` is what lets those theorems fire for a 3D simulator at all.

Combining (1)–(3) gives the workhorse of the whole 3D chain: a single
clean-fuzz eliminator, valid at *every* macro-height, which reduces the
emptiness of a 3D macroblock to a purely planar distance statement about its
projection.  Later modules therefore never have to case-split on `z` again.

Nothing here mentions the T18 witness, ports, or the critical region; this
layer is about clean mapping and the slice geometry only.

**Calling convention.**  Everything below is stated for
`Blocks.MapsCleanlyTo scale plane2In3 simulator target` with the target
configuration left abstract.  A caller holding the representation-level form
`R.MapsCleanly plane2In3 simulator` — the form produced by
`Simulation.EquivalentProductions.clean` — may pass it directly: that
definition unfolds to `MapsCleanlyTo` at the represented configuration.
-/

namespace Tile
namespace Negative
namespace ThreeD

open ATAM

/-! ## 1. The slice embedding reflects the target grid metric

`ReflectsFaceNeighborhood` (`Tile/Negative/ForbiddenReplay.lean:23`) is stated
for an arbitrary `SliceEmbedding` precisely because an additive embedding need
not preserve the unit metric: an additive map may stretch, so two blocks whose
images are one simulator face apart could have been far apart in the target.
For the canonical plane it does hold, and the proof is the only place in this
file where the six oriented faces of `ℤ³` are enumerated.

Grep evidence that this is genuinely missing API rather than a duplicate:
`grep -rn "ReflectsFaceNeighborhood" Tile/` returns only the definition at
`ForbiddenReplay.lean:23`, the `sameDimension` instance at line 31, and the
four uses as a hypothesis at lines 59, 90, 120, 144.  No instance for
`plane2In3` exists anywhere in the repository. -/

/-- The canonical `z = 0` plane reflects face-neighborhoods.

Geometrically: two target macroblocks are embedded into the same horizontal
plane, so a unit simulator step joining their images can only be a `±x` or
`±y` step (a `±z` step would change the height of one image away from `0`).
Those two axes are exactly the target's own axes, so the step is witnessed
back in `ℤ²`. -/
theorem plane2In3_reflectsFaceNeighborhood :
    ReflectsFaceNeighborhood Blocks.SliceEmbedding.plane2In3 := by
  intro p q hnear
  rcases hnear with heq | hadj
  · -- Equal images: the embedding is injective, so the originals are equal.
    exact Or.inl (Blocks.SliceEmbedding.plane2In3.embed_injective heq)
  · refine Or.inr ?_
    obtain ⟨⟨axis, sign⟩, hstep⟩ := hadj
    have h0 := congrFun hstep 0
    have h1 := congrFun hstep 1
    have h2 := congrFun hstep 2
    -- The two `z`-axis cases are impossible: both heights are `0`, so a unit
    -- vertical step cannot join the images.  The four horizontal cases each
    -- transport back to the corresponding target direction.
    fin_cases axis <;> cases sign <;>
      simp [Blocks.SliceEmbedding.plane2In3, Geometry.Position.translate,
        Geometry.Direction.step, Geometry.AxisSign.coefficient]
        at h0 h1 h2 ⊢
    · exact ⟨⟨0, .negative⟩, by
        ext i
        fin_cases i <;>
          simp [Geometry.Position.translate, Geometry.Direction.step,
            Geometry.AxisSign.coefficient] <;> omega⟩
    · exact ⟨⟨0, .positive⟩, by
        ext i
        fin_cases i <;>
          simp [Geometry.Position.translate, Geometry.Direction.step,
            Geometry.AxisSign.coefficient] <;> omega⟩
    · exact ⟨⟨1, .negative⟩, by
        ext i
        fin_cases i <;>
          simp [Geometry.Position.translate, Geometry.Direction.step,
            Geometry.AxisSign.coefficient] <;> omega⟩
    · exact ⟨⟨1, .positive⟩, by
        ext i
        fin_cases i <;>
          simp [Geometry.Position.translate, Geometry.Direction.step,
            Geometry.AxisSign.coefficient] <;> omega⟩

/-! ## 2. Height confinement: `|z| ≥ 2` is eliminated, not assumed

The model genuinely permits a three-dimensional simulator to grow off the
decoded plane, so "the simulator is flat" is not available as a hypothesis and
must never be introduced as one.  What *is* available is that clean mapping
measures distance in the full simulator macrogrid before projecting: a nonempty
macroblock is either the origin block, or within one `ℤ³` face of the embedded
image of a represented target cell.  Since every embedded image has height `0`,
one face buys at most one unit of height. -/

/-- Coordinate test for the origin macroblock of the three-dimensional
macrogrid.  Used only to discharge the origin-pinned branch of clean mapping
by inspecting a single coordinate. -/
theorem eq_origin_iff (b : Geometry.Position 3) :
    b = Geometry.Position.origin ↔ b 0 = 0 ∧ b 1 = 0 ∧ b 2 = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2

/-- **Derived z-confinement.**  In a clean three-dimensional simulator read
through the canonical plane, every occupied macroblock sits at macro-height
`-1`, `0` or `1`.

This is the exact replacement for the forbidden flatness assumption.  The
origin-pinned exceptional branch of `MapsCleanlyTo` is discharged first (the
origin block has height `0`); otherwise the block is one simulator face from
the height-`0` image of a represented cell, and
`Blocks.plane2In3_not_withinOneFace_of_remote_height`
(`Tile/Blocks/Clean.lean:634`) rejects every other height outright — even when
the horizontal projection happens to land on represented support. -/
theorem occupiedBlock_height_bounds_of_mapsCleanly
    {scale : ℕ+} {SimulatorTile TargetTile : Type*}
    {simulator : Configuration (Geometry.Position 3) SimulatorTile}
    {target : Configuration (Geometry.Position 2) TargetTile}
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {b : Geometry.Position 3}
    (hoccupied : Blocks.OccupiedBlock scale simulator b) :
    -1 ≤ b 2 ∧ b 2 ≤ 1 := by
  by_cases horigin : b = Geometry.Position.origin
  · subst horigin
    simp
  · by_contra hbad
    obtain ⟨q, hq, hnear⟩ :=
      hclean.nearRepresented_of_occupiedBlock horigin hoccupied
    exact Blocks.plane2In3_not_withinOneFace_of_remote_height b q
      ⟨by omega, by omega, by omega⟩ hnear

/-- Contrapositive packaging of z-confinement: a remote macro-height is by
itself a proof of emptiness, with no reference to the target's geometry.  This
is the form later modules use to delete a whole family of blocks at once. -/
theorem not_occupiedBlock_of_remote_height
    {scale : ℕ+} {SimulatorTile TargetTile : Type*}
    {simulator : Configuration (Geometry.Position 3) SimulatorTile}
    {target : Configuration (Geometry.Position 2) TargetTile}
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {b : Geometry.Position 3} (hremote : b 2 ≤ -2 ∨ 2 ≤ b 2) :
    ¬Blocks.OccupiedBlock scale simulator b := by
  intro hoccupied
  obtain ⟨hlower, hupper⟩ :=
    occupiedBlock_height_bounds_of_mapsCleanly hclean hoccupied
  omega

/-- Physical-cell form of z-confinement: no simulator tile is ever placed in a
cell whose macroblock height is remote.  Stated on `simulator.support` because
the window and movie layers reason about cells, not blocks. -/
theorem blockHeight_bounds_of_mem_support
    {scale : ℕ+} {SimulatorTile TargetTile : Type*}
    {simulator : Configuration (Geometry.Position 3) SimulatorTile}
    {target : Configuration (Geometry.Position 2) TargetTile}
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {cell : Geometry.Position 3} (hcell : cell ∈ simulator.support) :
    -1 ≤ Blocks.blockIndex scale cell 2 ∧ Blocks.blockIndex scale cell 2 ≤ 1 := by
  refine occupiedBlock_height_bounds_of_mapsCleanly hclean
    ((Blocks.occupiedBlock_iff_exists_physical simulator
      (Blocks.blockIndex scale cell)).mpr ⟨cell, ?_, hcell⟩)
  exact (Blocks.mem_cells_iff scale (Blocks.blockIndex scale cell) cell).mpr rfl

/-! ## 3. No diagonal fuzz above or below the plane

Height confinement alone still leaves a whole slab of legal shadow blocks at
`z = ±1`, and that slab is exactly where the paper's planar picture is silent.
The fact that makes the slab tractable is that it is *thin in the horizontal
directions too*: a face step is a single unit step, so once it is spent going
up or down it cannot also move sideways.  Consequently an occupied block at
height `±1` lies directly above or directly below a represented target cell —
its horizontal projection is not merely near represented support, it *is*
represented support.  There is no diagonal fuzz off the plane. -/

/-- **No diagonal fuzz.**  The horizontal projection of an occupied macroblock
at nonzero macro-height is a represented target cell.

Geometrically: the block is the `+z` or `-z` shadow of the target cell it sits
over.  Note the conclusion is membership in `target.support`, strictly stronger
than the `WithinOneFace` fuzz allowance enjoyed by blocks on the plane. -/
theorem project_mem_support_of_occupiedBlock_offSlice
    {scale : ℕ+} {SimulatorTile TargetTile : Type*}
    {simulator : Configuration (Geometry.Position 3) SimulatorTile}
    {target : Configuration (Geometry.Position 2) TargetTile}
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {b : Geometry.Position 3} (hoff : b 2 ≠ 0)
    (hoccupied : Blocks.OccupiedBlock scale simulator b) :
    Blocks.SliceEmbedding.plane2In3.project b ∈ target.support := by
  -- A block at nonzero height cannot be the origin block, so the exceptional
  -- origin-pinned branch of clean mapping is unavailable.
  have hnonorigin : b ≠ Geometry.Position.origin := by
    intro heq
    exact hoff (((eq_origin_iff b).mp heq).2.2)
  obtain ⟨q, hq, hnear⟩ :=
    hclean.nearRepresented_of_occupiedBlock hnonorigin hoccupied
  have hoffSlice : ¬Blocks.SliceEmbedding.plane2In3.OnSlice b := by
    rw [Blocks.SliceEmbedding.plane2In3_onSlice_iff]
    exact hoff
  -- The single face step is spent on the vertical displacement, so the
  -- horizontal coordinates of the block and of its represented witness agree.
  obtain ⟨hx, hy, -⟩ :=
    Blocks.plane2In3_withinOneFace_offSlice b q hnear hoffSlice
  have hproject : Blocks.SliceEmbedding.plane2In3.project b = q := by
    ext i
    fin_cases i
    · simpa using hx
    · simpa using hy
  rw [hproject]
  exact hq

/-- Explicit coordinate form of the shadow rule: an occupied off-plane block is
one unit above or below a represented cell with the *same* horizontal
coordinates.  Later modules use this to turn a claim about a `z = ±1` block
into a claim about a target cell. -/
theorem occupiedBlock_offSlice_coords
    {scale : ℕ+} {SimulatorTile TargetTile : Type*}
    {simulator : Configuration (Geometry.Position 3) SimulatorTile}
    {target : Configuration (Geometry.Position 2) TargetTile}
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {b : Geometry.Position 3} (hoff : b 2 ≠ 0)
    (hoccupied : Blocks.OccupiedBlock scale simulator b) :
    ∃ q, q ∈ target.support ∧ b 0 = q 0 ∧ b 1 = q 1 ∧ (b 2 = -1 ∨ b 2 = 1) := by
  refine ⟨Blocks.SliceEmbedding.plane2In3.project b,
    project_mem_support_of_occupiedBlock_offSlice hclean hoff hoccupied,
    by simp, by simp, ?_⟩
  obtain ⟨hlower, hupper⟩ :=
    occupiedBlock_height_bounds_of_mapsCleanly hclean hoccupied
  omega

/-- **Structure of a clean three-dimensional macroblock support.**  The whole
content of clean mapping through `plane2In3`, packaged as a trichotomy on the
macro-height, and the statement that later modules should quote when they need
to know "what can possibly be here".

* the exceptional origin block of Definition 2.1(3); or
* an on-plane block, whose projection is within one *target* face of
  represented support (the ordinary planar fuzz allowance); or
* an off-plane shadow at height exactly `±1`, whose projection is represented.

No fourth case exists: heights `|z| ≥ 2` are eliminated by §2 and diagonal
off-plane fuzz is eliminated by the shadow rule above. -/
theorem occupiedBlock_trichotomy_of_mapsCleanly
    {scale : ℕ+} {SimulatorTile TargetTile : Type*}
    {simulator : Configuration (Geometry.Position 3) SimulatorTile}
    {target : Configuration (Geometry.Position 2) TargetTile}
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {b : Geometry.Position 3}
    (hoccupied : Blocks.OccupiedBlock scale simulator b) :
    b = Geometry.Position.origin ∨
      (b 2 = 0 ∧ ∃ q, q ∈ target.support ∧
        Blocks.WithinOneFace (Blocks.SliceEmbedding.plane2In3.project b) q) ∨
      ((b 2 = -1 ∨ b 2 = 1) ∧
        Blocks.SliceEmbedding.plane2In3.project b ∈ target.support) := by
  by_cases horigin : b = Geometry.Position.origin
  · exact Or.inl horigin
  by_cases hz : b 2 = 0
  · -- On the plane the block *is* the embedded image of its projection, so the
    -- clean witness transports back through the metric-reflection property.
    refine Or.inr (Or.inl ⟨hz, ?_⟩)
    obtain ⟨q, hq, hnear⟩ :=
      hclean.nearRepresented_of_occupiedBlock horigin hoccupied
    have hslice : Blocks.SliceEmbedding.plane2In3.embed
        (Blocks.SliceEmbedding.plane2In3.project b) = b :=
      (Blocks.SliceEmbedding.plane2In3_onSlice_iff b).mpr hz
    rw [← hslice] at hnear
    exact ⟨q, hq, plane2In3_reflectsFaceNeighborhood _ _ hnear⟩
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · obtain ⟨hlower, hupper⟩ :=
        occupiedBlock_height_bounds_of_mapsCleanly hclean hoccupied
      omega
    · exact project_mem_support_of_occupiedBlock_offSlice hclean hz hoccupied

/-! ## 4. The unified clean-fuzz eliminator

Facts 1–3 combine into a single elimination rule which is the reason this
module exists: to show a three-dimensional macroblock empty one only has to
exhibit a *planar* distance fact about its projection.  All three height
regimes are discharged here once and for all — `z = 0` by metric reflection,
`z = ±1` by the shadow rule, `|z| ≥ 2` by height confinement — so no later
module ever repeats the case split on `z`.

The 2D chain's eliminator
`Blocks.MapsCleanlyTo.not_occupiedBlock_of_forall_not_withinOneFace`
(`Tile/Blocks/Clean.lean:464`) demands the distance hypothesis in the
*simulator* grid, which for a 3D simulator would force the caller to supply a
separate argument for every height.  The version below demands it only in the
target grid. -/

/-- The projection of the origin macroblock is the origin macroblock.  A
bookkeeping lemma for transporting the origin exception of Definition 2.1(3)
between the two grids. -/
@[simp]
theorem project_origin :
    Blocks.SliceEmbedding.plane2In3.project
        (Geometry.Position.origin : Geometry.Position 3) =
      (Geometry.Position.origin : Geometry.Position 2) := by
  ext i
  fin_cases i <;> simp

/-- **The 3D clean-fuzz eliminator.**  A non-origin simulator macroblock whose
horizontal projection is farther than one *target* face from every represented
cell is empty, whatever its macro-height.

This is the drawing-free replacement for every "the shaded block must be
empty" step of the page-20 argument, and it is stated so that the caller
supplies only planar geometry. -/
theorem not_occupiedBlock_of_forall_project_not_withinOneFace
    {scale : ℕ+} {SimulatorTile TargetTile : Type*}
    {simulator : Configuration (Geometry.Position 3) SimulatorTile}
    {target : Configuration (Geometry.Position 2) TargetTile}
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {b : Geometry.Position 3} (hnonorigin : b ≠ Geometry.Position.origin)
    (hfar : ∀ q, q ∈ target.support →
      ¬Blocks.WithinOneFace (Blocks.SliceEmbedding.plane2In3.project b) q) :
    ¬Blocks.OccupiedBlock scale simulator b := by
  intro hoccupied
  rcases occupiedBlock_trichotomy_of_mapsCleanly hclean hoccupied with
    horigin | ⟨-, q, hq, hnear⟩ | ⟨-, hmem⟩
  · exact hnonorigin horigin
  · exact hfar q hq hnear
  · exact hfar _ hmem (Blocks.WithinOneFace.refl _)

/-- **Whole-column emptiness.**  If a planar macroblock address is far from all
represented support, then *every* simulator macroblock over that address is
empty — the decoded `z = 0` block and both of its `z = ±1` shadows alike.

This is the form the Figure-7 replay endpoint needs.  A theorem forbidding only
the embedded `z = 0` block is insufficient in three dimensions: the shadows are
legal clean fuzz whenever the underlying target cell is represented, and a
replay endpoint may sit in one of them. -/
theorem not_occupiedBlock_of_project_eq_of_forall_not_withinOneFace
    {scale : ℕ+} {SimulatorTile TargetTile : Type*}
    {simulator : Configuration (Geometry.Position 3) SimulatorTile}
    {target : Configuration (Geometry.Position 2) TargetTile}
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {c : Geometry.Position 2} (hnonorigin : c ≠ Geometry.Position.origin)
    (hfar : ∀ q, q ∈ target.support → ¬Blocks.WithinOneFace c q)
    {b : Geometry.Position 3}
    (hproject : Blocks.SliceEmbedding.plane2In3.project b = c) :
    ¬Blocks.OccupiedBlock scale simulator b := by
  refine not_occupiedBlock_of_forall_project_not_withinOneFace hclean ?_ ?_
  · intro heq
    apply hnonorigin
    rw [← hproject, heq, project_origin]
  · rw [hproject]
    exact hfar

end ThreeD
end Negative
end Tile
