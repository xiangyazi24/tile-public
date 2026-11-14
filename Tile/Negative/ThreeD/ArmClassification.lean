/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.ArmClassification
public import Tile.Negative.ThreeD.DoubleWindowBase
public import Tile.Negative.ThreeD.ProductionCore
public import Tile.Negative.ThreeD.Replay

@[expose] public section


/-!
# Exact arm classification for a three-dimensional simulator

This module is the three-dimensional counterpart of
`Tile/Negative/ArmClassification.lean`.  The target of the negative argument is
still the planar temperature-two witness `Witness.T18.system`; only the
*simulator* lives in `ℤ³` and is decoded through
`Blocks.SliceEmbedding.plane2In3`, whose macroblock embedding is
`q ↦ ![q 0, q 1, 0]`.

## What is imported rather than restated

The whole of §1 of the two-dimensional file — `Branch.hasBackbone_of_*`,
`Branch.*ArmRepeat_not_at_succ_of_hasBackbone`, the six `Shape.roleAt_*`
packagings, `Shape.{top,bottom}Backbone_of_roleAt_armRepeat_of_succ_ne` and
`roleAt_eq_of_shapeAssembly_eq` — is *pure target-side reasoning*: it mentions
only `Witness.T18.Shape`, `Branch` and `Geometry.Position 2`, with no
simulator, representation or window in sight.  The target does not change when
the simulator gains an axis, so those declarations are imported from
`Tile.Negative.ArmClassification` and used verbatim.  Likewise
`ArmRowsUnchanged3.represented_eq` already exists in `ThreeD/Replay.lean` and is
used, not duplicated.

## What genuinely has to be rebuilt

Everything that mentions the simulator lattice.

1. **Shore lemmas for the three-dimensional corner base.**  `southeastBase3`
   is deliberately blind to the macro-height (see the design discussion in
   `ThreeD/DoubleWindowBase.lean`), so the two shore facts are the planar ones
   with a third, inert, coordinate: a macroblock in a nonnegative macro-row is
   entirely on the retained shore, and a macroblock strictly south of row zero
   and weakly east of the cut is entirely on the translated shore.  Crucially
   both are macro-**row** statements; neither reads `blockIndex scale p 2`.

2. **Margins of the three-dimensional prefix geometry.**  `Figure4PrefixGeometry3`
   carries the same three cut inequalities as its planar ancestor, so the four
   margin lemmas are the same `omega` computations.

3. **Block contents of a three-dimensional raw hybrid.**  `Movies.hybridRaw` is
   dimension-generic, but the extraction laws of the planar file are hardwired
   to `RawAssembly 2`.  They are restated here for the three-dimensional
   macrogrid, with the splice displacement `Blocks.scaleVector scale ![δ,0,0]`
   — purely horizontal, hence moving neither the macro-row nor the
   macro-height, so all three shells of every block travel together.

4. **The two arm lanes.**  The decoder samples only the `z = 0` block over a
   target address, so the arm-lane laws are stated at
   `plane2In3.embed (point x (±3))`.  That is not a flatness assumption: the
   *invariant* `ArmRowsUnchanged3` quantifies over every macro-height (see
   `ThreeD/Replay.lean`), and it is the decoder, not the argument, that
   collapses the height at the very last step.

## Two mathematical warnings carried over from the planar development

*Exactness never comes from occupancy.*  An arm repeat tile at column `n` is
consistent with every backbone of length `≥ n`.  The upper bound is supplied by
the *absence* of a repeat tile at column `n + 1`, and every classification
below pairs the two observations.

*The hybrid is not a subconfiguration of the equal-arm target.*  Its two arms
have different lengths, so at macroblock `(short + 1, -3)` it shows a lower
finger turn where the equal-arm target shows a lower arm repeat.  The
`ProductionCore` route through `Shape.topBackbone_of_armRepeat_at` is therefore
unavailable, and is not used: the arm lengths of the hybrid come from the
hybrid's *own* macroblock contents, and `ArmRowsUnchanged3` is used only to
carry them from the hybrid to the replay endpoint.

No statement in this file assumes planarity, `z`-flatness, absence of off-slice
growth, or a macro-height hypothesis of any kind.
-/

namespace Tile
namespace Negative
namespace ThreeD

open ATAM
open Witness.T18

/-! ## 1. Which shore a three-dimensional macro-row lies on

The Figure-5 window is the southeast slab `southeastBase3` patched inside two
finite six-block towers, and both towers live in macroblock row zero.  Away
from row zero the window is therefore literally the slab, and the slab is
decided by two inequalities on `x` and `y` alone.

The upper arm lane sits north of the horizontal cut, so it is entirely
retained; the lower arm lane east of the vertical cut is entirely translated.
That asymmetry — not a drawing — is what shortens one arm and leaves the other
alone, and it is unaffected by the new axis because `southeastBase3` never
reads it. -/

/-- Every cell of a macroblock in a nonnegative macro-row is weakly north of
the horizontal cut, so the southeast slab is `false` on the whole block,
including on its `z = ±1` shells.

This is `Negative.southeastBase_eq_false_of_blockRow_nonneg` for the
three-dimensional slab; the planar statement is hardwired to
`Geometry.Position 2` and cannot be instantiated here. -/
theorem southeastBase3_eq_false_of_blockRow_nonneg (scale : ℕ+) (xCut : ℤ)
    {p : Geometry.Position 3}
    (hrow : 0 ≤ Blocks.blockIndex scale p 1) :
    southeastBase3 xCut 0 p = false := by
  have hbounds := Blocks.coordinate_bounds_of_blockIndex_eq scale p 1
    (Blocks.blockIndex scale p 1) rfl
  have hscale := Blocks.scaleInt_pos scale
  have hproduct : 0 ≤ Blocks.scaleInt scale * Blocks.blockIndex scale p 1 :=
    mul_nonneg hscale.le hrow
  have hnorth : ¬p 1 < 0 := by
    have := hbounds.1
    omega
  simp [southeastBase3, hnorth]

/-- Every cell of a macroblock strictly south of macro-row zero and weakly east
of macro-column `cut` lies in the southeast slab, so the slab is `true` on the
whole block, again at all three shells. -/
theorem southeastBase3_eq_true_of_block (scale : ℕ+) {cut : ℤ}
    {p : Geometry.Position 3}
    (hrow : Blocks.blockIndex scale p 1 < 0)
    (hcolumn : cut ≤ Blocks.blockIndex scale p 0) :
    southeastBase3 (Blocks.scaleInt scale * cut) 0 p = true := by
  have hrowBounds := Blocks.coordinate_bounds_of_blockIndex_eq scale p 1
    (Blocks.blockIndex scale p 1) rfl
  have hcolumnBounds := Blocks.coordinate_bounds_of_blockIndex_eq scale p 0
    (Blocks.blockIndex scale p 0) rfl
  have hscale := Blocks.scaleInt_pos scale
  have hsouthProduct :
      Blocks.scaleInt scale * (Blocks.blockIndex scale p 1 + 1) ≤ 0 := by
    have hle : Blocks.blockIndex scale p 1 + 1 ≤ 0 := by omega
    simpa using mul_nonpos_of_nonneg_of_nonpos hscale.le hle
  have hsouth : p 1 < 0 := lt_of_lt_of_le hrowBounds.2 hsouthProduct
  have heastProduct : Blocks.scaleInt scale * cut ≤
      Blocks.scaleInt scale * Blocks.blockIndex scale p 0 :=
    Int.mul_le_mul_of_nonneg_left hcolumn (Blocks.scaleInt_pos scale).le
  have heast : Blocks.scaleInt scale * cut ≤ p 0 :=
    heastProduct.trans hcolumnBounds.1
  simp [southeastBase3, hsouth, heast]

/-! ### The single window property the arm lanes depend on

Both arm lanes live far from macro-row zero, and macro-row zero is the only row
the Figure-5 patch touches (`figure4WindowDescriptor3_eq_base_of_blockRow_ne_zero`:
the six-block repair enlarges the patch in `z`, never in `y`).  The arm-lane
laws below are therefore stated for *any* window that agrees with the southeast
slab away from macro-row zero, rather than for one hardwired descriptor.  This
is not extra generality for its own sake: it records exactly which feature of
the double window the classification consumes, and keeps the classification
independent of how the sampled descriptor is finally assembled. -/

/-- A window is *patched in macro-row zero only* when it coincides with the
southeast slab at every cell whose macroblock lies outside macro-row zero.

The condition is a macro-ROW condition and must never be replaced by a
macro-height condition: the six-block critical region spans all three
macro-heights on purpose, so the analogous statement about
`Blocks.blockIndex scale p 2` is false at `z = ±1`. -/
def PatchedInBlockRowZero3 (scale : ℕ+) (cut : ℤ)
    (window : Geometry.Window 3) : Prop :=
  ∀ p : Geometry.Position 3, Blocks.blockIndex scale p 1 ≠ 0 →
    window p = southeastBase3 (Blocks.scaleInt scale * cut) 0 p

/-- The exact three-dimensional Figure-5 descriptor is patched in macro-row
zero only.  This is the hook by which a concrete double window meets the
classification below. -/
theorem figure4WindowDescriptor3_patchedInBlockRowZero3
    (scale : ℕ+) (cut column delta : ℤ)
    (color : Geometry.Position 3 → Bool) :
    PatchedInBlockRowZero3 scale cut
      (figure4WindowDescriptor3 scale cut column delta color).toWindow :=
  fun _p hrow =>
    figure4WindowDescriptor3_eq_base_of_blockRow_ne_zero scale cut column delta
      color hrow

/-- North of the horizontal cut such a window is `false` at every cell of every
macroblock: the whole upper arm lane, and every one of its shells, is on the
retained shore of the splice. -/
theorem PatchedInBlockRowZero3.eq_false_of_blockRow_pos
    {scale : ℕ+} {cut : ℤ} {window : Geometry.Window 3}
    (hwindow : PatchedInBlockRowZero3 scale cut window)
    {p : Geometry.Position 3} (hrow : 0 < Blocks.blockIndex scale p 1) :
    window p = false := by
  rw [hwindow p (by omega)]
  exact southeastBase3_eq_false_of_blockRow_nonneg scale _ (by omega)

/-- South of the horizontal cut and east of the vertical cut such a window is
`true` at every cell of every macroblock: the lower arm lane east of the cut,
and every one of its shells, is on the translated shore. -/
theorem PatchedInBlockRowZero3.eq_true_of_blockRow_neg
    {scale : ℕ+} {cut : ℤ} {window : Geometry.Window 3}
    (hwindow : PatchedInBlockRowZero3 scale cut window)
    {p : Geometry.Position 3} (hrow : Blocks.blockIndex scale p 1 < 0)
    (hcolumn : cut ≤ Blocks.blockIndex scale p 0) :
    window p = true := by
  rw [hwindow p (by omega)]
  exact southeastBase3_eq_true_of_block scale hrow hcolumn

/-! ## 2. Margins of the three-dimensional prefix geometry

`Figure4PrefixGeometry3` carries the same three cut inequalities as its planar
ancestor (`3 ≤ cut`, `cut + delta ≤ repeats - 2`, `3 ≤ delta`), and the four
margin facts the classification needs are `omega` consequences of them.  No
geometric content is added here; the lemmas exist so that later proofs quote a
name instead of re-deriving an arithmetic inequality. -/

namespace Figure4PrefixGeometry3

section Margins

variable {PortState : Type*} {scale : ℕ+} {repeats short : ℕ}
  {cut delta : ℤ} {law : Model.InteractionLaw PortState}
  {assembly : ATAM.RawAssembly 3 PortState} {shape : Shape}

/-- The untouched arm is nonempty.  The cut margins already force
`repeats ≥ 8`; only positivity is needed downstream, where it is the hypothesis
of `Shape.roleAt_topArmRepeat_of_hasBackbone`. -/
theorem one_le_repeats
    (context :
      Figure4PrefixGeometry3 scale repeats cut delta law assembly shape) :
    1 ≤ repeats := by
  have hwest := context.cut_west
  have heast := context.cut_east
  have hgap := context.gap
  omega

/-- The shortened arm is at least two macroblocks long, which is the launcher
margin required by the unequal-arm envelope lemmas of Figure 7. -/
theorem two_le_short
    (context :
      Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) : 2 ≤ short := by
  have hwest := context.cut_west
  have heast := context.cut_east
  have hgap := context.gap
  omega

/-- The two arms differ by at least three macroblocks, the separation the
unequal-arm envelope lemmas require. -/
theorem short_add_three_le_repeats
    (context :
      Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    short + 3 ≤ repeats := by
  have hgap := context.gap
  omega

/-- The shortened arm ends east of the vertical cut, so its last two
macroblocks — and all six of their shells — are on the translated shore of the
splice. -/
theorem cut_le_short
    (context :
      Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    cut ≤ (short : ℤ) := by
  have heast := context.cut_east
  omega

end Margins

end Figure4PrefixGeometry3

/-! ## 3. Macroblock contents of a three-dimensional spliced hybrid

`Movies.hybridRaw window translation left right` keeps `left` wherever the
window is `false` and the translated `right` wherever it is `true`; the
definition is already dimension-generic.  What is *not* generic is the
extraction layer of `Tile/Negative/ArmClassification.lean`, whose statements are
hardwired to `RawAssembly 2` and `Geometry.Window 2`.  Those three laws are
rebuilt here for the three-dimensional macrogrid.

The decoder only ever sees whole macroblocks, so what matters is not the shore
of a single cell but the shore of a whole block — in three dimensions, of a
whole `scale × scale × scale` cube.  The splice displacement is
`Blocks.scaleVector scale ![δ, 0, 0]`: purely horizontal, so it moves neither
the macro-row nor the macro-height and every shell of a block travels with it.
Nothing below is specific to Figure 5; the window is an arbitrary parameter. -/

/-- Two three-dimensional assemblies agreeing on every physical cell of one
macroblock have equal extracted contents there.  This is the only bridge from
cell-level equality to the finite content that a representation decodes.

`Negative.extract_eq_of_agree_on_block` is the same statement at dimension two
and cannot be instantiated here; `ThreeD/Replay.lean` carries a file-private
copy for its own use.  The version below is public and stated for an arbitrary
payload, since the splice uses it for raw tiles. -/
theorem extract_eq_of_agree_on_block3 {payload : Type*} (scale : ℕ+)
    {first second : Configuration (Geometry.Position 3) payload}
    (q : Geometry.Position 3)
    (hagree : ∀ p, Blocks.blockIndex scale p = q → first p = second p) :
    Blocks.extract scale first q = Blocks.extract scale second q := by
  funext r
  exact hagree (Blocks.cellOf scale q r) (Blocks.blockIndex_cellOf scale q r)

/-- A three-dimensional macroblock lying entirely on the retained shore keeps
the left source's content verbatim — all `scale³` of its cells, shells
included. -/
theorem extract_hybridRaw3_of_window_false {Label : Type*} (scale : ℕ+)
    (window : Geometry.Window 3) (translation : Geometry.Position 3)
    (left right : RawAssembly 3 (GluePort Label)) (q : Geometry.Position 3)
    (hshore : ∀ p, Blocks.blockIndex scale p = q → window p = false) :
    Blocks.extract scale (Movies.hybridRaw window translation left right) q =
      Blocks.extract scale left q := by
  apply extract_eq_of_agree_on_block3
  intro p hp
  exact Movies.hybridRaw_of_false window translation left right (hshore p hp)

/-- A three-dimensional macroblock lying entirely on the translated shore shows
the right source's content read exactly `k` macroblocks away.  The displacement
is scale-aligned, so it acts on block addresses by the same integer vector `k`;
this is the precise sense in which the splice *moves* material by whole
macroblocks, and in three dimensions by whole three-shell towers when `k` is
horizontal. -/
theorem extract_hybridRaw3_of_window_true {Label : Type*} (scale : ℕ+)
    (window : Geometry.Window 3) (k : Geometry.Position 3)
    (left right : RawAssembly 3 (GluePort Label)) (q : Geometry.Position 3)
    (hshore : ∀ p, Blocks.blockIndex scale p = q → window p = true) :
    Blocks.extract scale
        (Movies.hybridRaw window (Blocks.scaleVector scale k) left right) q =
      Blocks.extract scale right (Geometry.Position.translate k q) := by
  funext r
  rw [Blocks.extract_apply, Blocks.extract_apply,
    Movies.hybridRaw_of_true _ _ _ _
      (hshore (Blocks.cellOf scale q r) (Blocks.blockIndex_cellOf scale q r)),
    Blocks.cellOf_translate_block]
  have hpoint : Geometry.Position.translate (-Blocks.scaleVector scale k)
      (Geometry.Position.translate (Blocks.scaleVector scale k)
        (Blocks.cellOf scale q r)) = Blocks.cellOf scale q r := by
    ext i
    simp [Geometry.Position.translate]
  calc
    right.translate (-Blocks.scaleVector scale k) (Blocks.cellOf scale q r)
        = right.translate (-Blocks.scaleVector scale k)
            (Geometry.Position.translate (-Blocks.scaleVector scale k)
              (Geometry.Position.translate (Blocks.scaleVector scale k)
                (Blocks.cellOf scale q r))) := by rw [hpoint]
    _ = right (Geometry.Position.translate (Blocks.scaleVector scale k)
            (Blocks.cellOf scale q r)) :=
        Configuration.translate_apply _ right _

/-- Decoded form of `extract_hybridRaw3_of_window_false`: on the retained shore
the hybrid and the left source represent the same target tile.  The block
sampled by the decoder is `plane2In3.embed q`, the `z = 0` member of the
column over `q`; the shore hypothesis is nevertheless about *all* of its
physical cells. -/
theorem represented_hybridRaw3_of_window_false {Label : Type*} {scale : ℕ+}
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label)) (TileType 2 (GluePort Glue)))
    (window : Geometry.Window 3) (translation : Geometry.Position 3)
    (left right : RawAssembly 3 (GluePort Label)) (q : Geometry.Position 2)
    (hshore : ∀ p, Blocks.blockIndex scale p =
      Blocks.SliceEmbedding.plane2In3.embed q → window p = false) :
    R.represented Blocks.SliceEmbedding.plane2In3
        (Movies.hybridRaw window translation left right) q =
      R.represented Blocks.SliceEmbedding.plane2In3 left q :=
  congrArg R.decode
    (extract_hybridRaw3_of_window_false scale window translation left right _
      hshore)

/-- Decoded form of `extract_hybridRaw3_of_window_true`: on the translated shore
the hybrid represents at the target address `q` whatever the right source
represents at the target address obtained by moving the *embedded* block by
`k`. -/
theorem represented_hybridRaw3_of_window_true {Label : Type*} {scale : ℕ+}
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label)) (TileType 2 (GluePort Glue)))
    (window : Geometry.Window 3) (k : Geometry.Position 3)
    (left right : RawAssembly 3 (GluePort Label)) (q : Geometry.Position 2)
    (hshore : ∀ p, Blocks.blockIndex scale p =
      Blocks.SliceEmbedding.plane2In3.embed q → window p = true) :
    R.represented Blocks.SliceEmbedding.plane2In3
        (Movies.hybridRaw window (Blocks.scaleVector scale k) left right) q =
      R.decode (Blocks.extract scale right
        (Geometry.Position.translate k
          (Blocks.SliceEmbedding.plane2In3.embed q))) :=
  congrArg R.decode
    (extract_hybridRaw3_of_window_true scale window k left right _ hshore)

/-- The horizontal splice displacement moves an embedded target macroblock to
the embedded image of the displaced target macroblock.

This is the one coordinate identity that the three-dimensional splice needs:
`![δ, 0, 0]` and `plane2In3.embed` commute, because the embedding pins `z = 0`
and the displacement leaves `z` alone.  Without it the translated shore of the
hybrid would land on a block address that the decoder never samples. -/
theorem translate_embed_horizontal (delta x y : ℤ) :
    Geometry.Position.translate (![delta, 0, 0] : Geometry.Position 3)
        (Blocks.SliceEmbedding.plane2In3.embed (point x y)) =
      Blocks.SliceEmbedding.plane2In3.embed (point (x + delta) y) := by
  funext i
  fin_cases i <;>
    simp [Geometry.Position.translate, Blocks.SliceEmbedding.plane2In3]
  omega

/-! ### The two arm lanes

At a macroblock of the upper arm lane the hybrid decodes exactly as its left
source did; at a macroblock of the lower arm lane east of the cut the hybrid
decodes as its right source did `delta` macroblocks further east.  Both are
consequences of §1 and §3 and of nothing else.

Neither statement restricts the macro-height, and neither can: the shore
hypotheses quantify over every physical cell of the sampled block, and the
sampled block is the `z = 0` member of the column only because that is what
`Blocks.Representation.represented` reads. -/

/-- **The splice never touches the upper arm lane.**  Every macroblock of
target row `3` decodes in the hybrid exactly as it does in the left source. -/
theorem represented_hybridRaw3_topRow {Label : Type*} {scale : ℕ+} {cut : ℤ}
    {window : Geometry.Window 3}
    (hwindow : PatchedInBlockRowZero3 scale cut window)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label)) (TileType 2 (GluePort Glue)))
    (delta : ℤ) (left right : RawAssembly 3 (GluePort Label)) (x : ℤ) :
    R.represented Blocks.SliceEmbedding.plane2In3
        (Movies.hybridRaw window
          (Blocks.scaleVector scale ![delta, 0, 0]) left right)
        (point x 3) =
      R.represented Blocks.SliceEmbedding.plane2In3 left (point x 3) := by
  refine represented_hybridRaw3_of_window_false R _ _ left right _ ?_
  intro p hp
  refine hwindow.eq_false_of_blockRow_pos ?_
  rw [hp]
  simp [Blocks.SliceEmbedding.plane2In3]

/-- **East of the vertical cut the splice slides the lower arm lane west by
`delta` macroblocks.**  The hybrid's target macroblock `(x, -3)` decodes as the
right source's target macroblock `(x + delta, -3)`.

This is the asymmetry that shortens exactly one of the two arms: the upper lane
is retained verbatim by the previous lemma, while the lower lane is read
`delta` macroblocks further east. -/
theorem represented_hybridRaw3_bottomRow {Label : Type*} {scale : ℕ+}
    {cut : ℤ} {window : Geometry.Window 3}
    (hwindow : PatchedInBlockRowZero3 scale cut window)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label)) (TileType 2 (GluePort Glue)))
    (delta : ℤ) (left right : RawAssembly 3 (GluePort Label)) {x : ℤ}
    (hcut : cut ≤ x) :
    R.represented Blocks.SliceEmbedding.plane2In3
        (Movies.hybridRaw window
          (Blocks.scaleVector scale ![delta, 0, 0]) left right)
        (point x (-3)) =
      R.represented Blocks.SliceEmbedding.plane2In3 right
        (point (x + delta) (-3)) := by
  have hshore : ∀ p : Geometry.Position 3,
      Blocks.blockIndex scale p =
          Blocks.SliceEmbedding.plane2In3.embed (point x (-3)) →
        window p = true := by
    intro p hp
    refine hwindow.eq_true_of_blockRow_neg ?_ ?_
    · rw [hp]; simp [Blocks.SliceEmbedding.plane2In3]
    · rw [hp]; simpa [Blocks.SliceEmbedding.plane2In3] using hcut
  rw [represented_hybridRaw3_of_window_true R window ![delta, 0, 0] left right
    _ hshore, translate_embed_horizontal delta x (-3)]
  rfl

/-! ## 4. The two arms of the spliced three-dimensional prefix

Combining §1–§3 with the arm-row transfer lemma of `ThreeD/Replay.lean` turns a
pre-flagpole decoded prefix into an *exact* classification of the decoded
replay endpoint. -/

section Classification

variable {Label : Type*} {scale : ℕ+} {repeats short : ℕ} {cut delta : ℤ}
  {law : Model.InteractionLaw (GluePort Label)}
  {before hybrid finish : RawAssembly 3 (GluePort Label)}
  {shape target : Shape}
  {window : Geometry.Window 3}
  {R : Blocks.Representation 3 2 scale
    (TileType 3 (GluePort Label)) (TileType 2 (GluePort Glue))}

/-- **Exact arm classification after the three-dimensional splice and replay.**

The hypotheses are: the pre-critical three-dimensional prefix `before` decodes
to a pre-flagpole normal form `shape` whose two backbones are both `repeats`;
`hybrid` is the raw double-window splice of that prefix with itself at the
horizontal displacement `delta`; the replay from `hybrid` to `finish` leaves
both arm macro-rows untouched **at every macro-height**; and `finish` decodes
to `target`.

The conclusion is that `target` has upper backbone exactly `repeats` and lower
backbone exactly `short`, where `short + delta = repeats`.

*Upper arm.*  Its lane is entirely on the retained shore of the window (§1), so
the splice copies it verbatim (§3) and the replay does not touch it
(`ArmRowsUnchanged3.represented_eq`).

*Lower arm.*  Its lane east of the cut is entirely on the translated shore, so
the hybrid reads target column `x` off target column `x + delta` of the prefix.
The last lower repeat tile, at column `repeats`, therefore reappears at column
`short`, and the *absence* of a lower repeat tile at column `repeats + 1`
reappears as absence at column `short + 1`.

Exactness of each length uses that second, negative, observation: occupancy of
column `short` alone is consistent with every longer lower arm and could never
determine the length.  And no step compares the hybrid with the equal-arm
target — the hybrid's arms are unequal, so it is provably not a
subconfiguration of that target.

Finally, nothing here restricts the simulator to the decoded plane.  The
macro-height is absent from every hypothesis: the window property is a
macro-row property, the arm-row invariant quantifies over all heights, and the
height collapses only inside `Blocks.Representation.represented`, which samples
`plane2In3.embed q` by definition. -/
theorem armBackbones_of_hybridReplay3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law before shape)
    (hwindow : PatchedInBlockRowZero3 scale cut window)
    (hbefore : R.represented Blocks.SliceEmbedding.plane2In3 before =
      shapeAssembly shape)
    (hhybrid : hybrid = Movies.hybridRaw window
      (Blocks.scaleVector scale ![delta, 0, 0]) before before)
    (hrows : ArmRowsUnchanged3 scale hybrid finish)
    (hfinish : R.represented Blocks.SliceEmbedding.plane2In3 finish =
      shapeAssembly target)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    target.top.HasBackbone repeats ∧ target.bottom.HasBackbone short := by
  have hbackbones := context.preFlagpole
  have hpositive : 1 ≤ repeats := context.one_le_repeats
  have hcutShort : cut ≤ (short : ℤ) := context.cut_le_short hshort
  -- Upper lane: retained shore, then arm-row transfer.
  have htopRow : ∀ x : ℤ,
      roleAt target (point x 3) = roleAt shape (point x 3) := by
    intro x
    refine Tile.Negative.roleAt_eq_of_shapeAssembly_eq ?_
    calc shapeAssembly target (point x 3)
        = R.represented Blocks.SliceEmbedding.plane2In3 finish
            (point x 3) := (congrFun hfinish _).symm
      _ = R.represented Blocks.SliceEmbedding.plane2In3 hybrid
            (point x 3) := hrows.represented_eq R (Or.inl (by simp))
      _ = R.represented Blocks.SliceEmbedding.plane2In3 before
            (point x 3) := by
            rw [hhybrid]
            exact represented_hybridRaw3_topRow hwindow R delta before before x
      _ = shapeAssembly shape (point x 3) := congrFun hbefore _
  -- Lower lane east of the cut: translated shore, then arm-row transfer.
  have hbottomRow : ∀ x : ℤ, cut ≤ x →
      roleAt target (point x (-3)) =
        roleAt shape (point (x + delta) (-3)) := by
    intro x hx
    refine Tile.Negative.roleAt_eq_of_shapeAssembly_eq ?_
    calc shapeAssembly target (point x (-3))
        = R.represented Blocks.SliceEmbedding.plane2In3 finish
            (point x (-3)) := (congrFun hfinish _).symm
      _ = R.represented Blocks.SliceEmbedding.plane2In3 hybrid
            (point x (-3)) := hrows.represented_eq R (Or.inr (by simp))
      _ = R.represented Blocks.SliceEmbedding.plane2In3 before
            (point (x + delta) (-3)) := by
            rw [hhybrid]
            exact represented_hybridRaw3_bottomRow hwindow R delta before
              before hx
      _ = shapeAssembly shape (point (x + delta) (-3)) := congrFun hbefore _
  constructor
  · refine Tile.Negative.Shape.topBackbone_of_roleAt_armRepeat_of_succ_ne ?_ ?_
    · rw [htopRow (repeats : ℤ)]
      exact Tile.Negative.Shape.roleAt_topArmRepeat_of_hasBackbone hpositive
        hbackbones.1
    · rw [htopRow ((repeats : ℤ) + 1)]
      exact Tile.Negative.Shape.roleAt_succ_ne_topArmRepeat_of_hasBackbone
        hbackbones.1
  · refine Tile.Negative.Shape.bottomBackbone_of_roleAt_armRepeat_of_succ_ne
      ?_ ?_
    · rw [hbottomRow (short : ℤ) hcutShort,
        show (short : ℤ) + delta = (repeats : ℤ) from hshort]
      exact Tile.Negative.Shape.roleAt_bottomArmRepeat_of_hasBackbone hpositive
        hbackbones.2.1
    · rw [hbottomRow ((short : ℤ) + 1) (by omega),
        show (short : ℤ) + 1 + delta = (repeats : ℤ) + 1 by omega]
      exact Tile.Negative.Shape.roleAt_succ_ne_bottomArmRepeat_of_hasBackbone
        hbackbones.2.1

/-- Classification in the form the three-dimensional Figure-7 endpoint of
`ThreeD/Replay.lean` consumes.  Once the two backbones are known to differ,
validity of the target normal form forbids any cooperative tail, which is
exactly `Shape.NoTailBackbones`.

`Shape.NoTailBackbones` is the hypothesis of
`ThreeD.not_occupiedBlock_figureSevenExit_of_mapsCleanly`, so this is the
statement that ties the arm classification to the whole-column endpoint that
covers the `z = ±1` shadows. -/
theorem noTailBackbones_of_hybridReplay3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law before shape)
    (hwindow : PatchedInBlockRowZero3 scale cut window)
    (hbefore : R.represented Blocks.SliceEmbedding.plane2In3 before =
      shapeAssembly shape)
    (hhybrid : hybrid = Movies.hybridRaw window
      (Blocks.scaleVector scale ![delta, 0, 0]) before before)
    (hrows : ArmRowsUnchanged3 scale hybrid finish)
    (hfinish : R.represented Blocks.SliceEmbedding.plane2In3 finish =
      shapeAssembly target)
    (hvalid : target.Valid)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    target.NoTailBackbones repeats short := by
  have hbackbones := armBackbones_of_hybridReplay3 context hwindow hbefore
    hhybrid hrows hfinish hshort
  have hgap : short + 3 ≤ repeats := context.short_add_three_le_repeats hshort
  exact Shape.noTailBackbones_of_valid hvalid hbackbones.1 hbackbones.2
    (by omega)

end Classification

/-! ## 5. The interface consumed by the three-dimensional negative capstone

Production soundness turns the replay endpoint into *some* reachable target
normal form; §4 then says exactly which one, up to the finite finger stages.
The two results below are the single statement a three-dimensional capstone
needs: a reachable — hence valid — target shape with a long upper arm, a short
lower arm, and no cooperative tail.

`Simulation.ProductionCore` is deliberately the only simulation premise: no
terminality, decoder-observability or step-simulation clause is used, which is
what makes the eventual refutation stronger than a refutation of full
simulation. -/

section Interface

variable {Label : Type*} [DecidableEq Label] {S : System 3 Label} {scale : ℕ+}
  {repeats short : ℕ} {cut delta : ℤ} {shape : Shape}
  {window : Geometry.Window 3} {before hybrid finish : S.State}
  {R : Blocks.Representation 3 2 scale
    (TileType 3 (GluePort Label)) (TileType 2 (GluePort Glue))}

/-- **Reachable unequal-arm target of the three-dimensional replay endpoint.**

From production-core soundness applied to the finite producible endpoint
`finish`, together with the pre-flagpole decoding of the three-dimensional
prefix, the raw-hybrid equation, and arm-row preservation across the replay, we
recover a reachable target normal form whose upper backbone is exactly
`repeats`, whose lower backbone is exactly `short`, and whose cooperative tail
is absent.

The arm lengths are *derived*, not assumed: the only length hypotheses are the
pre-critical ones stored in `context.preFlagpole`, and the post-splice values
come from the block-content laws of `Movies.hybridRaw` in §3.  Exactness comes
from the next-column non-repeat witness supplied by the imported target-side
lemmas of `Tile/Negative/ArmClassification.lean`, so no step infers a length
from mere occupancy.

Three-dimensionally, note what is *not* assumed.  The simulator prefix may grow
off the decoded plane; `context.clean` is stated at
`Blocks.SliceEmbedding.plane2In3`, so every macro-height that occurs is derived
from cleanliness rather than excluded by hypothesis, and `hrows` is the
height-free arm-row invariant of `ThreeD/Replay.lean`. -/
theorem exists_unequalArmTarget_of_productionCore3
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    (hempty : R.EmptyUndefined)
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (hwindow : PatchedInBlockRowZero3 scale cut window)
    (hbefore : R.represented Blocks.SliceEmbedding.plane2In3 before.1 =
      shapeAssembly shape)
    (hhybrid : hybrid.1 = Movies.hybridRaw window
      (Blocks.scaleVector scale ![delta, 0, 0]) before.1 before.1)
    (hrows : ArmRowsUnchanged3 scale hybrid.1 finish.1)
    (hproducible : S.Producible finish)
    (hfinite : finish.1.support.Finite)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    ∃ target : Shape, ShapeReachable target ∧
      R.represented Blocks.SliceEmbedding.plane2In3 finish.1 =
          shapeAssembly target ∧
        target.top.HasBackbone repeats ∧
          target.bottom.HasBackbone short ∧
            target.NoTailBackbones repeats short := by
  rcases exists_reachableShape3_of_productionCore core hempty hproducible
      hfinite with ⟨target, hreachable, hfinish⟩
  have hbackbones := armBackbones_of_hybridReplay3 context hwindow hbefore
    hhybrid hrows hfinish hshort
  exact ⟨target, hreachable, hfinish, hbackbones.1, hbackbones.2,
    noTailBackbones_of_hybridReplay3 context hwindow hbefore hhybrid hrows
      hfinish hreachable.valid hshort⟩

/-- Run-shaped restatement of `exists_unequalArmTarget_of_productionCore3`.

A three-dimensional splice followed by a replay hands back exactly a
seed-to-hybrid production and a hybrid-to-finish production; concatenating them
makes the endpoint producible with finite support, which are the two remaining
hypotheses of the previous theorem.  Finiteness of the endpoint support is a
statement about the whole of `ℤ³`, shadows included, and it is obtained from
the run rather than assumed.  No new mathematical content is added here. -/
theorem exists_unequalArmTarget_of_spliceReplay3
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    (hempty : R.EmptyUndefined)
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (hwindow : PatchedInBlockRowZero3 scale cut window)
    (hbefore : R.represented Blocks.SliceEmbedding.plane2In3 before.1 =
      shapeAssembly shape)
    (hsplice : S.FiniteProduces S.seedState hybrid)
    (hhybrid : hybrid.1 = Movies.hybridRaw window
      (Blocks.scaleVector scale ![delta, 0, 0]) before.1 before.1)
    (hreplay : S.FiniteProduces hybrid finish)
    (hrows : ArmRowsUnchanged3 scale hybrid.1 finish.1)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    ∃ target : Shape, ShapeReachable target ∧
      R.represented Blocks.SliceEmbedding.plane2In3 finish.1 =
          shapeAssembly target ∧
        target.top.HasBackbone repeats ∧
          target.bottom.HasBackbone short ∧
            target.NoTailBackbones repeats short := by
  have hrun : S.FiniteProduces S.seedState finish :=
    Relation.ReflTransGen.trans hsplice hreplay
  exact exists_unequalArmTarget_of_productionCore3 core hempty context hwindow
    hbefore hhybrid hrows (hrun.toProduces S) (hrun.finite_support_of_seed S)
    hshort

/-- The two Figure-7 margins in the exact form the three-dimensional endpoint
theorems require, read off the prefix geometry.

`ThreeD.not_occupiedBlock_figureSevenExit_of_mapsCleanly` and its production-level
wrappers take `2 ≤ bottom` and `bottom + 3 ≤ top`; here `top = repeats` and
`bottom = short`, and both bounds are already consequences of the cut
inequalities.  Packaging them saves the capstone from re-deriving the same
arithmetic at each of the three forbidden families — the two Figure-7 arm exits
and the separate condition-(2) tail exit. -/
theorem figureSevenMargins3
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    2 ≤ short ∧ short + 3 ≤ repeats :=
  ⟨context.two_le_short hshort, context.short_add_three_le_repeats hshort⟩

end Interface

end ThreeD
end Negative
end Tile
