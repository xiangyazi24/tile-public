/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.PathReplay
public import Tile.Negative.ProductionCore

@[expose] public section


/-!
# Exact arm classification after the double-window splice

This module replaces the picture in Figure 7 of the source by a chain of
coordinate theorems.  The picture asserts that the spliced hybrid still shows a
*long* upper arm of length `repeats` and a *shortened* lower arm of length
`short`, and that replaying the critical tile does not disturb either arm.  Each
of those three claims is proved here from the target normal form, from the
Euclidean macroblock partition, and from the definition of the hybrid, never
from occupancy of a drawn cell.

One route is deliberately *not* taken.  `ProductionCore` already classifies arm
lengths inside a prefix of the equal-arm flagged target, using subconfiguration
inclusion (`Shape.topBackbone_of_armRepeat_at`).  That route is unavailable
here, and not by accident: the whole point of the splice is that the hybrid's
two arms have *different* lengths, so the hybrid is not a subconfiguration of
the equal-arm target: at macroblock `(short + 1, -3)` the hybrid shows a
lower finger turn while the equal-arm target shows a lower arm repeat.  The
exactness of the two lengths is therefore obtained from the hybrid's own block
contents plus the next-column test of §1.

The file has five layers.

1. **Exact backbone length from two adjacent cells.**  A `Branch` whose arm
   repeat tile is visible at column `n` has backbone length *at least* `n`;
   occupancy alone can never bound it from above, because a longer arm also
   occupies column `n`.  The upper bound comes from a second, negative,
   observation: the cell one column further east is *not* an arm repeat.  The
   two observations together pin the branch to `HasBackbone n`.

2. **Block contents of a raw hybrid.**  `Movies.hybridRaw` keeps the `false`
   shore of its left source and the translated `true` shore of its right
   source.  Whenever a whole macroblock lies on one shore, its extracted
   content — hence its decoded target tile — is literally the corresponding
   content of one source, possibly read at a displaced macroblock.  For the
   Figure-5 southeast window the upper arm row lies entirely on the `false`
   shore and the lower arm row east of the cut lies entirely on the `true`
   shore, which is exactly the asymmetry that shortens one arm and not the
   other.

3. **Transfer along `ArmRowsUnchanged`.**  Two assemblies agreeing on every
   physical cell of the two arm macro-rows have the same extracted content, and
   therefore the same decoded target tile, at every macroblock of those rows.

4. **Exact classification.**  Combining the three layers turns a pre-flagpole
   decoded prefix into an exact classification of the decoded replay endpoint:
   its upper branch has backbone `repeats` and its lower branch has backbone
   `short`, with `short + delta = repeats`.

5. **The capstone interface.**  Production soundness supplies a reachable
   target normal form for the endpoint; §4 pins its two arms, and validity
   then forbids any cooperative tail, giving `Shape.NoTailBackbones`.

Nothing in this file assumes the conclusion: the classification hypotheses are
the *pre-critical* arm lengths together with geometric facts about the window,
and the exactness of the *post-splice* lengths is derived.
-/

namespace Tile
namespace Negative

open ATAM
open Witness.T18

/-! ## 1. Exact backbone length from a repeat cell and a non-repeat successor

An arm repeat tile at column `n` is evidence that the backbone reaches at least
`n`, and nothing more: the very same cell is occupied by every longer arm.  The
missing upper bound is supplied by the *next* column.  These two lemmas are the
reusable form of that observation; they are statements about the T18 coordinate
normal form only, with no simulator, representation, or window in sight. -/

/-- A branch of backbone length `n` carries no upper arm repeat tile at column
`n + 1`.  This is the negative half of the classification: the frontier column
of a chosen backbone holds a finger turn or nothing at all, never another
repeat. -/
theorem Branch.topArmRepeat_not_at_succ_of_hasBackbone
    {branch : Branch} {n : ℕ} (hbackbone : branch.HasBackbone n) :
    topValue branch (point ((n : ℤ) + 1) 3) ≠ some .topArmRepeat := by
  intro hvalue
  rcases topArmRepeat_support hvalue with
    ⟨actual, hstage, _hrow, _hpositive, hle⟩
  have hactual : actual = n := by
    rcases hstage with rfl | rfl | rfl | rfl <;>
      simpa [Branch.HasBackbone] using hbackbone
  subst actual
  simp at hle

/-- Lower-track counterpart of `topArmRepeat_not_at_succ_of_hasBackbone`. -/
theorem Branch.bottomArmRepeat_not_at_succ_of_hasBackbone
    {branch : Branch} {n : ℕ} (hbackbone : branch.HasBackbone n) :
    bottomValue branch (point ((n : ℤ) + 1) (-3)) ≠
      some .bottomArmRepeat := by
  intro hvalue
  rcases bottomArmRepeat_support hvalue with
    ⟨actual, hstage, _hrow, _hpositive, hle⟩
  have hactual : actual = n := by
    rcases hstage with rfl | rfl | rfl | rfl <;>
      simpa [Branch.HasBackbone] using hbackbone
  subst actual
  simp at hle

/-- **Exact upper backbone from two adjacent arm cells.**  An upper arm repeat
tile at column `n`, together with the absence of an upper arm repeat tile at
column `n + 1`, forces the branch to have chosen backbone length exactly `n`.

The first hypothesis alone is strictly weaker: a branch with backbone `n + 5`
also shows a repeat tile at column `n`.  The second hypothesis is what closes
the gap, and it is a genuine non-occupancy observation rather than an occupancy
one. -/
theorem Branch.hasBackbone_of_topArmRepeat_of_succ_ne
    {branch : Branch} {n : ℕ}
    (hpresent : topValue branch (point (n : ℤ) 3) = some .topArmRepeat)
    (hsucc : topValue branch (point ((n : ℤ) + 1) 3) ≠ some .topArmRepeat) :
    branch.HasBackbone n := by
  rcases topArmRepeat_support hpresent with
    ⟨actual, hstage, _hrow, hpositive, hle⟩
  have hpositive' : (1 : ℤ) ≤ (n : ℤ) := by simpa using hpositive
  have hle' : (n : ℤ) ≤ (actual : ℤ) := by simpa using hle
  have hnotLong : ¬n < actual := by
    intro hlong
    apply hsucc
    have hnextPositive : (1 : ℤ) ≤ (n : ℤ) + 1 := by omega
    have hnextLe : (n : ℤ) + 1 ≤ (actual : ℤ) := by exact_mod_cast hlong
    have hnextNe : (n : ℤ) + 1 ≠ 0 := by omega
    have hnextArm : topArmValue actual (point ((n : ℤ) + 1) 3) =
        some .topArmRepeat := by
      simp [topArmValue, hnextPositive, hnextLe, hnextNe]
    have hnotTurn :
        point ((n : ℤ) + 1) 3 ≠ point ((actual : ℤ) + 1) 3 := by
      intro heq
      have hx := congrFun heq 0
      simp at hx
      omega
    rcases hstage with hstage | hstage | hstage | hstage
    all_goals rw [hstage]
    all_goals simp [topValue, hnextArm, hnotTurn]
  have hactual : actual = n := by omega
  subst actual
  rcases hstage with hstage | hstage | hstage | hstage <;>
    rw [hstage] <;> simp [Branch.HasBackbone]

/-- Lower-track counterpart of `hasBackbone_of_topArmRepeat_of_succ_ne`. -/
theorem Branch.hasBackbone_of_bottomArmRepeat_of_succ_ne
    {branch : Branch} {n : ℕ}
    (hpresent : bottomValue branch (point (n : ℤ) (-3)) =
      some .bottomArmRepeat)
    (hsucc : bottomValue branch (point ((n : ℤ) + 1) (-3)) ≠
      some .bottomArmRepeat) :
    branch.HasBackbone n := by
  rcases bottomArmRepeat_support hpresent with
    ⟨actual, hstage, _hrow, hpositive, hle⟩
  have hpositive' : (1 : ℤ) ≤ (n : ℤ) := by simpa using hpositive
  have hle' : (n : ℤ) ≤ (actual : ℤ) := by simpa using hle
  have hnotLong : ¬n < actual := by
    intro hlong
    apply hsucc
    have hnextPositive : (1 : ℤ) ≤ (n : ℤ) + 1 := by omega
    have hnextLe : (n : ℤ) + 1 ≤ (actual : ℤ) := by exact_mod_cast hlong
    have hnextNe : (n : ℤ) + 1 ≠ 0 := by omega
    have hnextArm : bottomArmValue actual (point ((n : ℤ) + 1) (-3)) =
        some .bottomArmRepeat := by
      simp [bottomArmValue, hnextPositive, hnextLe, hnextNe]
    have hnotTurn : point ((n : ℤ) + 1) (-3) ≠
        point ((actual : ℤ) + 1) (-3) := by
      intro heq
      have hx := congrFun heq 0
      simp at hx
      omega
    rcases hstage with hstage | hstage | hstage | hstage
    all_goals rw [hstage]
    all_goals simp [bottomValue, hnextArm, hnotTurn]
  have hactual : actual = n := by omega
  subst actual
  rcases hstage with hstage | hstage | hstage | hstage <;>
    rw [hstage] <;> simp [Branch.HasBackbone]

/-! ### Shape-level form of the classification

The negative proof observes cells of a whole `Shape`, not of a bare branch, and
it observes them through the role map `roleAt`.  Because the four tracks of a
shape have disjoint supports, reading an upper-track role off `roleAt` is the
same as reading it off `topValue`; the four lemmas below package that
translation once. -/

/-- A shape whose upper backbone has positive length `n` displays an upper arm
repeat tile at column `n`. -/
theorem Shape.roleAt_topArmRepeat_of_hasBackbone {shape : Shape} {n : ℕ}
    (hpositive : 1 ≤ n) (hbackbone : shape.top.HasBackbone n) :
    roleAt shape (point (n : ℤ) 3) = some .topArmRepeat :=
  roleAt_eq_some_of_topValue
    (Tile.Negative.Branch.topArmRepeat_at_of_hasBackbone hpositive hbackbone)

/-- The same shape displays no upper arm repeat tile one column further east. -/
theorem Shape.roleAt_succ_ne_topArmRepeat_of_hasBackbone {shape : Shape}
    {n : ℕ} (hbackbone : shape.top.HasBackbone n) :
    roleAt shape (point ((n : ℤ) + 1) 3) ≠ some .topArmRepeat := by
  intro hrole
  exact Tile.Negative.Branch.topArmRepeat_not_at_succ_of_hasBackbone hbackbone
    (topValue_eq_some_of_roleAt rfl hrole)

/-- Lower-track counterpart of `roleAt_topArmRepeat_of_hasBackbone`. -/
theorem Shape.roleAt_bottomArmRepeat_of_hasBackbone {shape : Shape} {n : ℕ}
    (hpositive : 1 ≤ n) (hbackbone : shape.bottom.HasBackbone n) :
    roleAt shape (point (n : ℤ) (-3)) = some .bottomArmRepeat :=
  roleAt_eq_some_of_bottomValue
    (Tile.Negative.Branch.bottomArmRepeat_at_of_hasBackbone hpositive hbackbone)

/-- Lower-track counterpart of
`roleAt_succ_ne_topArmRepeat_of_hasBackbone`. -/
theorem Shape.roleAt_succ_ne_bottomArmRepeat_of_hasBackbone {shape : Shape}
    {n : ℕ} (hbackbone : shape.bottom.HasBackbone n) :
    roleAt shape (point ((n : ℤ) + 1) (-3)) ≠ some .bottomArmRepeat := by
  intro hrole
  exact Tile.Negative.Branch.bottomArmRepeat_not_at_succ_of_hasBackbone
    hbackbone (bottomValue_eq_some_of_roleAt rfl hrole)

/-- **Exact upper backbone of a shape** from an arm repeat tile at column `n`
and its absence at column `n + 1`. -/
theorem Shape.topBackbone_of_roleAt_armRepeat_of_succ_ne {shape : Shape}
    {n : ℕ} (hpresent : roleAt shape (point (n : ℤ) 3) = some .topArmRepeat)
    (hsucc : roleAt shape (point ((n : ℤ) + 1) 3) ≠ some .topArmRepeat) :
    shape.top.HasBackbone n := by
  refine Branch.hasBackbone_of_topArmRepeat_of_succ_ne
    (topValue_eq_some_of_roleAt rfl hpresent) ?_
  intro hvalue
  exact hsucc (roleAt_eq_some_of_topValue hvalue)

/-- **Exact lower backbone of a shape**, the mirror statement. -/
theorem Shape.bottomBackbone_of_roleAt_armRepeat_of_succ_ne {shape : Shape}
    {n : ℕ}
    (hpresent : roleAt shape (point (n : ℤ) (-3)) = some .bottomArmRepeat)
    (hsucc : roleAt shape (point ((n : ℤ) + 1) (-3)) ≠
      some .bottomArmRepeat) :
    shape.bottom.HasBackbone n := by
  refine Branch.hasBackbone_of_bottomArmRepeat_of_succ_ne
    (bottomValue_eq_some_of_roleAt rfl hpresent) ?_
  intro hvalue
  exact hsucc (roleAt_eq_some_of_bottomValue hvalue)

/-- Two normal forms whose raw assemblies carry the same value at a pair of
coordinates already agree there at the level of roles.  The eighteen-row tile
table is injective, so a raw tile record determines its role name; this is what
lets the coordinate observations above be transported across an equality of
decoded assemblies, including across the horizontal displacement introduced by
the splice. -/
theorem roleAt_eq_of_shapeAssembly_eq {first second : Shape}
    {q q' : Geometry.Position 2}
    (heq : shapeAssembly first q = shapeAssembly second q') :
    roleAt first q = roleAt second q' := by
  have hmap : (roleAt first q).map tile = (roleAt second q').map tile := heq
  cases hfirst : roleAt first q with
  | none =>
      cases hsecond : roleAt second q' with
      | none => rfl
      | some role =>
          rw [hfirst, hsecond] at hmap
          simp at hmap
  | some roleFirst =>
      cases hsecond : roleAt second q' with
      | none =>
          rw [hfirst, hsecond] at hmap
          simp at hmap
      | some roleSecond =>
          rw [hfirst, hsecond] at hmap
          simp only [Option.map_some, Option.some.injEq] at hmap
          rw [tile_injective hmap]

/-! ## 2. Macroblock contents of a spliced hybrid

`Movies.hybridRaw window translation left right` keeps `left` wherever the
window is `false` and the translated `right` wherever it is `true`.  The
decoder only ever sees whole macroblocks, so what matters is not the shore of a
single cell but the shore of a whole block.  The two lemmas below are the exact
block-level update laws, and they are stated for an arbitrary window: nothing
about Figure 5 is used yet. -/

/-- Two assemblies agreeing on every physical cell of one macroblock have equal
extracted contents there.  This is the only bridge from cell-level equality to
the finite content that a representation decodes. -/
theorem extract_eq_of_agree_on_block {Label : Type*} (scale : ℕ+)
    {first second : RawAssembly 2 (GluePort Label)}
    (q : Geometry.Position 2)
    (hagree : ∀ p, Blocks.blockIndex scale p = q → first p = second p) :
    Blocks.extract scale first q = Blocks.extract scale second q := by
  funext r
  exact hagree (Blocks.cellOf scale q r) (Blocks.blockIndex_cellOf scale q r)

/-- A macroblock lying entirely on the retained shore keeps the left source's
content verbatim. -/
theorem extract_hybridRaw_of_window_false {Label : Type*} (scale : ℕ+)
    (window : Geometry.Window 2) (translation : Geometry.Position 2)
    (left right : RawAssembly 2 (GluePort Label)) (q : Geometry.Position 2)
    (hshore : ∀ p, Blocks.blockIndex scale p = q → window p = false) :
    Blocks.extract scale (Movies.hybridRaw window translation left right) q =
      Blocks.extract scale left q := by
  apply extract_eq_of_agree_on_block
  intro p hp
  exact Movies.hybridRaw_of_false window translation left right (hshore p hp)

/-- A macroblock lying entirely on the translated shore shows the right
source's content read exactly `k` macroblocks away.  The displacement is
scale-aligned, so it acts on block indices by the same integer vector `k`; this
is the precise sense in which the splice *moves* material by whole blocks. -/
theorem extract_hybridRaw_of_window_true {Label : Type*} (scale : ℕ+)
    (window : Geometry.Window 2) (k : Geometry.Position 2)
    (left right : RawAssembly 2 (GluePort Label)) (q : Geometry.Position 2)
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

/-- Decoded form of `extract_hybridRaw_of_window_false`: on the retained shore
the hybrid and the left source represent the same target tile. -/
theorem represented_hybridRaw_of_window_false {Label : Type*} {scale : ℕ+}
    (R : Blocks.Representation 2 2 scale
      (TileType 2 (GluePort Label)) (TileType 2 (GluePort Glue)))
    (window : Geometry.Window 2) (translation : Geometry.Position 2)
    (left right : RawAssembly 2 (GluePort Label)) (q : Geometry.Position 2)
    (hshore : ∀ p, Blocks.blockIndex scale p = q → window p = false) :
    R.represented (Blocks.SliceEmbedding.sameDimension 2)
        (Movies.hybridRaw window translation left right) q =
      R.represented (Blocks.SliceEmbedding.sameDimension 2) left q :=
  congrArg R.decode
    (extract_hybridRaw_of_window_false scale window translation left right q
      hshore)

/-- Decoded form of `extract_hybridRaw_of_window_true`: on the translated shore
the hybrid represents at `q` whatever the right source represents at
`q + k`. -/
theorem represented_hybridRaw_of_window_true {Label : Type*} {scale : ℕ+}
    (R : Blocks.Representation 2 2 scale
      (TileType 2 (GluePort Label)) (TileType 2 (GluePort Glue)))
    (window : Geometry.Window 2) (k : Geometry.Position 2)
    (left right : RawAssembly 2 (GluePort Label)) (q : Geometry.Position 2)
    (hshore : ∀ p, Blocks.blockIndex scale p = q → window p = true) :
    R.represented (Blocks.SliceEmbedding.sameDimension 2)
        (Movies.hybridRaw window (Blocks.scaleVector scale k) left right) q =
      R.represented (Blocks.SliceEmbedding.sameDimension 2) right
        (Geometry.Position.translate k q) :=
  congrArg R.decode
    (extract_hybridRaw_of_window_true scale window k left right q hshore)

/-! ### Which shore an arm macro-row lies on

The Figure-5 window is a southeast quadrant patched inside two finite critical
boxes, and both boxes live in macroblock row zero.  Away from row zero the
window is therefore literally the quadrant, and the quadrant is decided by two
inequalities.  The upper arm row is north of the horizontal cut, so it is
entirely retained; the lower arm row east of the vertical cut is entirely
translated.  That asymmetry — not a drawing — is what shortens one arm and
leaves the other alone. -/

/-- Every cell of a macroblock in a nonnegative row is weakly north of the
horizontal cut, so the southeast quadrant is `false` on the whole block. -/
theorem southeastBase_eq_false_of_blockRow_nonneg (scale : ℕ+) (xCut : ℤ)
    {p : Geometry.Position 2}
    (hrow : 0 ≤ Blocks.blockIndex scale p 1) :
    southeastBase xCut 0 p = false := by
  have hbounds := Blocks.coordinate_bounds_of_blockIndex_eq scale p 1
    (Blocks.blockIndex scale p 1) rfl
  have hscale := Blocks.scaleInt_pos scale
  have hproduct : 0 ≤ Blocks.scaleInt scale * Blocks.blockIndex scale p 1 :=
    mul_nonneg hscale.le hrow
  have hnorth : ¬p 1 < 0 := by
    have := hbounds.1
    omega
  simp [southeastBase, hnorth]

/-- Every cell of a macroblock strictly south of row zero and weakly east of
column `cut` lies in the southeast quadrant, so the quadrant is `true` on the
whole block. -/
theorem southeastBase_eq_true_of_block (scale : ℕ+) {cut : ℤ}
    {p : Geometry.Position 2}
    (hrow : Blocks.blockIndex scale p 1 < 0)
    (hcolumn : cut ≤ Blocks.blockIndex scale p 0) :
    southeastBase (Blocks.scaleInt scale * cut) 0 p = true := by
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
    Int.mul_le_mul_of_nonneg_left hcolumn hscale.le
  have heast : Blocks.scaleInt scale * cut ≤ p 0 :=
    heastProduct.trans hcolumnBounds.1
  simp [southeastBase, hsouth, heast]

namespace Figure4PrefixGeometry

variable {PortState : Type*} {scale : ℕ+} {repeats : ℕ}
  {cut delta : ℤ} {law : Model.InteractionLaw PortState}
  {assembly : ATAM.RawAssembly 2 PortState} {shape : Shape}

/-- The first Figure-5 descriptor is `false` at every cell of every macroblock
strictly north of row zero.  In particular the whole upper arm lane is on the
retained shore of the splice. -/
theorem firstDescriptor_eq_false_of_blockRow_pos
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    {p : Geometry.Position 2} (hrow : 0 < Blocks.blockIndex scale p 1) :
    context.firstDescriptor.toWindow p = false := by
  rw [context.firstDescriptor_offRow (by omega)]
  exact southeastBase_eq_false_of_blockRow_nonneg scale _ (by omega)

/-- The first Figure-5 descriptor is `true` at every cell of every macroblock
strictly south of row zero and weakly east of the cut.  In particular the whole
lower arm lane east of the cut is on the translated shore. -/
theorem firstDescriptor_eq_true_of_blockRow_neg
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    {p : Geometry.Position 2} (hrow : Blocks.blockIndex scale p 1 < 0)
    (hcolumn : cut ≤ Blocks.blockIndex scale p 0) :
    context.firstDescriptor.toWindow p = true := by
  rw [context.firstDescriptor_offRow (by omega)]
  exact southeastBase_eq_true_of_block scale hrow hcolumn

end Figure4PrefixGeometry

/-! ## 3. Transfer along `ArmRowsUnchanged`

`ArmRowsUnchanged scale before after` says the two assemblies agree at every
physical cell whose macroblock lies in row `3` or row `-3`.  Since every cell of
a macroblock has that macroblock as its index, the hypothesis is exactly
agreement of whole blocks in those rows, hence agreement of decoded target
tiles there. -/

/-- Arm-row agreement of physical assemblies gives arm-row agreement of decoded
target tiles.  This is the step that lets the replay of the critical tile and
of the copied prefix be ignored when classifying the two arms. -/
theorem ArmRowsUnchanged.represented_eq {Label : Type*} {scale : ℕ+}
    {before after : RawAssembly 2 (GluePort Label)}
    (harm : ArmRowsUnchanged scale before after)
    (R : Blocks.Representation 2 2 scale
      (TileType 2 (GluePort Label)) (TileType 2 (GluePort Glue)))
    {q : Geometry.Position 2} (hrow : q 1 = 3 ∨ q 1 = -3) :
    R.represented (Blocks.SliceEmbedding.sameDimension 2) after q =
      R.represented (Blocks.SliceEmbedding.sameDimension 2) before q := by
  refine congrArg R.decode (extract_eq_of_agree_on_block scale q ?_)
  intro p hp
  refine harm p ?_
  rcases hrow with hrow | hrow
  · exact Or.inl (by rw [hp]; exact hrow)
  · exact Or.inr (by rw [hp]; exact hrow)

/-! ## 4. The two arms of the spliced prefix

Combining §2 and §3: at a macroblock of the upper arm lane the hybrid decodes
exactly as the prefix did, while at a macroblock of the lower arm lane east of
the cut the hybrid decodes as the prefix did `delta` macroblocks further
east. -/

namespace Figure4PrefixGeometry

section Representation

variable {Label : Type*} {scale : ℕ+} {repeats : ℕ} {cut delta : ℤ}
  {law : Model.InteractionLaw (GluePort Label)}
  {prefixAssembly : RawAssembly 2 (GluePort Label)} {shape : Shape}

/-- The splice never touches the upper arm lane: every macroblock of row `3`
decodes in the hybrid exactly as it does in the left source. -/
theorem represented_hybridRaw_topRow
    (context : Figure4PrefixGeometry scale repeats cut delta law
      prefixAssembly shape)
    (R : Blocks.Representation 2 2 scale
      (TileType 2 (GluePort Label)) (TileType 2 (GluePort Glue)))
    (left right : RawAssembly 2 (GluePort Label)) (x : ℤ) :
    R.represented (Blocks.SliceEmbedding.sameDimension 2)
        (Movies.hybridRaw context.firstDescriptor.toWindow
          (Blocks.scaleVector scale (point delta 0)) left right)
        (point x 3) =
      R.represented (Blocks.SliceEmbedding.sameDimension 2) left
        (point x 3) := by
  refine represented_hybridRaw_of_window_false R _ _ left right _ ?_
  intro p hp
  refine context.firstDescriptor_eq_false_of_blockRow_pos ?_
  rw [hp]
  simp

/-- East of the vertical cut the splice slides the lower arm lane west by
`delta` macroblocks: the hybrid's macroblock `(x, -3)` decodes as the right
source's macroblock `(x + delta, -3)`. -/
theorem represented_hybridRaw_bottomRow
    (context : Figure4PrefixGeometry scale repeats cut delta law
      prefixAssembly shape)
    (R : Blocks.Representation 2 2 scale
      (TileType 2 (GluePort Label)) (TileType 2 (GluePort Glue)))
    (left right : RawAssembly 2 (GluePort Label)) {x : ℤ} (hcut : cut ≤ x) :
    R.represented (Blocks.SliceEmbedding.sameDimension 2)
        (Movies.hybridRaw context.firstDescriptor.toWindow
          (Blocks.scaleVector scale (point delta 0)) left right)
        (point x (-3)) =
      R.represented (Blocks.SliceEmbedding.sameDimension 2) right
        (point (x + delta) (-3)) := by
  have hshore : ∀ p : Geometry.Position 2,
      Blocks.blockIndex scale p = point x (-3) →
        context.firstDescriptor.toWindow p = true := by
    intro p hp
    refine context.firstDescriptor_eq_true_of_blockRow_neg ?_ ?_
    · rw [hp]; simp
    · rw [hp]; simpa using hcut
  rw [represented_hybridRaw_of_window_true R _ (point delta 0) left right _
    hshore]
  congr 1
  rw [translate_point, point_eq_point]
  omega

end Representation

section Margins

variable {PortState : Type*} {scale : ℕ+} {repeats short : ℕ}
  {cut delta : ℤ} {law : Model.InteractionLaw PortState}
  {assembly : ATAM.RawAssembly 2 PortState} {shape : Shape}

/-- The untouched arm is nonempty.  The cut margins of Figure 5 already force
`repeats ≥ 8`; only positivity is needed downstream. -/
theorem one_le_repeats
    (context :
      Figure4PrefixGeometry scale repeats cut delta law assembly shape) :
    1 ≤ repeats := by
  have hwest := context.cut_west
  have heast := context.cut_east
  have hgap := context.gap
  omega

/-- The shortened arm is at least two macroblocks long, which is the launcher
margin that `unequalArmEnvelope_far_from_upperExitFamily` requires. -/
theorem two_le_short
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) : 2 ≤ short := by
  have hwest := context.cut_west
  have heast := context.cut_east
  have hgap := context.gap
  omega

/-- The two arms differ by at least three macroblocks, which is the separation
that the unequal-arm envelope lemmas require. -/
theorem short_add_three_le_repeats
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    short + 3 ≤ repeats := by
  have hgap := context.gap
  omega

/-- The shortened arm ends east of the vertical cut, so its last two
macroblocks are on the translated shore of the splice. -/
theorem cut_le_short
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    cut ≤ (short : ℤ) := by
  have heast := context.cut_east
  omega

end Margins

end Figure4PrefixGeometry

section Classification

variable {Label : Type*} {scale : ℕ+} {repeats short : ℕ} {cut delta : ℤ}
  {law : Model.InteractionLaw (GluePort Label)}
  {before hybrid finish : RawAssembly 2 (GluePort Label)}
  {shape target : Shape}
  {R : Blocks.Representation 2 2 scale
    (TileType 2 (GluePort Label)) (TileType 2 (GluePort Glue))}

/-- **Exact arm classification after the splice and the replay.**

The hypotheses are: the pre-critical prefix `before` decodes to a pre-flagpole
normal form `shape` whose two backbones are both `repeats`; `hybrid` is the raw
double-window splice of that prefix with itself at displacement `delta`; the
replay from `hybrid` to `finish` leaves both arm macro-rows untouched; and
`finish` decodes to `target`.

The conclusion is that `target` has upper backbone exactly `repeats` and lower
backbone exactly `short`, where `short + delta = repeats`.

Upper arm: its lane is entirely on the retained shore of the Figure-5 window, so
the splice copies it verbatim and the replay does not touch it.  Lower arm: its
lane east of the cut is entirely on the translated shore, so the hybrid reads
column `x` off column `x + delta` of the prefix.  The last lower repeat tile,
at column `repeats`, therefore reappears at column `short`, and the *absence* of
a lower repeat tile at column `repeats + 1` reappears as absence at column
`short + 1`.  Exactness of each length uses that second, negative observation:
occupancy of column `short` alone is also consistent with every longer lower
arm, so it could never determine the length. -/
theorem armBackbones_of_hybridReplay
    (context : Figure4PrefixGeometry scale repeats cut delta law before shape)
    (hbefore : R.represented (Blocks.SliceEmbedding.sameDimension 2) before =
      shapeAssembly shape)
    (hhybrid : hybrid = Movies.hybridRaw context.firstDescriptor.toWindow
      (Blocks.scaleVector scale (point delta 0)) before before)
    (hrows : ArmRowsUnchanged scale hybrid finish)
    (hfinish : R.represented (Blocks.SliceEmbedding.sameDimension 2) finish =
      shapeAssembly target)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    target.top.HasBackbone repeats ∧ target.bottom.HasBackbone short := by
  have hbackbones := context.preFlagpole
  have hpositive : 1 ≤ repeats := context.one_le_repeats
  have hcutShort : cut ≤ (short : ℤ) := context.cut_le_short hshort
  have htopRow : ∀ x : ℤ,
      roleAt target (point x 3) = roleAt shape (point x 3) := by
    intro x
    refine roleAt_eq_of_shapeAssembly_eq ?_
    calc shapeAssembly target (point x 3)
        = R.represented (Blocks.SliceEmbedding.sameDimension 2) finish
            (point x 3) := (congrFun hfinish _).symm
      _ = R.represented (Blocks.SliceEmbedding.sameDimension 2) hybrid
            (point x 3) := hrows.represented_eq R (Or.inl (by simp))
      _ = R.represented (Blocks.SliceEmbedding.sameDimension 2) before
            (point x 3) := by
            rw [hhybrid]
            exact context.represented_hybridRaw_topRow R before before x
      _ = shapeAssembly shape (point x 3) := congrFun hbefore _
  have hbottomRow : ∀ x : ℤ, cut ≤ x →
      roleAt target (point x (-3)) =
        roleAt shape (point (x + delta) (-3)) := by
    intro x hx
    refine roleAt_eq_of_shapeAssembly_eq ?_
    calc shapeAssembly target (point x (-3))
        = R.represented (Blocks.SliceEmbedding.sameDimension 2) finish
            (point x (-3)) := (congrFun hfinish _).symm
      _ = R.represented (Blocks.SliceEmbedding.sameDimension 2) hybrid
            (point x (-3)) := hrows.represented_eq R (Or.inr (by simp))
      _ = R.represented (Blocks.SliceEmbedding.sameDimension 2) before
            (point (x + delta) (-3)) := by
            rw [hhybrid]
            exact context.represented_hybridRaw_bottomRow R before before hx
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

/-- Classification in the form the Figure-7 envelope lemmas consume.  Once the
two backbones are known to differ, validity of the target normal form forbids
any cooperative tail, which is exactly `Shape.NoTailBackbones`. -/
theorem noTailBackbones_of_hybridReplay
    (context : Figure4PrefixGeometry scale repeats cut delta law before shape)
    (hbefore : R.represented (Blocks.SliceEmbedding.sameDimension 2) before =
      shapeAssembly shape)
    (hhybrid : hybrid = Movies.hybridRaw context.firstDescriptor.toWindow
      (Blocks.scaleVector scale (point delta 0)) before before)
    (hrows : ArmRowsUnchanged scale hybrid finish)
    (hfinish : R.represented (Blocks.SliceEmbedding.sameDimension 2) finish =
      shapeAssembly target)
    (hvalid : target.Valid)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    target.NoTailBackbones repeats short := by
  have hbackbones := armBackbones_of_hybridReplay context hbefore hhybrid hrows
    hfinish hshort
  have hgap : short + 3 ≤ repeats := context.short_add_three_le_repeats hshort
  exact Shape.noTailBackbones_of_valid hvalid hbackbones.1 hbackbones.2
    (by omega)

end Classification

/-! ## 5. The interface consumed by the negative capstone

Production soundness turns the replay endpoint into *some* reachable target
normal form; §4 then says exactly which one, up to the finite finger stages.
The result below is the single statement a capstone needs: a reachable — hence
valid — target shape with a long upper arm, a short lower arm, and no
cooperative tail. -/

/-- **Reachable unequal-arm target of the replay endpoint.**

From production-core soundness applied to the finite producible endpoint
`finish`, together with the pre-flagpole decoding of the prefix, the raw-hybrid
equation, and arm-row preservation across the replay, we recover a reachable
target normal form whose upper backbone is exactly `repeats`, whose lower
backbone is exactly `short`, and whose cooperative tail is absent.

The arm lengths are *derived*, not assumed: the only length hypotheses are the
pre-critical ones stored in `context.preFlagpole`, and the post-splice values
come from the block-content laws of `Movies.hybridRaw`.  Exactness comes from
the next-column non-repeat witness of §1, so no step infers a length from mere
occupancy.  Note also that the hybrid is deliberately *not* compared with the
equal-arm flagged target: its two arms are unequal, so it is not a
subconfiguration of that target and the equal-arm classification lemmas of
`ProductionCore` do not apply to it. -/
theorem exists_unequalArmTarget_of_productionCore
    {Label : Type*} [DecidableEq Label] {S : System 2 Label} {scale : ℕ+}
    {repeats short : ℕ} {cut delta : ℤ} {shape : Shape}
    {before hybrid finish : S.State}
    {R : Blocks.Representation 2 2 scale
      (TileType 2 (GluePort Label)) (TileType 2 (GluePort Glue))}
    (core : Tile.Simulation.ProductionCore R
      (Blocks.SliceEmbedding.sameDimension 2) S Witness.T18.system)
    (hempty : R.EmptyUndefined)
    (context : Figure4PrefixGeometry scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (hbefore : R.represented (Blocks.SliceEmbedding.sameDimension 2) before.1 =
      shapeAssembly shape)
    (hhybrid : hybrid.1 = Movies.hybridRaw context.firstDescriptor.toWindow
      (Blocks.scaleVector scale (point delta 0)) before.1 before.1)
    (hrows : ArmRowsUnchanged scale hybrid.1 finish.1)
    (hproducible : S.Producible finish)
    (hfinite : finish.1.support.Finite)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    ∃ target : Shape, ShapeReachable target ∧
      R.represented (Blocks.SliceEmbedding.sameDimension 2) finish.1 =
          shapeAssembly target ∧
        target.top.HasBackbone repeats ∧
          target.bottom.HasBackbone short ∧
            target.NoTailBackbones repeats short := by
  rcases exists_reachableShape_of_productionCore core hempty hproducible
      hfinite with ⟨target, hreachable, hfinish⟩
  have hbackbones := armBackbones_of_hybridReplay context hbefore hhybrid hrows
    hfinish hshort
  exact ⟨target, hreachable, hfinish, hbackbones.1, hbackbones.2,
    noTailBackbones_of_hybridReplay context hbefore hhybrid hrows hfinish
      hreachable.valid hshort⟩

/-- Run-shaped restatement of `exists_unequalArmTarget_of_productionCore`.

`spliceAndReplay_toFigure7Forbidden` hands back exactly a seed-to-hybrid
production and a hybrid-to-finish production; concatenating them makes the
endpoint producible with finite support, which are the two remaining
hypotheses of the previous theorem.  No new mathematical content is added
here. -/
theorem exists_unequalArmTarget_of_spliceReplay
    {Label : Type*} [DecidableEq Label] {S : System 2 Label} {scale : ℕ+}
    {repeats short : ℕ} {cut delta : ℤ} {shape : Shape}
    {before hybrid finish : S.State}
    {R : Blocks.Representation 2 2 scale
      (TileType 2 (GluePort Label)) (TileType 2 (GluePort Glue))}
    (core : Tile.Simulation.ProductionCore R
      (Blocks.SliceEmbedding.sameDimension 2) S Witness.T18.system)
    (hempty : R.EmptyUndefined)
    (context : Figure4PrefixGeometry scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (hbefore : R.represented (Blocks.SliceEmbedding.sameDimension 2) before.1 =
      shapeAssembly shape)
    (hsplice : S.FiniteProduces S.seedState hybrid)
    (hhybrid : hybrid.1 = Movies.hybridRaw context.firstDescriptor.toWindow
      (Blocks.scaleVector scale (point delta 0)) before.1 before.1)
    (hreplay : S.FiniteProduces hybrid finish)
    (hrows : ArmRowsUnchanged scale hybrid.1 finish.1)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    ∃ target : Shape, ShapeReachable target ∧
      R.represented (Blocks.SliceEmbedding.sameDimension 2) finish.1 =
          shapeAssembly target ∧
        target.top.HasBackbone repeats ∧
          target.bottom.HasBackbone short ∧
            target.NoTailBackbones repeats short := by
  have hrun : S.FiniteProduces S.seedState finish :=
    Relation.ReflTransGen.trans hsplice hreplay
  exact exists_unequalArmTarget_of_productionCore core hempty context hbefore
    hhybrid hrows (hrun.toProduces S) (hrun.finite_support_of_seed S) hshort

end Negative
end Tile
