/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.Critical
public import Tile.Simulation.Productions
public import Tile.Witness.T18.Frontier
public import Tile.Witness.T18.Envelope

@[expose] public section


/-!
# Selecting the first critical run from production semantics

The negative proof needs one finite simulator run whose final decoded image is
the equal-arm flagged Figure-4 assembly.  This module derives that run from
production soundness, coverage, and universal clean mapping.  It uses neither
terminal equivalence nor the stronger step/fiber simulation clauses.
-/

namespace Tile
namespace Negative

open ATAM
open Witness.T18

/-- The finite equal-arm target result used to select a simulator preimage. -/
def equalFlaggedShape (repeats : ℕ) : Shape :=
  ⟨.tip repeats, .tip repeats, .flag repeats⟩

@[simp]
theorem equalFlaggedShape_valid (repeats : ℕ) :
    (equalFlaggedShape repeats).Valid := by
  simp [equalFlaggedShape, Shape.Valid]

/-- The advertised equal-arm flagged normal form is a genuine finite target
production. -/
theorem exists_equalFlaggedState (repeats : ℕ) :
    ∃ state : Witness.T18.system.State,
      Witness.T18.system.FiniteProduces Witness.T18.system.seedState state ∧
        state.1 = shapeAssembly (equalFlaggedShape repeats) := by
  exact (equalFlaggedShape_valid repeats).reachable.exists_finiteProduction

/-- The flagpole coordinate is represented in the equal-arm flagged target. -/
theorem flagpole_mem_equalFlaggedShape (repeats : ℕ) :
    point ((repeats : ℤ) + 2) 0 ∈
      (shapeAssembly (equalFlaggedShape repeats)).support := by
  have htail : tailValue (equalFlaggedShape repeats).tail
      (point ((repeats : ℤ) + 2) 0) = some .flagpole := by
    simp [equalFlaggedShape, tailValue]
  have hrole : roleAt (equalFlaggedShape repeats)
      (point ((repeats : ℤ) + 2) 0) = some .flagpole :=
    roleAt_eq_some_of_tailValue htail
  simp [shapeAssembly, hrole]

/-- A decoded upper fingertip at the advertised column fixes the whole
upper branch's repeat count.  This is a predecessor fact encoded by the
target normal form, not a temporal assumption extracted from Figure 4. -/
theorem Branch.hasBackbone_of_topFingerTip_at
    {branch : Branch} {repeats : ℕ}
    (hvalue : topValue branch (point ((repeats : ℤ) + 1) 1) =
      some .topFingerTip) :
    branch.HasBackbone repeats := by
  rcases (topValue_eq_topFingerTip_iff branch _).mp hvalue with
    ⟨actual, hbranch, hpoint⟩
  have hactual : actual = repeats := by
    have hx := congrFun hpoint 0
    simp at hx
    omega
  subst actual
  rw [hbranch]
  simp [Branch.HasBackbone]

/-- The upper finger's middle cell likewise certifies that its arm has
already chosen the advertised repeat count. -/
theorem Branch.hasBackbone_of_topFingerMid_at
    {branch : Branch} {repeats : ℕ}
    (hvalue : topValue branch (point ((repeats : ℤ) + 1) 2) =
      some .topFingerMid) :
    branch.HasBackbone repeats := by
  rcases topFingerMid_support hvalue with ⟨actual, hstage, hpoint⟩
  have hactual : actual = repeats := by
    have hx := congrFun hpoint 0
    simp at hx
    omega
  subst actual
  rcases hstage with rfl | rfl <;> simp [Branch.HasBackbone]

/-- Lower-track counterpart of `hasBackbone_of_topFingerTip_at`. -/
theorem Branch.hasBackbone_of_bottomFingerTip_at
    {branch : Branch} {repeats : ℕ}
    (hvalue : bottomValue branch (point ((repeats : ℤ) + 1) (-1)) =
      some .bottomFingerTip) :
    branch.HasBackbone repeats := by
  rcases (bottomValue_eq_bottomFingerTip_iff branch _).mp hvalue with
    ⟨actual, hbranch, hpoint⟩
  have hactual : actual = repeats := by
    have hx := congrFun hpoint 0
    simp at hx
    omega
  subst actual
  rw [hbranch]
  simp [Branch.HasBackbone]

/-- The lower finger's middle cell fixes the lower backbone length. -/
theorem Branch.hasBackbone_of_bottomFingerMid_at
    {branch : Branch} {repeats : ℕ}
    (hvalue : bottomValue branch (point ((repeats : ℤ) + 1) (-2)) =
      some .bottomFingerMid) :
    branch.HasBackbone repeats := by
  rcases bottomFingerMid_support hvalue with ⟨actual, hstage, hpoint⟩
  have hactual : actual = repeats := by
    have hx := congrFun hpoint 0
    simp at hx
    omega
  subst actual
  rcases hstage with rfl | rfl <;> simp [Branch.HasBackbone]

/-- Every chosen positive-length upper backbone contains its final repeat
tile at the advertised arm coordinate. -/
theorem Branch.topArmRepeat_at_of_hasBackbone
    {branch : Branch} {repeats : ℕ} (hpositive : 1 ≤ repeats)
    (hbackbone : branch.HasBackbone repeats) :
    topValue branch (point (repeats : ℤ) 3) = some .topArmRepeat := by
  cases branch with
  | start | stem0 | stem1 => simp [Branch.HasBackbone] at hbackbone
  | «open» actual | turn actual | mid actual | tip actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      have hpositive' : 1 ≤ (repeats : ℤ) := by omega
      have hnonzero : repeats ≠ 0 := by omega
      simp [topValue, topArmValue, hpositive', hnonzero]

/-- Lower-track counterpart of `topArmRepeat_at_of_hasBackbone`. -/
theorem Branch.bottomArmRepeat_at_of_hasBackbone
    {branch : Branch} {repeats : ℕ} (hpositive : 1 ≤ repeats)
    (hbackbone : branch.HasBackbone repeats) :
    bottomValue branch (point (repeats : ℤ) (-3)) =
      some .bottomArmRepeat := by
  cases branch with
  | start | stem0 | stem1 => simp [Branch.HasBackbone] at hbackbone
  | «open» actual | turn actual | mid actual | tip actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      have hpositive' : 1 ≤ (repeats : ℤ) := by omega
      have hnonzero : repeats ≠ 0 := by omega
      simp [bottomValue, bottomArmValue, hpositive', hnonzero]

/-- Every nonempty cooperative-tail phase is available only after both
fingers, hence both arm backbones, have completed at the same repeat count. -/
theorem Shape.hasBackbones_of_tailStage
    {shape : Shape} {repeats : ℕ} (hvalid : shape.Valid)
    (hstage : shape.tail = .key repeats ∨ shape.tail = .pole repeats ∨
      shape.tail = .flag repeats) :
    shape.top.HasBackbone repeats ∧ shape.bottom.HasBackbone repeats := by
  rcases shape with ⟨top, bottom, tail⟩
  rcases hstage with rfl | rfl | rfl
  all_goals
    simp only [Shape.Valid] at hvalid
    rcases hvalid with ⟨rfl, rfl⟩
    simp [Branch.HasBackbone]

/-- A keystone at its exact coordinate certifies both equal arm backbones. -/
theorem Shape.hasBackbones_of_keystone_at
    {shape : Shape} {repeats : ℕ} (hvalid : shape.Valid)
    (hrole : roleAt shape (point ((repeats : ℤ) + 1) 0) =
      some .keystone) :
    shape.top.HasBackbone repeats ∧ shape.bottom.HasBackbone repeats := by
  have htail := tailValue_eq_some_of_roleAt (shape := shape)
    (role := Role.keystone) rfl hrole
  rcases keystone_tailSupport htail with ⟨actual, hstage, hpoint⟩
  have hactual : actual = repeats := by
    have hx := congrFun hpoint 0
    simp at hx
    omega
  subst actual
  exact Tile.Negative.Shape.hasBackbones_of_tailStage hvalid hstage

/-- A flagpole at its exact coordinate has the same predecessor consequence. -/
theorem Shape.hasBackbones_of_flagpole_at
    {shape : Shape} {repeats : ℕ} (hvalid : shape.Valid)
    (hrole : roleAt shape (point ((repeats : ℤ) + 2) 0) =
      some .flagpole) :
    shape.top.HasBackbone repeats ∧ shape.bottom.HasBackbone repeats := by
  have htail := tailValue_eq_some_of_roleAt (shape := shape)
    (role := Role.flagpole) rfl hrole
  rcases flagpole_tailSupport htail with ⟨actual, hstage, hpoint⟩
  have hactual : actual = repeats := by
    have hx := congrFun hpoint 0
    simp at hx
    omega
  subst actual
  exact Tile.Negative.Shape.hasBackbones_of_tailStage hvalid (Or.inr hstage)

/-- The terminal flag still carries the full equal-arm predecessor core. -/
theorem Shape.hasBackbones_of_flag_at
    {shape : Shape} {repeats : ℕ} (hvalid : shape.Valid)
    (hrole : roleAt shape (point ((repeats : ℤ) + 3) 0) = some .flag) :
    shape.top.HasBackbone repeats ∧ shape.bottom.HasBackbone repeats := by
  have htail := tailValue_eq_some_of_roleAt (shape := shape)
    (role := Role.flag) rfl hrole
  rcases flag_tailSupport htail with ⟨actual, hstage, hpoint⟩
  have hactual : actual = repeats := by
    have hx := congrFun hpoint 0
    simp at hx
    omega
  subst actual
  exact Tile.Negative.Shape.hasBackbones_of_tailStage hvalid
    (Or.inr (Or.inr hstage))

/-- Production soundness plus finite physical support exposes the exact
Figure-4 control state represented by a simulator prefix.  Finiteness is
proved from occupied canonical blocks; it is not inferred from a finite
drawing. -/
theorem exists_reachableShape_of_productionCore
    {Label : Type*} [DecidableEq Label]
    {S : System 2 Label} {scale : ℕ+}
    {R : Blocks.Representation 2 2 scale
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort Glue))}
    (core : Tile.Simulation.ProductionCore R
      (Blocks.SliceEmbedding.sameDimension 2) S Witness.T18.system)
    (hempty : R.EmptyUndefined) {source : S.State}
    (hsource : S.Producible source) (hfinite : source.1.support.Finite) :
    ∃ shape : Shape, ShapeReachable shape ∧
      R.represented (Blocks.SliceEmbedding.sameDimension 2) source.1 =
        shapeAssembly shape := by
  rcases core.sound source hsource with
    ⟨targetState, htargetProducible, htargetRaw⟩
  have hrepresentedFinite :=
    R.finite_represented_support_of_finite_support
      (Blocks.SliceEmbedding.sameDimension 2) source.1 hempty hfinite
  have htargetFinite : targetState.1.support.Finite := by
    rw [htargetRaw]
    exact hrepresentedFinite
  have htargetFiniteProduces :=
    htargetProducible.toFiniteProduces_of_finite_result
      Witness.T18.system htargetFinite
  rcases Witness.T18.FiniteProduces.exists_reachableShape
      htargetFiniteProduces with
    ⟨shape, hreachable, hshapeRaw⟩
  exact ⟨shape, hreachable, htargetRaw.symm.trans hshapeRaw⟩

/-! ## Exact target-side port neighborhoods

The next lemmas replace the visual inspection of the weak-tip and flagpole
neighborhoods.  They first enumerate the only target cells in the final
equal-arm assembly that can justify clean fuzz, then use the target normal
form to recover the completed arm backbones in any represented prefix. -/

@[simp]
theorem equalFlaggedShape_topFingerTip (repeats : ℕ) :
    roleAt (equalFlaggedShape repeats)
      (point ((repeats : ℤ) + 1) 1) = some .topFingerTip := by
  apply roleAt_eq_some_of_topValue
  simp [equalFlaggedShape, topValue]

@[simp]
theorem equalFlaggedShape_topFingerMid (repeats : ℕ) :
    roleAt (equalFlaggedShape repeats)
      (point ((repeats : ℤ) + 1) 2) = some .topFingerMid := by
  apply roleAt_eq_some_of_topValue
  simp [equalFlaggedShape, topValue]

@[simp]
theorem equalFlaggedShape_topFingerTurn (repeats : ℕ) :
    roleAt (equalFlaggedShape repeats)
      (point ((repeats : ℤ) + 1) 3) = some .topFingerTurn := by
  apply roleAt_eq_some_of_topValue
  simp [equalFlaggedShape, topValue]

@[simp]
theorem equalFlaggedShape_bottomFingerTip (repeats : ℕ) :
    roleAt (equalFlaggedShape repeats)
      (point ((repeats : ℤ) + 1) (-1)) = some .bottomFingerTip := by
  apply roleAt_eq_some_of_bottomValue
  simp [equalFlaggedShape, bottomValue]

@[simp]
theorem equalFlaggedShape_bottomFingerMid (repeats : ℕ) :
    roleAt (equalFlaggedShape repeats)
      (point ((repeats : ℤ) + 1) (-2)) = some .bottomFingerMid := by
  apply roleAt_eq_some_of_bottomValue
  simp [equalFlaggedShape, bottomValue]

@[simp]
theorem equalFlaggedShape_bottomFingerTurn (repeats : ℕ) :
    roleAt (equalFlaggedShape repeats)
      (point ((repeats : ℤ) + 1) (-3)) = some .bottomFingerTurn := by
  apply roleAt_eq_some_of_bottomValue
  simp [equalFlaggedShape, bottomValue]

@[simp]
theorem equalFlaggedShape_keystone (repeats : ℕ) :
    roleAt (equalFlaggedShape repeats)
      (point ((repeats : ℤ) + 1) 0) = some .keystone := by
  apply roleAt_eq_some_of_tailValue
  simp [equalFlaggedShape, tailValue]

@[simp]
theorem equalFlaggedShape_flagpole (repeats : ℕ) :
    roleAt (equalFlaggedShape repeats)
      (point ((repeats : ℤ) + 2) 0) = some .flagpole := by
  apply roleAt_eq_some_of_tailValue
  simp [equalFlaggedShape, tailValue]

@[simp]
theorem equalFlaggedShape_flag (repeats : ℕ) :
    roleAt (equalFlaggedShape repeats)
      (point ((repeats : ℤ) + 3) 0) = some .flag := by
  apply roleAt_eq_some_of_tailValue
  simp [equalFlaggedShape, tailValue]

/-- In a prefix of the selected final target, seeing the last advertised
upper repeat tile fixes the upper branch at exactly that length.  A longer
branch would place another repeat where the final target has its turn tile,
contradicting immutable subconfiguration inclusion. -/
theorem Shape.topBackbone_of_armRepeat_at
    {shape : Shape} {repeats : ℕ}
    (hsub : Configuration.IsSubconfiguration (shapeAssembly shape)
      (shapeAssembly (equalFlaggedShape repeats)))
    (hrole : roleAt shape (point (repeats : ℤ) 3) =
      some .topArmRepeat) :
    shape.top.HasBackbone repeats := by
  have htop := topValue_eq_some_of_roleAt (shape := shape)
    (role := Role.topArmRepeat) rfl hrole
  rcases topArmRepeat_support htop with
    ⟨actual, hstage, _hrow, _hpositive, hle⟩
  have hnotLong : ¬repeats < actual := by
    intro hlong
    have hnextPositive : 1 ≤ (repeats : ℤ) + 1 := by omega
    have hnextLe : (repeats : ℤ) + 1 ≤ (actual : ℤ) := by omega
    have hnextNe : (repeats : ℤ) + 1 ≠ 0 := by omega
    have hnextArm : topArmValue actual
        (point ((repeats : ℤ) + 1) 3) = some .topArmRepeat := by
      simp [topArmValue, hnextPositive, hnextLe, hnextNe]
    have hnotTurn : point ((repeats : ℤ) + 1) 3 ≠
        point ((actual : ℤ) + 1) 3 := by
      intro heq
      have hx := congrFun heq 0
      simp at hx
      omega
    have hnextTop : topValue shape.top
        (point ((repeats : ℤ) + 1) 3) = some .topArmRepeat := by
      rcases hstage with hstage | hstage | hstage | hstage
      all_goals rw [hstage]
      all_goals simp [topValue, hnextArm, hnotTurn]
    have hnextRole := roleAt_eq_some_of_topValue (shape := shape) hnextTop
    have hnextMem : point ((repeats : ℤ) + 1) 3 ∈
        (shapeAssembly shape).support := by
      change (roleAt shape (point ((repeats : ℤ) + 1) 3)).map tile ≠ none
      simp [hnextRole]
    have hforced := roleAt_eq_of_shapeAssembly_subconfiguration hsub hnextMem
      (equalFlaggedShape_topFingerTurn repeats)
    rw [hnextRole] at hforced
    contradiction
  have hactual : actual = repeats := by
    have hx : (repeats : ℤ) ≤ (actual : ℤ) := by simpa using hle
    omega
  subst actual
  rcases hstage with hstage | hstage | hstage | hstage <;>
    rw [hstage] <;> simp [Branch.HasBackbone]

/-- Lower-track counterpart of `topBackbone_of_armRepeat_at`. -/
theorem Shape.bottomBackbone_of_armRepeat_at
    {shape : Shape} {repeats : ℕ}
    (hsub : Configuration.IsSubconfiguration (shapeAssembly shape)
      (shapeAssembly (equalFlaggedShape repeats)))
    (hrole : roleAt shape (point (repeats : ℤ) (-3)) =
      some .bottomArmRepeat) :
    shape.bottom.HasBackbone repeats := by
  have hbottom := bottomValue_eq_some_of_roleAt (shape := shape)
    (role := Role.bottomArmRepeat) rfl hrole
  rcases bottomArmRepeat_support hbottom with
    ⟨actual, hstage, _hrow, _hpositive, hle⟩
  have hnotLong : ¬repeats < actual := by
    intro hlong
    have hnextPositive : 1 ≤ (repeats : ℤ) + 1 := by omega
    have hnextLe : (repeats : ℤ) + 1 ≤ (actual : ℤ) := by omega
    have hnextNe : (repeats : ℤ) + 1 ≠ 0 := by omega
    have hnextArm : bottomArmValue actual
        (point ((repeats : ℤ) + 1) (-3)) = some .bottomArmRepeat := by
      simp [bottomArmValue, hnextPositive, hnextLe, hnextNe]
    have hnotTurn : point ((repeats : ℤ) + 1) (-3) ≠
        point ((actual : ℤ) + 1) (-3) := by
      intro heq
      have hx := congrFun heq 0
      simp at hx
      omega
    have hnextBottom : bottomValue shape.bottom
        (point ((repeats : ℤ) + 1) (-3)) = some .bottomArmRepeat := by
      rcases hstage with hstage | hstage | hstage | hstage
      all_goals rw [hstage]
      all_goals simp [bottomValue, hnextArm, hnotTurn]
    have hnextRole := roleAt_eq_some_of_bottomValue
      (shape := shape) hnextBottom
    have hnextMem : point ((repeats : ℤ) + 1) (-3) ∈
        (shapeAssembly shape).support := by
      change (roleAt shape (point ((repeats : ℤ) + 1) (-3))).map tile ≠ none
      simp [hnextRole]
    have hforced := roleAt_eq_of_shapeAssembly_subconfiguration hsub hnextMem
      (equalFlaggedShape_bottomFingerTurn repeats)
    rw [hnextRole] at hforced
    contradiction
  have hactual : actual = repeats := by
    have hx : (repeats : ℤ) ≤ (actual : ℤ) := by simpa using hle
    omega
  subst actual
  rcases hstage with hstage | hstage | hstage | hstage <;>
    rw [hstage] <;> simp [Branch.HasBackbone]

/-- In the final equal-arm assembly, a represented cell within one face of
either upper critical port block is exactly the upper tip, upper middle, or
keystone.  The lower bound excludes the launcher column from this far-east
local calculation. -/
theorem near_upperExitFamily_of_mem_equalFlaggedShape
    {repeats : ℕ} (hmargin : 2 ≤ repeats)
    {p q : Geometry.Position 2} (hp : upperExitFamily repeats p)
    (hnear : Blocks.WithinOneFace p q)
    (hq : q ∈ (shapeAssembly (equalFlaggedShape repeats)).support) :
    q = point ((repeats : ℤ) + 1) 1 ∨
      q = point ((repeats : ℤ) + 1) 2 ∨
        q = point ((repeats : ℤ) + 1) 0 := by
  have henv : flaggedEnvelope repeats q := by
    apply equalFlagged_support_subset_flaggedEnvelope repeats
    simpa [equalFlaggedShape] using hq
  rcases hp with rfl | rfl
  all_goals
    rcases withinOneFace_point_cases hnear with
      rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [flaggedEnvelope, criticalEnvelope, point_zero, point_one,
      point_eq_point] at henv ⊢
    rcases henv with hcritical | hpole | hflag
    · rcases hcritical with hseed | hstem | harm | hfinger
      all_goals norm_num at ⊢ <;> omega
    · norm_num at ⊢ <;> omega
    · norm_num at ⊢ <;> omega

/-- Lower-port counterpart of
`near_upperExitFamily_of_mem_equalFlaggedShape`. -/
theorem near_lowerExitFamily_of_mem_equalFlaggedShape
    {repeats : ℕ} (hmargin : 2 ≤ repeats)
    {p q : Geometry.Position 2} (hp : lowerExitFamily repeats p)
    (hnear : Blocks.WithinOneFace p q)
    (hq : q ∈ (shapeAssembly (equalFlaggedShape repeats)).support) :
    q = point ((repeats : ℤ) + 1) (-1) ∨
      q = point ((repeats : ℤ) + 1) (-2) ∨
        q = point ((repeats : ℤ) + 1) 0 := by
  have henv : flaggedEnvelope repeats q := by
    apply equalFlagged_support_subset_flaggedEnvelope repeats
    simpa [equalFlaggedShape] using hq
  rcases hp with rfl | rfl
  all_goals
    rcases withinOneFace_point_cases hnear with
      rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [flaggedEnvelope, criticalEnvelope, point_zero, point_one,
      point_eq_point] at henv ⊢
    rcases henv with hcritical | hpole | hflag
    · rcases hcritical with hseed | hstem | harm | hfinger
      all_goals norm_num at ⊢ <;> omega
    · norm_num at ⊢ <;> omega
    · norm_num at ⊢ <;> omega

/-- The clean neighborhood of the prospective flagpole macroblock contains
only the keystone, flagpole, and flag in the selected final target. -/
theorem near_flagpoleBlock_of_mem_equalFlaggedShape
    {repeats : ℕ} {q : Geometry.Position 2}
    (hnear : Blocks.WithinOneFace
      (point ((repeats : ℤ) + 2) 0) q)
    (hq : q ∈ (shapeAssembly (equalFlaggedShape repeats)).support) :
    q = point ((repeats : ℤ) + 1) 0 ∨
      q = point ((repeats : ℤ) + 2) 0 ∨
        q = point ((repeats : ℤ) + 3) 0 := by
  have henv : flaggedEnvelope repeats q := by
    apply equalFlagged_support_subset_flaggedEnvelope repeats
    simpa [equalFlaggedShape] using hq
  rcases withinOneFace_point_cases hnear with
    rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [flaggedEnvelope, criticalEnvelope, point_zero, point_one,
      point_eq_point] at henv ⊢
    rcases henv with hcritical | hpole | hflag
    · rcases hcritical with hseed | hstem | harm | hfinger
      all_goals norm_num at ⊢ <;> omega
    · norm_num at ⊢ <;> omega
    · norm_num at ⊢ <;> omega

/-- Any represented clean witness for an occupied upper critical port forces
the complete upper arm backbone in the represented prefix. -/
theorem Shape.topBackbone_of_upperPortWitness
    {shape : Shape} {repeats : ℕ} (hmargin : 2 ≤ repeats)
    (hvalid : shape.Valid)
    (hsub : Configuration.IsSubconfiguration (shapeAssembly shape)
      (shapeAssembly (equalFlaggedShape repeats)))
    {p q : Geometry.Position 2} (hp : upperExitFamily repeats p)
    (hq : q ∈ (shapeAssembly shape).support)
    (hnear : Blocks.WithinOneFace p q) :
    shape.top.HasBackbone repeats := by
  have hqFinal := hsub.support_mono hq
  rcases near_upperExitFamily_of_mem_equalFlaggedShape hmargin hp hnear
      hqFinal with htip | hmid | hkey
  · subst q
    have hrole := roleAt_eq_of_shapeAssembly_subconfiguration hsub hq
      (equalFlaggedShape_topFingerTip repeats)
    exact Branch.hasBackbone_of_topFingerTip_at
      (topValue_eq_some_of_roleAt rfl hrole)
  · subst q
    have hrole := roleAt_eq_of_shapeAssembly_subconfiguration hsub hq
      (equalFlaggedShape_topFingerMid repeats)
    exact Branch.hasBackbone_of_topFingerMid_at
      (topValue_eq_some_of_roleAt rfl hrole)
  · subst q
    have hrole := roleAt_eq_of_shapeAssembly_subconfiguration hsub hq
      (equalFlaggedShape_keystone repeats)
    exact (Tile.Negative.Shape.hasBackbones_of_keystone_at
      hvalid hrole).1

/-- Any represented clean witness for an occupied lower critical port forces
the complete lower arm backbone. -/
theorem Shape.bottomBackbone_of_lowerPortWitness
    {shape : Shape} {repeats : ℕ} (hmargin : 2 ≤ repeats)
    (hvalid : shape.Valid)
    (hsub : Configuration.IsSubconfiguration (shapeAssembly shape)
      (shapeAssembly (equalFlaggedShape repeats)))
    {p q : Geometry.Position 2} (hp : lowerExitFamily repeats p)
    (hq : q ∈ (shapeAssembly shape).support)
    (hnear : Blocks.WithinOneFace p q) :
    shape.bottom.HasBackbone repeats := by
  have hqFinal := hsub.support_mono hq
  rcases near_lowerExitFamily_of_mem_equalFlaggedShape hmargin hp hnear
      hqFinal with htip | hmid | hkey
  · subst q
    have hrole := roleAt_eq_of_shapeAssembly_subconfiguration hsub hq
      (equalFlaggedShape_bottomFingerTip repeats)
    exact Branch.hasBackbone_of_bottomFingerTip_at
      (bottomValue_eq_some_of_roleAt rfl hrole)
  · subst q
    have hrole := roleAt_eq_of_shapeAssembly_subconfiguration hsub hq
      (equalFlaggedShape_bottomFingerMid repeats)
    exact Branch.hasBackbone_of_bottomFingerMid_at
      (bottomValue_eq_some_of_roleAt rfl hrole)
  · subst q
    have hrole := roleAt_eq_of_shapeAssembly_subconfiguration hsub hq
      (equalFlaggedShape_keystone repeats)
    exact (Tile.Negative.Shape.hasBackbones_of_keystone_at
      hvalid hrole).2

/-- A represented clean witness for the occupied flagpole macroblock forces
both arm backbones, whichever of the three tail cells supplies the witness. -/
theorem Shape.backbones_of_flagpoleBlockWitness
    {shape : Shape} {repeats : ℕ} (hvalid : shape.Valid)
    (hsub : Configuration.IsSubconfiguration (shapeAssembly shape)
      (shapeAssembly (equalFlaggedShape repeats)))
    {q : Geometry.Position 2} (hq : q ∈ (shapeAssembly shape).support)
    (hnear : Blocks.WithinOneFace
      (point ((repeats : ℤ) + 2) 0) q) :
    shape.top.HasBackbone repeats ∧ shape.bottom.HasBackbone repeats := by
  have hqFinal := hsub.support_mono hq
  rcases near_flagpoleBlock_of_mem_equalFlaggedShape hnear hqFinal with
    hkey | hpole | hflag
  · subst q
    have hrole := roleAt_eq_of_shapeAssembly_subconfiguration hsub hq
      (equalFlaggedShape_keystone repeats)
    exact Tile.Negative.Shape.hasBackbones_of_keystone_at hvalid hrole
  · subst q
    have hrole := roleAt_eq_of_shapeAssembly_subconfiguration hsub hq
      (equalFlaggedShape_flagpole repeats)
    exact Tile.Negative.Shape.hasBackbones_of_flagpole_at hvalid hrole
  · subst q
    have hrole := roleAt_eq_of_shapeAssembly_subconfiguration hsub hq
      (equalFlaggedShape_flag repeats)
    exact Tile.Negative.Shape.hasBackbones_of_flag_at hvalid hrole

/-- Data retained after coverage, finite-stage capture, and least-critical
selection. -/
structure CoveredFirstCriticalRun
    {Label : Type*} [DecidableEq Label]
    (S : System 2 Label) (scale : ℕ+) (repeats : ℕ)
    (R : Blocks.Representation 2 2 scale
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort Glue))) where
  critical : FirstCriticalRunData S scale ((repeats : ℤ) + 1)
  final_producible : S.Producible critical.final
  represented_final :
    R.represented (Blocks.SliceEmbedding.sameDimension 2) critical.final.1 =
      shapeAssembly (equalFlaggedShape repeats)
  emptyUndefined : R.EmptyUndefined

/-! ## From the physical first event to the represented arm core -/

/-- Either endpoint of a positive binding edge occupies its canonical
macroblock.  We state the right-endpoint form used for the external port
neighbor; no geometric occupancy is inferred merely from adjacency. -/
theorem occupiedBlock_of_bonded_right
    {Label : Type*} [DecidableEq Label] {scale : ℕ+}
    {law : Model.InteractionLaw (GluePort Label)}
    {assembly : RawAssembly 2 (GluePort Label)}
    {first second : Geometry.Position 2}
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

/-- A north port exposes an occupied external macroblock in exactly one of
the two upper port locations.  This converts the cell-level bond definition
to the macrogrid family used by the clean-map argument. -/
theorem northPort_externalBlock
    {Label : Type*} [DecidableEq Label] {scale : ℕ+} {repeats : ℕ}
    {law : Model.InteractionLaw (GluePort Label)}
    {assembly : RawAssembly 2 (GluePort Label)} {cell : Geometry.Position 2}
    (hport : IsNorthPort scale ((repeats : ℤ) + 1) law assembly cell) :
    ∃ block : Geometry.Position 2,
      upperExitFamily repeats block ∧
        Blocks.OccupiedBlock scale assembly block := by
  rcases hport with ⟨hcellBox, neighbor, hbond, hneighborBlock⟩
  change Blocks.blockIndex scale neighbor =
    Geometry.Position.translate (point 0 1)
      (Blocks.blockIndex scale cell) at hneighborBlock
  refine ⟨Blocks.blockIndex scale neighbor, ?_,
    occupiedBlock_of_bonded_right (scale := scale) hbond⟩
  rcases hcellBox with hwest | heast
  · left
    calc
      Blocks.blockIndex scale neighbor =
          Geometry.Position.translate (point 0 1)
            (Blocks.blockIndex scale cell) := by simpa using hneighborBlock
      _ = point (repeats : ℤ) 1 := by
        rw [hwest, translate_point]
        ext i
        fin_cases i <;> simp
  · right
    unfold missingUpper
    calc
      Blocks.blockIndex scale neighbor =
          Geometry.Position.translate (point 0 1)
            (Blocks.blockIndex scale cell) := by simpa using hneighborBlock
      _ = point ((repeats : ℤ) + 1) 1 := by
        rw [heast, translate_point]
        ext i
        fin_cases i <;> simp

/-- South-port counterpart of `northPort_externalBlock`. -/
theorem southPort_externalBlock
    {Label : Type*} [DecidableEq Label] {scale : ℕ+} {repeats : ℕ}
    {law : Model.InteractionLaw (GluePort Label)}
    {assembly : RawAssembly 2 (GluePort Label)} {cell : Geometry.Position 2}
    (hport : IsSouthPort scale ((repeats : ℤ) + 1) law assembly cell) :
    ∃ block : Geometry.Position 2,
      lowerExitFamily repeats block ∧
        Blocks.OccupiedBlock scale assembly block := by
  rcases hport with ⟨hcellBox, neighbor, hbond, hneighborBlock⟩
  change Blocks.blockIndex scale neighbor =
    Geometry.Position.translate (point 0 (-1))
      (Blocks.blockIndex scale cell) at hneighborBlock
  refine ⟨Blocks.blockIndex scale neighbor, ?_,
    occupiedBlock_of_bonded_right (scale := scale) hbond⟩
  rcases hcellBox with hwest | heast
  · left
    calc
      Blocks.blockIndex scale neighbor =
          Geometry.Position.translate (point 0 (-1))
            (Blocks.blockIndex scale cell) := by simpa using hneighborBlock
      _ = point (repeats : ℤ) (-1) := by
        rw [hwest, translate_point]
        ext i
        fin_cases i <;> simp
  · right
    unfold missingLower
    calc
      Blocks.blockIndex scale neighbor =
          Geometry.Position.translate (point 0 (-1))
            (Blocks.blockIndex scale cell) := by simpa using hneighborBlock
      _ = point ((repeats : ℤ) + 1) (-1) := by
        rw [heast, translate_point]
        ext i
        fin_cases i <;> simp

/-! ## Moving the critical column beyond the fixed seed

The paper chooses a sufficiently long arm and then treats the seed as visibly
far to its west.  The proof below exposes the two logical ingredients of that
picture: finite support gives an upper bound on seed macroblock coordinates,
and either critical event would occupy a block at or east of the chosen arm
length.
-/

/-- A macroblock x-coordinate bound on the seed excludes both kinds of
critical event strictly beyond that bound.  The box case uses an actual
positive north-port bond to obtain an occupied external block; adjacency alone
would not justify occupancy. -/
theorem not_seedCriticalEvent_of_blockBound
    {Label : Type*} [DecidableEq Label]
    (S : System 2 Label) (scale : ℕ+) {bound : ℤ} {repeats : ℕ}
    (hbound : ∀ cell ∈ S.seed.support,
      Blocks.blockIndex scale cell 0 ≤ bound)
    (hfar : bound < (repeats : ℤ)) :
    ¬CriticalEvent scale ((repeats : ℤ) + 1)
      S.glue.interactionLaw S.seed := by
  intro hcritical
  rcases hcritical with hbox | hflagpole
  · rcases hbox with ⟨northCell, _southCell, hnorth, _hsouth, _hpath⟩
    rcases northPort_externalBlock (repeats := repeats) hnorth with
      ⟨block, hfamily, hoccupied⟩
    have hblockFar : bound < block 0 := by
      rcases hfamily with hwest | heast
      · rw [hwest]
        simpa using hfar
      · rw [heast]
        simp [missingUpper]
        omega
    exact (Blocks.not_occupiedBlock_of_axis_gt_upperBound
      (axis := (0 : Fin 2)) hbound hblockFar) hoccupied
  · unfold FlagpoleBlockOccupied at hflagpole
    have hblockFar : bound <
        (point ((repeats : ℤ) + 1 + 1) 0) 0 := by
      simp
      omega
    exact (Blocks.not_occupiedBlock_of_axis_gt_upperBound
      (axis := (0 : Fin 2)) hbound hblockFar) hflagpole

/-- For every requested margin there is an arm length whose prospective
critical event is absent from the fixed seed.  This is the quantified form of
“choose the Figure-4 construction sufficiently far east.” -/
theorem exists_seedCriticalClear_ge
    {Label : Type*} [DecidableEq Label]
    (S : System 2 Label) (scale : ℕ+) (minimum : ℕ) :
    ∃ repeats : ℕ, minimum ≤ repeats ∧
      ¬CriticalEvent scale ((repeats : ℤ) + 1)
        S.glue.interactionLaw S.seed := by
  rcases Blocks.exists_blockIndex_axis_upperBound S.seed_finite scale
      (0 : Fin 2) with ⟨bound, hbound⟩
  let repeats := max minimum (Int.natAbs bound + 1)
  have hminimum : minimum ≤ repeats := by
    exact Nat.le_max_left _ _
  have habs : bound ≤ (Int.natAbs bound : ℤ) := Int.le_natAbs
  have hnat : Int.natAbs bound + 1 ≤ repeats := by
    exact Nat.le_max_right _ _
  have hnatCast : ((Int.natAbs bound + 1 : ℕ) : ℤ) ≤
      (repeats : ℤ) := by
    exact_mod_cast hnat
  have hfar : bound < (repeats : ℤ) := by omega
  exact ⟨repeats, hminimum,
    not_seedCriticalEvent_of_blockBound S scale hbound hfar⟩

/-- At a long equal-arm column, every lower port block is non-origin.  The
existing unequal-arm lemma carries an irrelevant gap premise, so the equal
case is recorded separately. -/
theorem lowerExitFamily_ne_origin_equal {repeats : ℕ}
    (hmargin : 2 ≤ repeats) {p : Geometry.Position 2}
    (hp : lowerExitFamily repeats p) :
    p ≠ Geometry.Position.origin := by
  rcases hp with rfl | rfl <;>
    intro heq <;>
    have hx := congrFun heq 0 <;>
    simp [missingLower, Geometry.Position.origin] at hx <;> omega

/-- The first critical placement is confined to the two center rows/columns
or the flagpole block, so it cannot modify the canonical upper-arm block at
row `3`.  This is the exact block-level rollback fact hidden by the spatial
separation in Figure 5. -/
theorem CriticalStepData.child_block_ne_topArm
    {Label : Type*} [DecidableEq Label] {S : System 2 Label}
    {scale : ℕ+} {repeats : ℕ} {before : S.State}
    {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData S scale ((repeats : ℤ) + 1)
      before placement enabled) :
    Blocks.blockIndex scale placement.position ≠ point (repeats : ℤ) 3 := by
  intro htop
  rcases data.child_inCriticalReplayRegion with hcollar | hflagpole
  · rcases hcollar with ⟨y, hlower, hupper, hwest | heast⟩
    · have hy := congrFun (hwest.symm.trans htop) 1
      simp at hy
      omega
    · have hx := congrFun (heast.symm.trans htop) 0
      simp at hx
  · have hy := congrFun (hflagpole.symm.trans htop) 1
    simp at hy

/-- Symmetric lower-arm rollback block. -/
theorem CriticalStepData.child_block_ne_bottomArm
    {Label : Type*} [DecidableEq Label] {S : System 2 Label}
    {scale : ℕ+} {repeats : ℕ} {before : S.State}
    {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData S scale ((repeats : ℤ) + 1)
      before placement enabled) :
    Blocks.blockIndex scale placement.position ≠
      point (repeats : ℤ) (-3) := by
  intro hbottom
  rcases data.child_inCriticalReplayRegion with hcollar | hflagpole
  · rcases hcollar with ⟨y, hlower, hupper, hwest | heast⟩
    · have hy := congrFun (hwest.symm.trans hbottom) 1
      simp at hy
      omega
    · have hx := congrFun (heast.symm.trans hbottom) 0
      simp at hx
  · have hy := congrFun (hflagpole.symm.trans hbottom) 1
    simp at hy

/-- A critical placement outside a canonical target block leaves that
block's decoded value literally unchanged.  This is block locality plus the
Euclidean address partition; it does not assume a global one-target-tile
simulation step. -/
theorem CriticalStepData.represented_eq_before_of_child_block_ne
    {Label : Type*} [DecidableEq Label] {S : System 2 Label}
    {scale : ℕ+} {column : ℤ} {before : S.State}
    {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData S scale column before placement enabled)
    (R : Blocks.Representation 2 2 scale
      (TileType 2 (GluePort Label)) (TileType 2 (GluePort Glue)))
    (q : Geometry.Position 2)
    (hblock : Blocks.blockIndex scale placement.position ≠ q) :
    R.represented (Blocks.SliceEmbedding.sameDimension 2) data.after.1 q =
      R.represented (Blocks.SliceEmbedding.sameDimension 2) before.1 q := by
  change R.decode (Blocks.extract scale data.after.1 q) =
    R.decode (Blocks.extract scale before.1 q)
  rw [CriticalStepData.after, S.attachState_val]
  rw [Blocks.extract_place_of_blockIndex_ne scale before.1
    placement.position placement.tile q hblock]

/-- If both equal arm backbones are present but the represented flagpole cell
is absent, validity leaves exactly the two pre-flagpole tail stages.  This is
the formal predecessor classification behind the first three panels of
Figure 4. -/
theorem Shape.preFlagpole_of_backbones_of_flagpole_vacant
    {shape : Shape} {repeats : ℕ} (hvalid : shape.Valid)
    (hbackbones : shape.top.HasBackbone repeats ∧
      shape.bottom.HasBackbone repeats)
    (hvacant : point ((repeats : ℤ) + 2) 0 ∉
      (shapeAssembly shape).support) :
    shape.PreFlagpole repeats := by
  refine ⟨hbackbones.1, hbackbones.2, ?_⟩
  cases htail : shape.tail with
  | absent => exact Or.inl rfl
  | key actual =>
      simp only [Shape.Valid, htail] at hvalid
      have hactualBackbone : shape.top.HasBackbone actual := by
        rw [hvalid.1]
        simp [Branch.HasBackbone]
      have hactual : actual = repeats :=
        hactualBackbone.unique hbackbones.1
      subst actual
      exact Or.inr rfl
  | pole actual =>
      simp only [Shape.Valid, htail] at hvalid
      have hactualBackbone : shape.top.HasBackbone actual := by
        rw [hvalid.1]
        simp [Branch.HasBackbone]
      have hactual : actual = repeats :=
        hactualBackbone.unique hbackbones.1
      subst actual
      have htailValue : tailValue shape.tail
          (point ((repeats : ℤ) + 2) 0) = some .flagpole := by
        simp [htail, tailValue]
      have hrole := roleAt_eq_some_of_tailValue htailValue
      apply (hvacant ?_).elim
      change (roleAt shape (point ((repeats : ℤ) + 2) 0)).map tile ≠ none
      simp [hrole]
  | flag actual =>
      simp only [Shape.Valid, htail] at hvalid
      have hactualBackbone : shape.top.HasBackbone actual := by
        rw [hvalid.1]
        simp [Branch.HasBackbone]
      have hactual : actual = repeats :=
        hactualBackbone.unique hbackbones.1
      subst actual
      have htailValue : tailValue shape.tail
          (point ((repeats : ℤ) + 2) 0) = some .flagpole := by
        simp [htail, tailValue]
      have hrole := roleAt_eq_some_of_tailValue htailValue
      apply (hvacant ?_).elim
      change (roleAt shape (point ((repeats : ℤ) + 2) 0)).map tile ≠ none
      simp [hrole]

/-- Production semantics and clean mapping force both completed target arms
in the decoded successor of the first physical critical event.  The box
branch uses its two actual external port bonds; the flagpole branch uses its
actual occupied flagpole macroblock. -/
theorem CoveredFirstCriticalRun.after_hasBackbones
    {Label : Type*} [DecidableEq Label]
    {S : System 2 Label} {scale : ℕ+} {repeats : ℕ}
    {R : Blocks.Representation 2 2 scale
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort Glue))}
    (data : CoveredFirstCriticalRun S scale repeats R)
    (core : Tile.Simulation.ProductionCore R
      (Blocks.SliceEmbedding.sameDimension 2) S Witness.T18.system)
    (hmargin : 2 ≤ repeats) :
    ∃ shape : Shape, ShapeReachable shape ∧
      R.represented (Blocks.SliceEmbedding.sameDimension 2)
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
  rcases exists_reachableShape_of_productionCore core data.emptyUndefined
      hafterProducible hafterSupportFinite with
    ⟨shape, hreachable, hshapeRaw⟩
  have hdecodedSub := R.represented_mono
    (Blocks.SliceEmbedding.sameDimension 2)
    (data.critical.trailing_run.isSubconfiguration S)
  rw [hshapeRaw, data.represented_final] at hdecodedSub
  have hclean := core.clean data.critical.step.after hafterProducible
  change Blocks.MapsCleanlyTo scale
    (Blocks.SliceEmbedding.sameDimension 2) data.critical.step.after.1
      (R.represented (Blocks.SliceEmbedding.sameDimension 2)
        data.critical.step.after.1) at hclean
  have hbackbones : shape.top.HasBackbone repeats ∧
      shape.bottom.HasBackbone repeats := by
    rcases data.critical.step.critical_after with hbox | hflagpole
    · rcases hbox with
        ⟨northCell, southCell, hnorth, hsouth, _hpath⟩
      rcases northPort_externalBlock hnorth with
        ⟨northBlock, hnorthFamily, hnorthOccupied⟩
      rcases southPort_externalBlock hsouth with
        ⟨southBlock, hsouthFamily, hsouthOccupied⟩
      have hnorthNear :=
        Blocks.MapsCleanlyTo.nearRepresented_of_occupiedBlock hclean
          (upperExitFamily_ne_origin hmargin hnorthFamily) hnorthOccupied
      have hsouthNear :=
        Blocks.MapsCleanlyTo.nearRepresented_of_occupiedBlock hclean
          (lowerExitFamily_ne_origin_equal hmargin hsouthFamily)
          hsouthOccupied
      rcases hnorthNear with ⟨northWitness, hnorthSupport, hnorthFace⟩
      rcases hsouthNear with ⟨southWitness, hsouthSupport, hsouthFace⟩
      have hnorthFace' : Blocks.WithinOneFace northBlock northWitness := by
        simpa using hnorthFace
      have hsouthFace' : Blocks.WithinOneFace southBlock southWitness := by
        simpa using hsouthFace
      rw [hshapeRaw] at hnorthSupport hsouthSupport
      exact ⟨
        Tile.Negative.Shape.topBackbone_of_upperPortWitness
          hmargin hreachable.valid hdecodedSub hnorthFamily
          hnorthSupport hnorthFace',
        Tile.Negative.Shape.bottomBackbone_of_lowerPortWitness
          hmargin hreachable.valid hdecodedSub hsouthFamily
          hsouthSupport hsouthFace'⟩
    · have hflagpole' : Blocks.OccupiedBlock scale
          data.critical.step.after.1
          (point ((repeats : ℤ) + 2) 0) := by
        unfold FlagpoleBlockOccupied at hflagpole
        have hx : (repeats : ℤ) + 1 + 1 = (repeats : ℤ) + 2 := by omega
        rw [hx] at hflagpole
        exact hflagpole
      have hnonorigin : point ((repeats : ℤ) + 2) 0 ≠
          Geometry.Position.origin := by
        intro heq
        have hx := congrFun heq 0
        simp [Geometry.Position.origin] at hx
        omega
      have hnear :=
        Blocks.MapsCleanlyTo.nearRepresented_of_occupiedBlock hclean
          hnonorigin hflagpole'
      rcases hnear with ⟨witness, hwitnessSupport, hwitnessFace⟩
      have hwitnessFace' : Blocks.WithinOneFace
          (point ((repeats : ℤ) + 2) 0) witness := by
        simpa using hwitnessFace
      rw [hshapeRaw] at hwitnessSupport
      exact Tile.Negative.Shape.backbones_of_flagpoleBlockWitness
        hreachable.valid hdecodedSub hwitnessSupport hwitnessFace'
  exact ⟨shape, hreachable, hshapeRaw, hbackbones⟩

/-- The arm core rolls back across the first critical source placement, and
first-event minimality rules out the flagpole and flag tail stages.  Thus the
decoded predecessor is exactly a `PreFlagpole` normal form, which is the
target-side hypothesis consumed by the window and elimination layers. -/
theorem CoveredFirstCriticalRun.before_isPreFlagpole
    {Label : Type*} [DecidableEq Label]
    {S : System 2 Label} {scale : ℕ+} {repeats : ℕ}
    {R : Blocks.Representation 2 2 scale
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort Glue))}
    (data : CoveredFirstCriticalRun S scale repeats R)
    (core : Tile.Simulation.ProductionCore R
      (Blocks.SliceEmbedding.sameDimension 2) S Witness.T18.system)
    (hmargin : 2 ≤ repeats) :
    ∃ shape : Shape, ShapeReachable shape ∧
      R.represented (Blocks.SliceEmbedding.sameDimension 2)
          data.critical.before.1 = shapeAssembly shape ∧
        shape.PreFlagpole repeats := by
  rcases Tile.Negative.CoveredFirstCriticalRun.after_hasBackbones
      data core hmargin with
    ⟨afterShape, hafterReachable, hafterRaw, hafterBackbones⟩
  have hbeforeFinite : S.FiniteProduces S.seedState data.critical.before :=
    data.critical.leading_run.toFiniteProduces S
  have hbeforeProducible : S.Producible data.critical.before :=
    hbeforeFinite.toProduces S
  have hbeforeSupportFinite : data.critical.before.1.support.Finite :=
    hbeforeFinite.finite_support_of_seed S
  rcases exists_reachableShape_of_productionCore core data.emptyUndefined
      hbeforeProducible hbeforeSupportFinite with
    ⟨beforeShape, hbeforeReachable, hbeforeRaw⟩
  have hsourceBeforeAfter :=
    (S.canAttach_oneStep data.critical.before
      data.critical.placement.position data.critical.placement.tile
      data.critical.enabled).isSubconfiguration S
  have hdecodedBeforeAfter := R.represented_mono
    (Blocks.SliceEmbedding.sameDimension 2) hsourceBeforeAfter
  change Configuration.IsSubconfiguration
    (R.represented (Blocks.SliceEmbedding.sameDimension 2)
      data.critical.before.1)
    (R.represented (Blocks.SliceEmbedding.sameDimension 2)
      data.critical.step.after.1) at hdecodedBeforeAfter
  rw [hbeforeRaw, hafterRaw] at hdecodedBeforeAfter
  have hsourceBeforeFinal := hsourceBeforeAfter.trans
    (data.critical.trailing_run.isSubconfiguration S)
  have hdecodedBeforeFinal := R.represented_mono
    (Blocks.SliceEmbedding.sameDimension 2) hsourceBeforeFinal
  rw [hbeforeRaw, data.represented_final] at hdecodedBeforeFinal
  have hpositive : 1 ≤ repeats := by omega
  have hafterTopValue :=
    Branch.topArmRepeat_at_of_hasBackbone hpositive hafterBackbones.1
  have hafterTopRole := roleAt_eq_some_of_topValue
    (shape := afterShape) hafterTopValue
  have htopUnchanged :=
    Tile.Negative.CriticalStepData.represented_eq_before_of_child_block_ne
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
  have hafterBottomValue :=
    Branch.bottomArmRepeat_at_of_hasBackbone hpositive hafterBackbones.2
  have hafterBottomRole := roleAt_eq_some_of_bottomValue
    (shape := afterShape) hafterBottomValue
  have hbottomUnchanged :=
    Tile.Negative.CriticalStepData.represented_eq_before_of_child_block_ne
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
  have hflagpolePhysicallyVacant : ¬Blocks.OccupiedBlock scale
      data.critical.before.1 (point ((repeats : ℤ) + 2) 0) := by
    intro hoccupied
    apply data.critical.step.not_before
    apply Or.inr
    unfold FlagpoleBlockOccupied
    have hx : (repeats : ℤ) + 1 + 1 = (repeats : ℤ) + 2 := by omega
    rw [hx]
    exact hoccupied
  have hflagpoleRepresentedVacant : point ((repeats : ℤ) + 2) 0 ∉
      (shapeAssembly beforeShape).support := by
    intro hrepresented
    have hrepresented' : point ((repeats : ℤ) + 2) 0 ∈
        (R.represented (Blocks.SliceEmbedding.sameDimension 2)
          data.critical.before.1).support := by
      rw [hbeforeRaw]
      exact hrepresented
    have hoccupied := R.occupiedBlock_of_mem_represented_support
      (Blocks.SliceEmbedding.sameDimension 2) data.critical.before.1
      data.emptyUndefined hrepresented'
    exact hflagpolePhysicallyVacant (by simpa using hoccupied)
  have hpreFlagpole :=
    Tile.Negative.Shape.preFlagpole_of_backbones_of_flagpole_vacant
      hbeforeReachable.valid
      ⟨hbeforeTopBackbone, hbeforeBottomBackbone⟩
      hflagpoleRepresentedVacant
  exact ⟨beforeShape, hbeforeReachable, hbeforeRaw, hpreFlagpole⟩

/-- ProductionCore selects a finite seed-to-flagged run and its exact first
critical transition, provided the chosen far-east event is absent from the
fixed seed. -/
theorem coveredFirstCriticalRun_of_productionCore
    {Label : Type*} [DecidableEq Label]
    (S : System 2 Label) (scale : ℕ+)
    (R : Blocks.Representation 2 2 scale
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort Glue)))
    (core : Tile.Simulation.ProductionCore R
      (Blocks.SliceEmbedding.sameDimension 2) S Witness.T18.system)
    (htemperature : S.TemperatureOne) (repeats : ℕ)
    (hseed : ¬CriticalEvent scale ((repeats : ℤ) + 1)
      S.glue.interactionLaw S.seed) :
    Nonempty (CoveredFirstCriticalRun S scale repeats R) := by
  rcases exists_equalFlaggedState repeats with
    ⟨targetState, htargetFinite, htargetRaw⟩
  have htargetProducible : Witness.T18.system.Producible targetState :=
    htargetFinite.toProduces Witness.T18.system
  rcases core.complete targetState htargetProducible with
    ⟨final, hfinalProducible, hrepresentedFinal⟩
  have htargetSupportFinite : targetState.1.support.Finite :=
    htargetFinite.finite_support_of_seed Witness.T18.system
  have hrepresentedSupportFinite :
      (R.represented (Blocks.SliceEmbedding.sameDimension 2)
        final.1).support.Finite := by
    rw [hrepresentedFinal]
    exact htargetSupportFinite
  have hfinalClean := core.clean final hfinalProducible
  have hfinalSupportFinite : final.1.support.Finite := by
    unfold Blocks.Representation.MapsCleanly at hfinalClean
    exact Blocks.finite_support_of_mapsCleanlyTo hfinalClean
      hrepresentedSupportFinite
  have hfinalFinite : S.FiniteProduces S.seedState final :=
    hfinalProducible.toFiniteProduces_of_finite_result S hfinalSupportFinite
  rcases ATAM.System.PlacementRun.exists_of_finiteProduces S hfinalFinite with
    ⟨placements, run⟩
  have hempty : R.EmptyUndefined :=
    R.emptyUndefined_of_finite_supports
      (Blocks.SliceEmbedding.sameDimension 2) final.1
      hfinalSupportFinite hrepresentedSupportFinite
  have hflagpoleRepresented : point ((repeats : ℤ) + 2) 0 ∈
      (R.represented (Blocks.SliceEmbedding.sameDimension 2)
        final.1).support := by
    rw [hrepresentedFinal, htargetRaw]
    exact flagpole_mem_equalFlaggedShape repeats
  have hflagpoleOccupied : FlagpoleBlockOccupied scale
      ((repeats : ℤ) + 1) final.1 := by
    unfold FlagpoleBlockOccupied
    have hoccupied := R.occupiedBlock_of_mem_represented_support
      (Blocks.SliceEmbedding.sameDimension 2) final.1 hempty
      hflagpoleRepresented
    have hx : (repeats : ℤ) + 2 = (repeats : ℤ) + 1 + 1 := by omega
    rw [← hx]
    exact hoccupied
  rcases firstCriticalRunData_of_placementRun S htemperature scale
      ((repeats : ℤ) + 1) run hseed (Or.inr hflagpoleOccupied) with
    ⟨critical, hcriticalFinal⟩
  have hcriticalProducible : S.Producible critical.final := by
    rw [hcriticalFinal]
    exact hfinalProducible
  have hcriticalRepresented :
      R.represented (Blocks.SliceEmbedding.sameDimension 2)
          critical.final.1 = shapeAssembly (equalFlaggedShape repeats) := by
    rw [hcriticalFinal]
    exact hrepresentedFinal.trans htargetRaw
  exact ⟨{
    critical := critical
    final_producible := hcriticalProducible
    represented_final := hcriticalRepresented
    emptyUndefined := hempty
  }⟩

/-- Production coverage supplies a first-critical run at an arbitrarily large
arm length.  Finiteness of the simulator seed discharges the only clearance
hypothesis of `coveredFirstCriticalRun_of_productionCore`; no diagram-relative
placement convention is assumed. -/
theorem exists_coveredFirstCriticalRun_ge
    {Label : Type*} [DecidableEq Label]
    (S : System 2 Label) (scale : ℕ+)
    (R : Blocks.Representation 2 2 scale
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort Glue)))
    (core : Tile.Simulation.ProductionCore R
      (Blocks.SliceEmbedding.sameDimension 2) S Witness.T18.system)
    (htemperature : S.TemperatureOne) (minimum : ℕ) :
    ∃ repeats : ℕ, minimum ≤ repeats ∧
      Nonempty (CoveredFirstCriticalRun S scale repeats R) := by
  rcases exists_seedCriticalClear_ge S scale minimum with
    ⟨repeats, hminimum, hseed⟩
  exact ⟨repeats, hminimum,
    coveredFirstCriticalRun_of_productionCore S scale R core htemperature
      repeats hseed⟩

end Negative
end Tile
