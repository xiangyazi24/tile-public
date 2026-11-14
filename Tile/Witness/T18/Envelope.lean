/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Witness.T18.Production
public import Tile.Blocks.Clean
public import Mathlib.Tactic.FinCases

@[expose] public section


/-!
# Figure-4 target envelopes

This file extracts the geometric facts later used by the negative proof from
the exact `Shape` normal form.  It contains no simulator assumptions.  In
particular, the central "empty corridor" is a theorem about target support,
not a fact read from Figure 4.
-/

namespace Tile
namespace Witness
namespace T18

/-- A branch has completed its vertical stem and chosen the arm frontier at
column `repeats + 1`.  The finger may be absent or partially/completely grown. -/
def Branch.HasBackbone : Branch → ℕ → Prop
  | .open actual, expected
  | .turn actual, expected
  | .mid actual, expected
  | .tip actual, expected => actual = expected
  | _, _ => False

/-- Target normal forms possible immediately before the critical simulator
event: both arm backbones have the same chosen length, and the flagpole has
not yet appeared.  A decoded keystone is allowed. -/
def Shape.PreFlagpole (shape : Shape) (repeats : ℕ) : Prop :=
  shape.top.HasBackbone repeats ∧
    shape.bottom.HasBackbone repeats ∧
      (shape.tail = .absent ∨ shape.tail = .key repeats)

/-- A target prefix whose two independently chosen arm backbones have fixed
lengths and whose cooperative tail has not started.  The fingers may be at
any of their four finite control stages. -/
def Shape.NoTailBackbones (shape : Shape) (top bottom : ℕ) : Prop :=
  shape.top.HasBackbone top ∧
    shape.bottom.HasBackbone bottom ∧
      shape.tail = .absent

/-- A branch control state determines its chosen repeat count uniquely. -/
theorem Branch.HasBackbone.unique {branch : Branch} {first second : ℕ}
    (hfirst : branch.HasBackbone first)
    (hsecond : branch.HasBackbone second) : first = second := by
  cases branch <;>
    simp [Branch.HasBackbone] at hfirst hsecond <;>
    omega

/-- A valid shape carrying unequal fixed backbones cannot contain any member
of the cooperative tail. -/
theorem Shape.tail_eq_absent_of_unequal_backbones
    {shape : Shape} {top bottom : ℕ} (hvalid : shape.Valid)
    (htop : shape.top.HasBackbone top)
    (hbottom : shape.bottom.HasBackbone bottom) (hne : top ≠ bottom) :
    shape.tail = .absent := by
  rcases shape with ⟨topBranch, bottomBranch, tail⟩
  cases tail with
  | absent => rfl
  | key n | pole n | flag n =>
      simp only [Shape.Valid] at hvalid
      rcases hvalid with ⟨rfl, rfl⟩
      exact (hne (htop.unique hbottom)).elim

/-- Validity supplies the no-tail field once the two stored backbone lengths
are unequal. -/
theorem Shape.noTailBackbones_of_valid
    {shape : Shape} {top bottom : ℕ} (hvalid : shape.Valid)
    (htop : shape.top.HasBackbone top)
    (hbottom : shape.bottom.HasBackbone bottom) (hne : top ≠ bottom) :
    shape.NoTailBackbones top bottom :=
  ⟨htop, hbottom,
    shape.tail_eq_absent_of_unequal_backbones hvalid htop hbottom hne⟩

/-- The exact coordinate envelope of every no-tail prefix with the indicated
upper and lower arm lengths.  It consists of the seven-cell launcher column,
the two finite horizontal lanes, and the two three-cell finger columns. -/
def unequalArmEnvelope (top bottom : ℕ)
    (p : Geometry.Position 2) : Prop :=
  (p 0 = 0 ∧ -3 ≤ p 1 ∧ p 1 ≤ 3) ∨
    (1 ≤ p 0 ∧ p 0 ≤ (top : ℤ) ∧ p 1 = 3) ∨
      (1 ≤ p 0 ∧ p 0 ≤ (bottom : ℤ) ∧ p 1 = -3) ∨
        (p 0 = (top : ℤ) + 1 ∧ 1 ≤ p 1 ∧ p 1 ≤ 3) ∨
          (p 0 = (bottom : ℤ) + 1 ∧ -3 ≤ p 1 ∧ p 1 ≤ -1)

/-- The target coordinate one row above the prospective keystone of the
short lower arm. -/
def missingUpper (short : ℕ) : Geometry.Position 2 :=
  point ((short : ℤ) + 1) 1

/-- The target coordinate one row below the prospective keystone of the long
upper arm. -/
def missingLower (long : ℕ) : Geometry.Position 2 :=
  point ((long : ℤ) + 1) (-1)

/-- Both north-port columns of the shortened prospective keystone box. -/
def upperExitFamily (short : ℕ) (p : Geometry.Position 2) : Prop :=
  p = point (short : ℤ) 1 ∨ p = missingUpper short

/-- Both south-port columns of the original prospective keystone box. -/
def lowerExitFamily (long : ℕ) (p : Geometry.Position 2) : Prop :=
  p = point (long : ℤ) (-1) ∨ p = missingLower long

/-- The two possible normalized locations of a first physical placement in
the flagpole macroblock after unequal-arm pumping. -/
def tailExitFamily (top bottom : ℕ) (p : Geometry.Position 2) : Prop :=
  p = point ((top : ℤ) + 2) 0 ∨
    p = point ((bottom : ℤ) + 2) 0

/-- A finite-coordinate superset of every pre-flagpole target support.  It
contains the two arm lanes, the seed column, and the entire possible finger /
keystone column. -/
def criticalEnvelope (repeats : ℕ) (p : Geometry.Position 2) : Prop :=
  p = point 0 0 ∨
    (p 0 = 0 ∧ -3 ≤ p 1 ∧ p 1 ≤ 3) ∨
    (1 ≤ p 0 ∧ p 0 ≤ (repeats : ℤ) ∧ (p 1 = 3 ∨ p 1 = -3)) ∨
    (p 0 = (repeats : ℤ) + 1 ∧ -3 ≤ p 1 ∧ p 1 ≤ 3)

/-- Coordinate envelope for the completed equal-arm target.  It extends the
pre-flagpole envelope by exactly the flagpole and terminal flag cells.  This
is deliberately a coarse support bound: later local arguments intersect it
with a one-face neighborhood instead of inspecting Figure 4. -/
def flaggedEnvelope (repeats : ℕ) (p : Geometry.Position 2) : Prop :=
  criticalEnvelope repeats p ∨
    p = point ((repeats : ℤ) + 2) 0 ∨
      p = point ((repeats : ℤ) + 3) 0

private theorem topArmValue_mem_criticalEnvelope (repeats : ℕ)
    {p : Geometry.Position 2} {role : Role}
    (hvalue : topArmValue repeats p = some role) :
    criticalEnvelope repeats p := by
  unfold topArmValue at hvalue
  split_ifs at hvalue with hone htwo hthree hrepeat
  · subst p
    simp [criticalEnvelope]
  · subst p
    simp [criticalEnvelope]
  · subst p
    simp [criticalEnvelope]
  · right
    right
    left
    exact ⟨hrepeat.2.1, hrepeat.2.2, Or.inl hrepeat.1⟩

private theorem bottomArmValue_mem_criticalEnvelope (repeats : ℕ)
    {p : Geometry.Position 2} {role : Role}
    (hvalue : bottomArmValue repeats p = some role) :
    criticalEnvelope repeats p := by
  unfold bottomArmValue at hvalue
  split_ifs at hvalue with hone htwo hthree hrepeat
  · subst p
    simp [criticalEnvelope]
  · subst p
    simp [criticalEnvelope]
  · subst p
    simp [criticalEnvelope]
  · right
    right
    left
    exact ⟨hrepeat.2.1, hrepeat.2.2, Or.inr hrepeat.1⟩

private theorem topValue_mem_criticalEnvelope {branch : Branch} {repeats : ℕ}
    {p : Geometry.Position 2} {role : Role}
    (hbackbone : branch.HasBackbone repeats)
    (hvalue : topValue branch p = some role) :
    criticalEnvelope repeats p := by
  cases branch with
  | start | stem0 | stem1 => simp [Branch.HasBackbone] at hbackbone
  | «open» actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      exact topArmValue_mem_criticalEnvelope repeats hvalue
  | turn actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [topValue] at hvalue
      split_ifs at hvalue with hfinger
      · subst p
        simp [criticalEnvelope]
      · exact topArmValue_mem_criticalEnvelope repeats hvalue
  | mid actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [topValue] at hvalue
      split_ifs at hvalue with hmid hturn
      · subst p
        simp [criticalEnvelope]
      · subst p
        simp [criticalEnvelope]
      · exact topArmValue_mem_criticalEnvelope repeats hvalue
  | tip actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [topValue] at hvalue
      split_ifs at hvalue with htip hmid hturn
      · subst p
        simp [criticalEnvelope]
      · subst p
        simp [criticalEnvelope]
      · subst p
        simp [criticalEnvelope]
      · exact topArmValue_mem_criticalEnvelope repeats hvalue

private theorem bottomValue_mem_criticalEnvelope {branch : Branch}
    {repeats : ℕ} {p : Geometry.Position 2} {role : Role}
    (hbackbone : branch.HasBackbone repeats)
    (hvalue : bottomValue branch p = some role) :
    criticalEnvelope repeats p := by
  cases branch with
  | start | stem0 | stem1 => simp [Branch.HasBackbone] at hbackbone
  | «open» actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      exact bottomArmValue_mem_criticalEnvelope repeats hvalue
  | turn actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [bottomValue] at hvalue
      split_ifs at hvalue with hfinger
      · subst p
        simp [criticalEnvelope]
      · exact bottomArmValue_mem_criticalEnvelope repeats hvalue
  | mid actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [bottomValue] at hvalue
      split_ifs at hvalue with hmid hturn
      · subst p
        simp [criticalEnvelope]
      · subst p
        simp [criticalEnvelope]
      · exact bottomArmValue_mem_criticalEnvelope repeats hvalue
  | tip actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [bottomValue] at hvalue
      split_ifs at hvalue with htip hmid hturn
      · subst p
        simp [criticalEnvelope]
      · subst p
        simp [criticalEnvelope]
      · subst p
        simp [criticalEnvelope]
      · exact bottomArmValue_mem_criticalEnvelope repeats hvalue

private theorem topValue_mem_unequalArmEnvelope {branch : Branch}
    {top bottom : ℕ} {p : Geometry.Position 2} {role : Role}
    (hbackbone : branch.HasBackbone top)
    (hvalue : topValue branch p = some role) :
    unequalArmEnvelope top bottom p := by
  cases branch with
  | start | stem0 | stem1 => simp [Branch.HasBackbone] at hbackbone
  | «open» actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [topValue] at hvalue
      unfold topArmValue at hvalue
      split_ifs at hvalue with hone htwo hthree hrepeat
      · subst p
        simp [unequalArmEnvelope]
      · subst p
        simp [unequalArmEnvelope]
      · subst p
        simp [unequalArmEnvelope]
      · exact Or.inr (Or.inl ⟨hrepeat.2.1, hrepeat.2.2, hrepeat.1⟩)
  | turn actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [topValue] at hvalue
      split_ifs at hvalue with hfinger
      · subst p
        simp [unequalArmEnvelope]
      · unfold topArmValue at hvalue
        split_ifs at hvalue with hone htwo hthree hrepeat
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · exact Or.inr (Or.inl ⟨hrepeat.2.1, hrepeat.2.2, hrepeat.1⟩)
  | mid actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [topValue] at hvalue
      split_ifs at hvalue with hmid hturn
      · subst p
        simp [unequalArmEnvelope]
      · subst p
        simp [unequalArmEnvelope]
      · unfold topArmValue at hvalue
        split_ifs at hvalue with hone htwo hthree hrepeat
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · exact Or.inr (Or.inl ⟨hrepeat.2.1, hrepeat.2.2, hrepeat.1⟩)
  | tip actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [topValue] at hvalue
      split_ifs at hvalue with htip hmid hturn
      · subst p
        simp [unequalArmEnvelope]
      · subst p
        simp [unequalArmEnvelope]
      · subst p
        simp [unequalArmEnvelope]
      · unfold topArmValue at hvalue
        split_ifs at hvalue with hone htwo hthree hrepeat
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · exact Or.inr (Or.inl ⟨hrepeat.2.1, hrepeat.2.2, hrepeat.1⟩)

private theorem bottomValue_mem_unequalArmEnvelope {branch : Branch}
    {top bottom : ℕ} {p : Geometry.Position 2} {role : Role}
    (hbackbone : branch.HasBackbone bottom)
    (hvalue : bottomValue branch p = some role) :
    unequalArmEnvelope top bottom p := by
  cases branch with
  | start | stem0 | stem1 => simp [Branch.HasBackbone] at hbackbone
  | «open» actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [bottomValue] at hvalue
      unfold bottomArmValue at hvalue
      split_ifs at hvalue with hone htwo hthree hrepeat
      · subst p
        simp [unequalArmEnvelope]
      · subst p
        simp [unequalArmEnvelope]
      · subst p
        simp [unequalArmEnvelope]
      · exact Or.inr (Or.inr (Or.inl
          ⟨hrepeat.2.1, hrepeat.2.2, hrepeat.1⟩))
  | turn actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [bottomValue] at hvalue
      split_ifs at hvalue with hfinger
      · subst p
        simp [unequalArmEnvelope]
      · unfold bottomArmValue at hvalue
        split_ifs at hvalue with hone htwo hthree hrepeat
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · exact Or.inr (Or.inr (Or.inl
            ⟨hrepeat.2.1, hrepeat.2.2, hrepeat.1⟩))
  | mid actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [bottomValue] at hvalue
      split_ifs at hvalue with hmid hturn
      · subst p
        simp [unequalArmEnvelope]
      · subst p
        simp [unequalArmEnvelope]
      · unfold bottomArmValue at hvalue
        split_ifs at hvalue with hone htwo hthree hrepeat
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · exact Or.inr (Or.inr (Or.inl
            ⟨hrepeat.2.1, hrepeat.2.2, hrepeat.1⟩))
  | tip actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [bottomValue] at hvalue
      split_ifs at hvalue with htip hmid hturn
      · subst p
        simp [unequalArmEnvelope]
      · subst p
        simp [unequalArmEnvelope]
      · subst p
        simp [unequalArmEnvelope]
      · unfold bottomArmValue at hvalue
        split_ifs at hvalue with hone htwo hthree hrepeat
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · exact Or.inr (Or.inr (Or.inl
            ⟨hrepeat.2.1, hrepeat.2.2, hrepeat.1⟩))

/-- Every target tile in a no-tail unequal-backbone prefix belongs to the
explicit six-piece envelope. -/
theorem Shape.NoTailBackbones.support_subset_unequalArmEnvelope
    {shape : Shape} {top bottom : ℕ}
    (hshape : shape.NoTailBackbones top bottom)
    {p : Geometry.Position 2} (hoccupied : p ∈ (shapeAssembly shape).support) :
    unequalArmEnvelope top bottom p := by
  change (roleAt shape p).map tile ≠ none at hoccupied
  cases hrole : roleAt shape p with
  | none => simp [hrole] at hoccupied
  | some role =>
      by_cases horigin : p = Geometry.Position.origin
      · subst p
        exact Or.inl ⟨rfl, by simp, by simp⟩
      · simp only [roleAt, horigin, ↓reduceIte] at hrole
        cases htop : topValue shape.top p with
        | some topRole =>
            exact topValue_mem_unequalArmEnvelope hshape.1 htop
        | none =>
            simp only [htop] at hrole
            cases hbottom : bottomValue shape.bottom p with
            | some bottomRole =>
                exact bottomValue_mem_unequalArmEnvelope hshape.2.1 hbottom
            | none =>
                simp only [hbottom, hshape.2.2, tailValue] at hrole
                cases hrole

/-- Every occupied target cell before the flagpole lies in the explicit
coordinate envelope. -/
theorem Shape.PreFlagpole.support_subset_criticalEnvelope {shape : Shape}
    {repeats : ℕ} (hshape : shape.PreFlagpole repeats)
    {p : Geometry.Position 2} (hoccupied : p ∈ (shapeAssembly shape).support) :
    criticalEnvelope repeats p := by
  change (roleAt shape p).map tile ≠ none at hoccupied
  cases hrole : roleAt shape p with
  | none => simp [hrole] at hoccupied
  | some role =>
      by_cases horigin : p = Geometry.Position.origin
      · left
        rw [horigin]
        apply funext
        exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
      · simp only [roleAt, horigin, ↓reduceIte] at hrole
        cases htop : topValue shape.top p with
        | some topRole =>
            have hsame : topRole = role := by simpa [htop] using hrole
            subst topRole
            exact topValue_mem_criticalEnvelope hshape.1 htop
        | none =>
            simp only [htop] at hrole
            cases hbottom : bottomValue shape.bottom p with
            | some bottomRole =>
                have hsame : bottomRole = role := by simpa [hbottom] using hrole
                subst bottomRole
                exact bottomValue_mem_criticalEnvelope hshape.2.1 hbottom
            | none =>
                simp only [hbottom] at hrole
                rcases hshape.2.2 with htail | htail
                · rw [htail] at hrole
                  simp [tailValue] at hrole
                · rw [htail] at hrole
                  simp only [tailValue] at hrole
                  split_ifs at hrole with hkey
                  · subst p
                    simp [criticalEnvelope]

/-- Every tile in the completed equal-arm target belongs to the explicit
flagged envelope.  The proof reads the total coordinate functions for the
two arms and the tail; the envelope is therefore a theorem about the target
semantics, not an assumption licensed by the drawing. -/
theorem equalFlagged_support_subset_flaggedEnvelope (repeats : ℕ)
    {p : Geometry.Position 2}
    (hoccupied : p ∈
      (shapeAssembly ⟨.tip repeats, .tip repeats, .flag repeats⟩).support) :
    flaggedEnvelope repeats p := by
  change (roleAt ⟨.tip repeats, .tip repeats, .flag repeats⟩ p).map tile ≠
    none at hoccupied
  cases hrole : roleAt ⟨.tip repeats, .tip repeats, .flag repeats⟩ p with
  | none => simp [hrole] at hoccupied
  | some role =>
      by_cases horigin : p = Geometry.Position.origin
      · left
        left
        rw [horigin]
        apply funext
        exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
      · simp only [roleAt, horigin, ↓reduceIte] at hrole
        cases htop : topValue (.tip repeats) p with
        | some topRole =>
            left
            exact topValue_mem_criticalEnvelope
              (by simp [Branch.HasBackbone]) htop
        | none =>
            simp only [htop] at hrole
            cases hbottom : bottomValue (.tip repeats) p with
            | some bottomRole =>
                left
                exact bottomValue_mem_criticalEnvelope
                  (by simp [Branch.HasBackbone]) hbottom
            | none =>
                simp only [hbottom, tailValue] at hrole
                split_ifs at hrole with hflag hpole hkey
                · exact Or.inr (Or.inr hflag)
                · exact Or.inr (Or.inl hpole)
                · left
                  subst p
                  simp [criticalEnvelope]

/-- Exact four-neighbor expansion of `WithinOneFace` in the two-dimensional
coordinate notation.  This is the finite logical replacement for inspecting
the four squares touching a drawn square. -/
theorem withinOneFace_point_cases {x y : ℤ} {q : Geometry.Position 2}
    (hnear : Blocks.WithinOneFace (point x y) q) :
    q = point x y ∨ q = point (x + 1) y ∨ q = point (x - 1) y ∨
      q = point x (y + 1) ∨ q = point x (y - 1) := by
  rcases hnear with rfl | ⟨direction, rfl⟩
  · exact Or.inl rfl
  · rcases direction with ⟨axis, sign⟩
    fin_cases axis <;> cases sign
    · right
      right
      left
      ext i
      fin_cases i <;>
        simp [Geometry.Position.translate, Geometry.Direction.step,
          Geometry.AxisSign.coefficient] <;> omega
    · right
      left
      ext i
      fin_cases i <;>
        simp [Geometry.Position.translate, Geometry.Direction.step,
          Geometry.AxisSign.coefficient] <;> omega
    · right
      right
      right
      right
      ext i
      fin_cases i <;>
        simp [Geometry.Position.translate, Geometry.Direction.step,
          Geometry.AxisSign.coefficient] <;> omega
    · right
      right
      right
      left
      ext i
      fin_cases i <;>
        simp [Geometry.Position.translate, Geometry.Direction.step,
          Geometry.AxisSign.coefficient] <;> omega

private theorem unequalArmEnvelope_far_from_upperWest
    {top bottom : ℕ} (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top) :
    ∀ q, unequalArmEnvelope top bottom q →
      ¬Blocks.WithinOneFace (point (bottom : ℤ) 1) q := by
  intro q hq hnear
  rcases withinOneFace_point_cases hnear with
      rfl | rfl | rfl | rfl | rfl <;>
    simp only [unequalArmEnvelope, point_zero, point_one] at hq <;>
    rcases hq with hstem | htop | hbottom | htopFinger | hbottomFinger
  all_goals
    rcases ‹_ ∧ _ ∧ _› with ⟨_, _, _⟩ <;> omega

private theorem unequalArmEnvelope_far_from_missingUpper
    {top bottom : ℕ} (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top) :
    ∀ q, unequalArmEnvelope top bottom q →
      ¬Blocks.WithinOneFace (missingUpper bottom) q := by
  intro q hq hnear
  change Blocks.WithinOneFace (point ((bottom : ℤ) + 1) 1) q at hnear
  rcases withinOneFace_point_cases hnear with
      rfl | rfl | rfl | rfl | rfl <;>
    simp only [unequalArmEnvelope, point_zero, point_one] at hq <;>
    rcases hq with hstem | htop | hbottom | htopFinger | hbottomFinger
  all_goals
    rcases ‹_ ∧ _ ∧ _› with ⟨_, _, _⟩ <;> omega

private theorem unequalArmEnvelope_far_from_lowerWest
    {top bottom : ℕ} (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top) :
    ∀ q, unequalArmEnvelope top bottom q →
      ¬Blocks.WithinOneFace (point (top : ℤ) (-1)) q := by
  intro q hq hnear
  rcases withinOneFace_point_cases hnear with
      rfl | rfl | rfl | rfl | rfl <;>
    simp only [unequalArmEnvelope, point_zero, point_one] at hq <;>
    rcases hq with hstem | htop | hbottom | htopFinger | hbottomFinger
  all_goals
    rcases ‹_ ∧ _ ∧ _› with ⟨_, _, _⟩ <;> omega

private theorem unequalArmEnvelope_far_from_missingLower
    {top bottom : ℕ} (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top) :
    ∀ q, unequalArmEnvelope top bottom q →
      ¬Blocks.WithinOneFace (missingLower top) q := by
  intro q hq hnear
  change Blocks.WithinOneFace (point ((top : ℤ) + 1) (-1)) q at hnear
  rcases withinOneFace_point_cases hnear with
      rfl | rfl | rfl | rfl | rfl <;>
    simp only [unequalArmEnvelope, point_zero, point_one] at hq <;>
    rcases hq with hstem | htop | hbottom | htopFinger | hbottomFinger
  all_goals
    rcases ‹_ ∧ _ ∧ _› with ⟨_, _, _⟩ <;> omega

/-- Every member of the two-column upper exit family is farther than one
target-grid face from the complete unequal-arm envelope.  The west-column
case is why the shortened arm needs a two-column launcher margin. -/
theorem unequalArmEnvelope_far_from_upperExitFamily
    {top bottom : ℕ} (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hp : upperExitFamily bottom p) :
    ∀ q, unequalArmEnvelope top bottom q → ¬Blocks.WithinOneFace p q := by
  rcases hp with rfl | rfl
  · exact unequalArmEnvelope_far_from_upperWest hmargin hgap
  · exact unequalArmEnvelope_far_from_missingUpper hmargin hgap

/-- Every member of the two-column lower exit family is farther than one
target-grid face from the complete unequal-arm envelope. -/
theorem unequalArmEnvelope_far_from_lowerExitFamily
    {top bottom : ℕ} (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hp : lowerExitFamily top p) :
    ∀ q, unequalArmEnvelope top bottom q → ¬Blocks.WithinOneFace p q := by
  rcases hp with rfl | rfl
  · exact unequalArmEnvelope_far_from_lowerWest hmargin hgap
  · exact unequalArmEnvelope_far_from_missingLower hmargin hgap

/-- A first flagpole-block placement, whether retained at the long column or
normalized to the short column, is farther than one target-grid face from the
complete unequal-arm envelope. -/
theorem unequalArmEnvelope_far_from_tailExitFamily
    {top bottom : ℕ} (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hp : tailExitFamily top bottom p) :
    ∀ q, unequalArmEnvelope top bottom q → ¬Blocks.WithinOneFace p q := by
  rcases hp with rfl | rfl
  all_goals
    intro q hq hnear
    rcases withinOneFace_point_cases hnear with
        rfl | rfl | rfl | rfl | rfl <;>
      simp only [unequalArmEnvelope, point_zero, point_one] at hq <;>
      rcases hq with hstem | htop | hbottom | htopFinger | hbottomFinger
  all_goals
    rcases ‹_ ∧ _ ∧ _› with ⟨_, _, _⟩ <;> omega

theorem upperExitFamily_ne_origin {bottom : ℕ} (hmargin : 2 ≤ bottom)
    {p : Geometry.Position 2} (hp : upperExitFamily bottom p) :
    p ≠ Geometry.Position.origin := by
  rcases hp with rfl | rfl <;>
    intro heq <;>
    have hx := congrFun heq 0 <;>
    simp [missingUpper, Geometry.Position.origin] at hx <;>
    omega

theorem lowerExitFamily_ne_origin {top bottom : ℕ}
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hp : lowerExitFamily top p) :
    p ≠ Geometry.Position.origin := by
  rcases hp with rfl | rfl <;>
    intro heq <;>
    have hx := congrFun heq 0 <;>
    simp [missingLower, Geometry.Position.origin] at hx <;>
    omega

theorem tailExitFamily_ne_origin {top bottom : ℕ}
    (hmargin : 2 ≤ bottom) {p : Geometry.Position 2}
    (hp : tailExitFamily top bottom p) :
    p ≠ Geometry.Position.origin := by
  rcases hp with rfl | rfl <;>
    intro heq <;>
    have hx := congrFun heq 0 <;>
    simp [Geometry.Position.origin] at hx <;>
    omega

/-- Figure-7 no-neighbor theorem for any no-tail target prefix with the fixed
unequal arm backbones. -/
theorem Shape.NoTailBackbones.no_target_neighbor_exitFamily
    {shape : Shape} {top bottom : ℕ}
    (hshape : shape.NoTailBackbones top bottom)
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2}
    (hp : upperExitFamily bottom p ∨ lowerExitFamily top p) :
    ∀ q, q ∈ (shapeAssembly shape).support →
      ¬Blocks.WithinOneFace p q := by
  intro q hq
  have henvelope := hshape.support_subset_unequalArmEnvelope hq
  rcases hp with hupper | hlower
  · exact unequalArmEnvelope_far_from_upperExitFamily hmargin hgap hupper q
      henvelope
  · exact unequalArmEnvelope_far_from_lowerExitFamily hmargin hgap hlower q
      henvelope

/-- Direct flagpole-event companion to the two port-exit theorem. -/
theorem Shape.NoTailBackbones.no_target_neighbor_tailExitFamily
    {shape : Shape} {top bottom : ℕ}
    (hshape : shape.NoTailBackbones top bottom)
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hp : tailExitFamily top bottom p) :
    ∀ q, q ∈ (shapeAssembly shape).support →
      ¬Blocks.WithinOneFace p q := by
  intro q hq
  exact unequalArmEnvelope_far_from_tailExitFamily hmargin hgap hp q
    (hshape.support_subset_unequalArmEnvelope hq)

/-- No target support lies within one full-grid face of the interior central
moat.  The one-column margins are explicit: the seed stem is west of `x = 2`,
and the possible finger/keystone column is east of `x = repeats - 1`. -/
theorem Shape.PreFlagpole.no_target_neighbor_interiorMoat
    {shape : Shape} {repeats : ℕ} (hshape : shape.PreFlagpole repeats)
    {x y : ℤ} (hwest : 2 ≤ x) (heast : x ≤ (repeats : ℤ) - 1)
    (hbottom : -1 ≤ y) (htop : y ≤ 1) :
    ∀ q, q ∈ (shapeAssembly shape).support →
      ¬Blocks.WithinOneFace (point x y) q := by
  intro q hq hnear
  have henvelope := hshape.support_subset_criticalEnvelope hq
  rcases withinOneFace_point_cases hnear with
      rfl | rfl | rfl | rfl | rfl <;>
    simp only [criticalEnvelope, point_zero, point_one] at henvelope <;>
    rcases henvelope with hseed | hstem | harm | hfinger
  all_goals
    first
    | have := point_eq_point.mp hseed
      omega
    | rcases hstem with ⟨_, _, _⟩
      omega
    | rcases harm with ⟨_, _, hy | hy⟩
      all_goals omega
    | rcases hfinger with ⟨_, _, _⟩
      omega

/-- Two columns east of the possible finger/keystone column, clean fuzz can no
longer be justified by any represented target cell. -/
theorem Shape.PreFlagpole.no_target_neighbor_farEast
    {shape : Shape} {repeats : ℕ} (hshape : shape.PreFlagpole repeats)
    {x y : ℤ} (heast : (repeats : ℤ) + 3 ≤ x) :
    ∀ q, q ∈ (shapeAssembly shape).support →
      ¬Blocks.WithinOneFace (point x y) q := by
  intro q hq hnear
  have henvelope := hshape.support_subset_criticalEnvelope hq
  rcases withinOneFace_point_cases hnear with
      rfl | rfl | rfl | rfl | rfl <;>
    simp only [criticalEnvelope, point_zero, point_one] at henvelope <;>
    rcases henvelope with hseed | hstem | harm | hfinger
  all_goals
    first
    | have := point_eq_point.mp hseed
      omega
    | rcases hstem with ⟨_, _, _⟩
      omega
    | rcases harm with ⟨_, _, _⟩
      omega
    | rcases hfinger with ⟨_, _, _⟩
      omega

/-- Rows two cells above the upper arm lane are outside the full one-face
clean neighborhood. -/
theorem Shape.PreFlagpole.no_target_neighbor_farNorth
    {shape : Shape} {repeats : ℕ} (hshape : shape.PreFlagpole repeats)
    {x y : ℤ} (hnorth : 5 ≤ y) :
    ∀ q, q ∈ (shapeAssembly shape).support →
      ¬Blocks.WithinOneFace (point x y) q := by
  intro q hq hnear
  have henvelope := hshape.support_subset_criticalEnvelope hq
  rcases withinOneFace_point_cases hnear with
      rfl | rfl | rfl | rfl | rfl <;>
    simp only [criticalEnvelope, point_zero, point_one] at henvelope <;>
    rcases henvelope with hseed | hstem | harm | hfinger
  all_goals
    first
    | have := point_eq_point.mp hseed
      omega
    | rcases hstem with ⟨_, _, _⟩
      omega
    | rcases harm with ⟨_, _, hy | hy⟩
      all_goals omega
    | rcases hfinger with ⟨_, _, _⟩
      omega

/-- Rows two cells below the lower arm lane are outside the full one-face
clean neighborhood. -/
theorem Shape.PreFlagpole.no_target_neighbor_farSouth
    {shape : Shape} {repeats : ℕ} (hshape : shape.PreFlagpole repeats)
    {x y : ℤ} (hsouth : y ≤ -5) :
    ∀ q, q ∈ (shapeAssembly shape).support →
      ¬Blocks.WithinOneFace (point x y) q := by
  intro q hq hnear
  have henvelope := hshape.support_subset_criticalEnvelope hq
  rcases withinOneFace_point_cases hnear with
      rfl | rfl | rfl | rfl | rfl <;>
    simp only [criticalEnvelope, point_zero, point_one] at henvelope <;>
    rcases henvelope with hseed | hstem | harm | hfinger
  all_goals
    first
    | have := point_eq_point.mp hseed
      omega
    | rcases hstem with ⟨_, _, _⟩
      omega
    | rcases harm with ⟨_, _, hy | hy⟩
      all_goals omega
    | rcases hfinger with ⟨_, _, _⟩
      omega

end T18
end Witness
end Tile
