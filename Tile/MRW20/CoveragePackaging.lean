/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang

Compiled 2026-11-10 (stage realplane, mw17-sync-check): 48 theorems, axioms propext,
Classical.choice, Quot.sound. four elaboration repairs by the controller.
-/
import Tile.MRW20.SpanRemarkDirected
import Tile.Geometry.RealPlane.AppendixB

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths
open Set

variable {Label : Type*} [DecidableEq Label]

/-! ## Introduction footnote: directed rays, not just finite paths -/

/-- A seed-anchored ray of a directed temperature-one system cannot be fragile.
The witness of FragileRay is a conflict with one finite prefix. -/
theorem not_fragileRay_of_directed
    (S : System 2 Label) (htemperature : S.TemperatureOne)
    (hS : IsDirected S)
    (R : TypedRay 2 S.glue.interactionLaw)
    (hR : ∃ parent, RayAnchored S S.seedState parent R) :
    ¬ FragileRay S R := by
  rintro ⟨β, n, hβ, hc⟩
  obtain ⟨parent, hanch⟩ := hR
  have hprefix : ProduciblePath S (R.prefixPath n) :=
    ⟨parent, rayAnchored_prefixPath hanch n⟩
  exact (not_fragilePath_of_directed S htemperature hS
    (R.prefixPath n) hprefix) ⟨β, hβ, hc⟩

/-- The one-way-infinite form of the directed version of Theorem 1.1. -/
theorem theorem_1_1_omega_directed
    (S : System 2 Label) (htemperature : S.TemperatureOne)
    (hS : IsDirected S)
    (R : TypedRay 2 S.glue.interactionLaw)
    (hR : ∃ parent, RayAnchored S S.seedState parent R)
    (hlarge :
      RayExtentAtLeast R 0
        (theorem11Bound S.tileSet.card S.seed.support.ncard) ∨
      RayExtentAtLeast R 1
        (theorem11Bound S.tileSet.card S.seed.support.ncard)) :
    RayPumpable S R := by
  rcases theorem_1_1_omega S htemperature R hR
    (hlarge.imp (fun h => RayExtentAtLeast.mono h (by omega))
      (fun h => RayExtentAtLeast.mono h (by omega))) with hp | hf
  · exact hp
  · exact (not_fragileRay_of_directed S htemperature hS R hR hf).elim

/-! ## Named coordinates, half-columns and half-rows (paper Section 2.5) -/

namespace CoveragePackaging

/-- The integer column of tile positions. -/
def column (x : ℤ) : Set (Position 2) := {p | p 0 = x}

/-- The integer row of tile positions. -/
def row (y : ℤ) : Set (Position 2) := {p | p 1 = y}

@[simp] theorem mem_column_iff (p : Position 2) (x : ℤ) :
    p ∈ column x ↔ p 0 = x := Iff.rfl

@[simp] theorem mem_row_iff (p : Position 2) (y : ℤ) :
    p ∈ row y ↔ p 1 = y := Iff.rfl

/-- A glue column is a set of horizontal grid edges between x and x+1.
The name is qualified to avoid collision with MRW20.glueColumn,
the pre-existing integer-valued path-glue accessor. -/
def glueColumn (x : ℤ) : Set Segment :=
  {s | ∃ y, HorizontalAt s x y}

/-- A glue row is a set of vertical grid edges between y and y+1.
The name is qualified to avoid collision with MRW20.glueRow. -/
def glueRow (y : ℤ) : Set Segment :=
  {s | ∃ x, VerticalAt s y x}

@[simp] theorem mem_glueColumn_iff (s : Segment) (x : ℤ) :
    s ∈ glueColumn x ↔ ∃ y, HorizontalAt s x y := Iff.rfl

@[simp] theorem mem_glueRow_iff (s : Segment) (y : ℤ) :
    s ∈ glueRow y ↔ ∃ x, VerticalAt s y x := Iff.rfl

/-- The existing crossedColumns predicate is the existential image
of the named glue-column edge sets. -/
theorem crossedColumns_iff (O : Set Segment) (x : ℤ) :
    x ∈ crossedColumns O ↔ ∃ s ∈ O, s ∈ glueColumn x := Iff.rfl

/-- Rotated companion of crossedColumns_iff. -/
theorem crossedRows_iff (O : Set Segment) (y : ℤ) :
    y ∈ crossedRows O ↔ ∃ s ∈ O, s ∈ glueRow y := Iff.rfl

/-- The already implemented MRW20.glueColumn coordinate selects the
named glue-column edge set for an east-pointing path glue. -/
theorem path_glueColumn_of_east
    {law : Model.InteractionLaw (GluePort Label)}
    (P : TypedPath 2 law) (i : ℕ)
    (h : GluePoints P i east) :
    (pathPos P i, pathPos P (i + 1)) ∈
      glueColumn (MRW20.glueColumn P i) := by
  obtain ⟨_hi, hx, hy⟩ := (gluePoints_east_iff P i).mp h
  rw [MRW20.glueColumn_of_east h]
  change ∃ y, HorizontalAt
    (pathPos P i, pathPos P (i + 1)) (pathPos P i 0) y
  exact ⟨pathPos P i 1, rfl, hy, Or.inl ⟨rfl, hx⟩⟩

/-! ## Infinite ray assembly and its genuine omega semantics -/

open Classical in
/-- The tiles of the ray alone, with no seed. Injectivity gives uniqueness
at each position. This is a raw configuration, not a legal state. -/
noncomputable def asmRay
    {law : Model.InteractionLaw (GluePort Label)}
    (R : TypedRay 2 law) :
    Configuration (Position 2) (TileType 2 (GluePort Label)) :=
  fun p =>
    if h : ∃ n : ℕ, (R.node n).1 = p then
      some (R.node (Classical.choose h)).2
    else none

theorem asmRay_at
    {law : Model.InteractionLaw (GluePort Label)}
    (R : TypedRay 2 law) (n : ℕ) :
    asmRay R (R.node n).1 = some (R.node n).2 := by
  classical
  let h : ∃ k : ℕ, (R.node k).1 = (R.node n).1 := ⟨n, rfl⟩
  have hk : Classical.choose h = n :=
    R.positionsInjective (Classical.choose_spec h)
  unfold asmRay
  rw [dif_pos h, hk]

theorem asmRay_off
    {law : Model.InteractionLaw (GluePort Label)}
    (R : TypedRay 2 law) (p : Position 2)
    (hno : ∀ n : ℕ, (R.node n).1 ≠ p) :
    asmRay R p = none := by
  classical
  unfold asmRay
  rw [dif_neg (by
    rintro ⟨n, hn⟩
    exact hno n hn)]

/-- Exact positional and typed characterization of the ray-only assembly. -/
theorem asmRay_eq_some_iff
    {law : Model.InteractionLaw (GluePort Label)}
    (R : TypedRay 2 law) (p : Position 2)
    (tile : TileType 2 (GluePort Label)) :
    asmRay R p = some tile ↔ ∃ n : ℕ, R.node n = (p, tile) := by
  classical
  constructor
  · intro h
    by_cases hex : ∃ n : ℕ, (R.node n).1 = p
    · obtain ⟨n, hn⟩ := hex
      have hx : asmRay R p = some (R.node n).2 := by
        rw [← hn]
        exact asmRay_at R n
      exact ⟨n, Prod.ext hn (Option.some.inj (hx.symm.trans h))⟩
    · have hno : ∀ n : ℕ, (R.node n).1 ≠ p := by
        intro n hn
        exact hex ⟨n, hn⟩
      rw [asmRay_off R p hno] at h
      cases h
  · rintro ⟨n, hn⟩
    have hp : (R.node n).1 = p := congrArg Prod.fst hn
    have ht : (R.node n).2 = tile := congrArg Prod.snd hn
    rw [← hp, asmRay_at R n, ht]

/-- The ray assembly has exactly the range of its node positions as support. -/
theorem asmRay_mem_support_iff
    {law : Model.InteractionLaw (GluePort Label)}
    (R : TypedRay 2 law) (p : Position 2) :
    p ∈ (asmRay R).support ↔ ∃ n : ℕ, (R.node n).1 = p := by
  change asmRay R p ≠ none ↔ ∃ n : ℕ, (R.node n).1 = p
  constructor
  · intro h
    by_contra hh
    have hno : ∀ n : ℕ, (R.node n).1 ≠ p := by
      intro n hn
      exact hh ⟨n, hn⟩
    exact h (asmRay_off R p hno)
  · rintro ⟨n, rfl⟩
    rw [asmRay_at R n]
    exact Option.some_ne_none _

/-- The actual anchored omega run produces exactly seed union asmRay.
The seed and ray are disjoint by RayAnchored.vacant. This is an
equivalence to an existing omega-limit predicate, not an invented
infinite growth relation. -/
theorem asmRay_omega_limit
    (S : System 2 Label) (htemperature : S.TemperatureOne)
    {parent : Node 2 (GluePort Label)}
    {R : TypedRay 2 S.glue.interactionLaw}
    (hR : RayAnchored S S.seedState parent R) :
    ∃ run : S.OmegaSequence S.seedState,
      S.OmegaProduces S.seedState (run.limitState S) ∧
      ∀ p : Position 2,
        (run.limitState S).1 p =
          if S.seed p = none then asmRay R p else S.seed p := by
  obtain ⟨run, _hstages, hprod, hplaced, hoff⟩ :=
    anchored_omegaRun S htemperature hR
  refine ⟨run, hprod, ?_⟩
  intro p
  by_cases hp : ∃ n : ℕ, (R.node n).1 = p
  · obtain ⟨n, hn⟩ := hp
    subst p
    have hseed : S.seed (R.node n).1 = none := hR.vacant n
    rw [hplaced n]
    simp [hseed, asmRay_at]
  · have hno : ∀ n : ℕ, (R.node n).1 ≠ p := by
      intro n hn
      exact hp ⟨n, hn⟩
    have hraw : (run.limitState S).1 p = S.seed p := hoff p hno
    rw [hraw]
    by_cases hs : S.seed p = none
    · rw [if_pos hs, asmRay_off R p hno]
      exact hs
    · rw [if_neg hs]

/-! ## Appendix B.1: corrected strict sides of an oriented line -/

abbrev Plane := Geometry.RealPlane.Plane

/-- A nondegenerate oriented line, specified by a point and a nonzero
direction; the zero vector would make its determinant-zero locus the
whole plane and destroy separation. -/
structure OrientedLine where
  base : Plane
  vector : Plane
  nonzero : vector ≠ (0, 0)

/-- The paper's determinant -v(x-a)+u(y-b). -/
def orientationValue (ℓ : OrientedLine) (p : Plane) : ℝ :=
  -ℓ.vector.2 * (p.1 - ℓ.base.1) +
    ℓ.vector.1 * (p.2 - ℓ.base.2)

/-- The parameterized line, positively directed by its vector. -/
def lineParameter (ℓ : OrientedLine) (t : ℝ) : Plane :=
  (ℓ.base.1 + t * ℓ.vector.1,
   ℓ.base.2 + t * ℓ.vector.2)

/-- The unoriented carrier of the oriented line. -/
def line (ℓ : OrientedLine) : Set Plane :=
  {p | orientationValue ℓ p = 0}

/-- Corrected S30: strict, open left half-plane. -/
def leftHalfplane (ℓ : OrientedLine) : Set Plane :=
  {p | 0 < orientationValue ℓ p}

/-- Corrected S30: strict, open right half-plane. -/
def rightHalfplane (ℓ : OrientedLine) : Set Plane :=
  {p | orientationValue ℓ p < 0}

/-- The paper's weak left side, including the line; not a component. -/
def closedLeftHalfplane (ℓ : OrientedLine) : Set Plane :=
  {p | 0 ≤ orientationValue ℓ p}

/-- The paper's weak right side, including the line; not a component. -/
def closedRightHalfplane (ℓ : OrientedLine) : Set Plane :=
  {p | orientationValue ℓ p ≤ 0}

@[simp] theorem mem_line_iff (ℓ : OrientedLine) (p : Plane) :
    p ∈ line ℓ ↔ orientationValue ℓ p = 0 := Iff.rfl

@[simp] theorem mem_leftHalfplane_iff (ℓ : OrientedLine) (p : Plane) :
    p ∈ leftHalfplane ℓ ↔ 0 < orientationValue ℓ p := Iff.rfl

@[simp] theorem mem_rightHalfplane_iff (ℓ : OrientedLine) (p : Plane) :
    p ∈ rightHalfplane ℓ ↔ orientationValue ℓ p < 0 := Iff.rfl

/-- The line parametrization respects its determinant equation. -/
theorem lineParameter_mem_line (ℓ : OrientedLine) (t : ℝ) :
    lineParameter ℓ t ∈ line ℓ := by
  change orientationValue ℓ (lineParameter ℓ t) = 0
  unfold orientationValue lineParameter
  ring

/-- S30: the complement is precisely the union of the two STRICT sides. -/
theorem compl_line_eq_strict_sides (ℓ : OrientedLine) :
    (line ℓ)ᶜ = leftHalfplane ℓ ∪ rightHalfplane ℓ := by
  ext p
  change orientationValue ℓ p ≠ 0 ↔
    0 < orientationValue ℓ p ∨ orientationValue ℓ p < 0
  constructor
  · intro h
    rcases lt_or_gt_of_ne h with hl | hr
    · exact Or.inr hl
    · exact Or.inl hr
  · rintro (hl | hr)
    · exact ne_of_gt hl
    · exact ne_of_lt hr

/-- S30: strict sides are disjoint. -/
theorem strict_sides_disjoint (ℓ : OrientedLine) :
    Disjoint (leftHalfplane ℓ) (rightHalfplane ℓ) := by
  apply Set.disjoint_left.mpr
  intro p hl hr
  change 0 < orientationValue ℓ p at hl
  change orientationValue ℓ p < 0 at hr
  exact (lt_asymm hl hr)

/-- In contrast, the weak sides intersect exactly in the line. -/
theorem closed_sides_inter_line (ℓ : OrientedLine) :
    closedLeftHalfplane ℓ ∩ closedRightHalfplane ℓ = line ℓ := by
  ext p
  change (0 ≤ orientationValue ℓ p ∧
    orientationValue ℓ p ≤ 0) ↔ orientationValue ℓ p = 0
  exact ⟨fun h => le_antisymm h.2 h.1,
    fun h => by rw [h]; exact ⟨le_refl _, le_refl _⟩⟩

/-! ## Appendix B.1: turns and actual crossings, repaired S31 -/

/-- Corrected line-turn API.  The paper's weak right half-plane together
with the requirement that the departing arc avoid the line is equivalent
to landing in the strict right half-plane.  This definition deliberately
reuses the already compiled generic turn germ. -/
def turnsRight (ℓ : OrientedLine) (d : ℝ → Plane) (z w : ℝ) : Prop :=
  Geometry.RealPlane.TurnsFromInto
    (lineParameter ℓ) d (rightHalfplane ℓ) z w

def turnsLeft (ℓ : OrientedLine) (d : ℝ → Plane) (z w : ℝ) : Prop :=
  Geometry.RealPlane.TurnsFromInto
    (lineParameter ℓ) d (leftHalfplane ℓ) z w

theorem turnsRight_iff_turnsFromInto
    (ℓ : OrientedLine) (d : ℝ → Plane) (z w : ℝ) :
    turnsRight ℓ d z w ↔
      Geometry.RealPlane.TurnsFromInto
        (lineParameter ℓ) d (rightHalfplane ℓ) z w :=
  Iff.rfl

theorem turnsLeft_iff_turnsFromInto
    (ℓ : OrientedLine) (d : ℝ → Plane) (z w : ℝ) :
    turnsLeft ℓ d z w ↔
      Geometry.RealPlane.TurnsFromInto
        (lineParameter ℓ) d (leftHalfplane ℓ) z w :=
  Iff.rfl

/-- S31 repaired.  The incoming interval tests the moving value d(t),
not the fixed contact value d(z).  The contact itself is omitted because
the repaired half-planes are strict; turnsRight supplies the outgoing
germ and the contact equation. -/
def crossesLeftToRight (ℓ : OrientedLine) (d : ℝ → Plane)
    (z w : ℝ) : Prop :=
  turnsRight ℓ d z w ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ Set.Ico (z - ε) z, d t ∈ leftHalfplane ℓ

def crossesRightToLeft (ℓ : OrientedLine) (d : ℝ → Plane)
    (z w : ℝ) : Prop :=
  turnsLeft ℓ d z w ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ Set.Ico (z - ε) z, d t ∈ rightHalfplane ℓ

def crosses (ℓ : OrientedLine) (d : ℝ → Plane) (z w : ℝ) : Prop :=
  crossesLeftToRight ℓ d z w ∨ crossesRightToLeft ℓ d z w

theorem crossesLeftToRight_turnsRight (ℓ : OrientedLine)
    (d : ℝ → Plane) (z w : ℝ) :
    crossesLeftToRight ℓ d z w → turnsRight ℓ d z w :=
  And.left

theorem crossesRightToLeft_turnsLeft (ℓ : OrientedLine)
    (d : ℝ → Plane) (z w : ℝ) :
    crossesRightToLeft ℓ d z w → turnsLeft ℓ d z w :=
  And.left

/-- Exact comparison with Definition 14's existing curve-turn predicate.
The calibration is explicit: the pinned API does not identify an arbitrary
determinant half-plane with the avoidance component chosen by an arbitrary
reference coordinate. -/
theorem turnsRight_iff_curveTurnsRight
    (ℓ : OrientedLine) (d : ℝ → Plane) (xR z w : ℝ)
    (hcal : Geometry.RealPlane.CurveStrictRight
      (lineParameter ℓ) xR = rightHalfplane ℓ) :
    turnsRight ℓ d z w ↔
      Geometry.RealPlane.CurveTurnsRight
        (lineParameter ℓ) d xR z w := by
  unfold turnsRight Geometry.RealPlane.CurveTurnsRight
  rw [hcal]

theorem turnsLeft_iff_curveTurnsLeft
    (ℓ : OrientedLine) (d : ℝ → Plane) (xL z w : ℝ)
    (hcal : Geometry.RealPlane.CurveStrictLeft
      (lineParameter ℓ) xL = leftHalfplane ℓ) :
    turnsLeft ℓ d z w ↔
      Geometry.RealPlane.CurveTurnsLeft
        (lineParameter ℓ) d xL z w := by
  unfold turnsLeft Geometry.RealPlane.CurveTurnsLeft
  rw [hcal]

/-- The repaired two-sided crossing in the existing strict curve-side
language.  The right-turn germ and the incoming left interval are both
preserved; the two epsilons need not be the same. -/
theorem crossesLeftToRight_iff_curve_sides
    (ℓ : OrientedLine) (d : ℝ → Plane) (xL xR z w : ℝ)
    (hL : Geometry.RealPlane.CurveStrictLeft
      (lineParameter ℓ) xL = leftHalfplane ℓ)
    (hR : Geometry.RealPlane.CurveStrictRight
      (lineParameter ℓ) xR = rightHalfplane ℓ) :
    crossesLeftToRight ℓ d z w ↔
      Geometry.RealPlane.CurveTurnsRight
          (lineParameter ℓ) d xR z w ∧
        ∃ ε : ℝ, 0 < ε ∧
          ∀ t ∈ Set.Ico (z - ε) z,
            d t ∈ Geometry.RealPlane.CurveStrictLeft
              (lineParameter ℓ) xL := by
  unfold crossesLeftToRight
  rw [turnsRight_iff_curveTurnsRight ℓ d xR z w hR, hL]

theorem crossesRightToLeft_iff_curve_sides
    (ℓ : OrientedLine) (d : ℝ → Plane) (xL xR z w : ℝ)
    (hL : Geometry.RealPlane.CurveStrictLeft
      (lineParameter ℓ) xL = leftHalfplane ℓ)
    (hR : Geometry.RealPlane.CurveStrictRight
      (lineParameter ℓ) xR = rightHalfplane ℓ) :
    crossesRightToLeft ℓ d z w ↔
      Geometry.RealPlane.CurveTurnsLeft
          (lineParameter ℓ) d xL z w ∧
        ∃ ε : ℝ, 0 < ε ∧
          ∀ t ∈ Set.Ico (z - ε) z,
            d t ∈ Geometry.RealPlane.CurveStrictRight
              (lineParameter ℓ) xR := by
  unfold crossesRightToLeft
  rw [turnsLeft_iff_curveTurnsLeft ℓ d xL z w hL, hR]

/-! ## Explicit S30/S31 paper-gap fixtures -/

namespace PaperGap

/-- The north-directed vertical line x=0. -/
def verticalLine : OrientedLine where
  base := (0, 0)
  vector := (0, 1)
  nonzero := by
    intro h
    have h' := congrArg Prod.snd h
    norm_num at h'

/-- S30 PAPER-GAP: the printed weak sides meet on the line, so they
cannot be the two connected components of the complement. -/
theorem weak_sides_share_boundary :
    ((0, 0) : Plane) ∈
      closedLeftHalfplane verticalLine ∩
        closedRightHalfplane verticalLine ∧
    ((0, 0) : Plane) ∈ line verticalLine := by
  constructor
  · constructor <;>
      norm_num [closedLeftHalfplane, closedRightHalfplane,
        orientationValue, verticalLine]
  · norm_num [line, orientationValue, verticalLine]

/-- A small kernel-decided arithmetic certificate for S30. -/
theorem weak_side_arithmetic_certificate :
    ((-(1 : ℤ) * (0 - 0) + 0 * (0 - 0)) ≤ 0) ∧
    (0 ≤ (-(1 : ℤ) * (0 - 0) + 0 * (0 - 0))) := by
  decide

/-- Literal S31 typo, isolated as an API: the entire incoming interval
tests the fixed contact value d(z), rather than the moving d(t). -/
def literalCrossesLeftToRight
    (ℓ : OrientedLine) (d : ℝ → Plane) (z w : ℝ) : Prop :=
  turnsRight ℓ d z w ∧
    ∃ ε : ℝ, 0 < ε ∧
      (∀ t ∈ Set.Icc (z - ε) z,
        d z ∈ closedLeftHalfplane ℓ) ∧
      d (z - ε) ∉ line ℓ

/-- The ledger's glancing curve: it touches x=0 at t=0 and remains
strictly on the right of the north-oriented vertical line on both sides. -/
def glancing (t : ℝ) : Plane := (|t|, t)

theorem glancing_turnsRight :
    turnsRight verticalLine glancing 0 0 := by
  refine ⟨continuous_abs.prodMk continuous_id,
    by simp [glancing, lineParameter, verticalLine],
    1, by norm_num, ?_, ?_⟩
  · norm_num [rightHalfplane, orientationValue, verticalLine, glancing]
  · intro t ht
    rintro ⟨w, hw⟩
    have hx := congrArg Prod.fst hw
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have : (0 : ℝ) = |t| := by
      simpa [lineParameter, verticalLine, glancing] using hx
    exact ht0 (abs_eq_zero.mp this.symm)

/-- S31 PAPER-GAP: the literal c(t)-instead-of-c(z) reading accepts
the tangential touch. -/
theorem glancing_literal_crossesLeftToRight :
    literalCrossesLeftToRight verticalLine glancing 0 0 := by
  refine ⟨glancing_turnsRight, 1, by norm_num, ?_, ?_⟩
  · intro t _ht
    norm_num [closedLeftHalfplane, orientationValue, verticalLine, glancing]
  · norm_num [line, orientationValue, verticalLine, glancing]

/-- The repaired definition rejects the same tangential touch. -/
theorem glancing_not_crossesLeftToRight :
    ¬ crossesLeftToRight verticalLine glancing 0 0 := by
  rintro ⟨_hturn, ε, hε, hbefore⟩
  have ht : -(ε / 2) ∈ Set.Ico (0 - ε) (0 : ℝ) := by
    change 0 - ε ≤ -(ε / 2) ∧ -(ε / 2) < 0
    constructor <;> linarith
  have hside := hbefore (-(ε / 2)) ht
  have hv :
      orientationValue verticalLine (glancing (-(ε / 2))) =
        -|-(ε / 2)| := by
    simp [orientationValue, verticalLine, glancing]
  change 0 < orientationValue verticalLine
    (glancing (-(ε / 2))) at hside
  rw [hv] at hside
  have habs : 0 ≤ |-(ε / 2)| := abs_nonneg _
  linarith

/-- Decidable sign shadow of the S31 witness. -/
theorem glancing_integer_side_certificate :
    ((-(1 : ℤ)) < 0) ∧ ¬ (0 < (-(1 : ℤ))) := by
  decide

end PaperGap

end CoveragePackaging

end MRW20
end Tile
