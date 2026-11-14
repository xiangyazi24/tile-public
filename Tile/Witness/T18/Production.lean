/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Witness.T18.ShapeDynamics
public import Tile.ATAM.Replay

@[expose] public section


/-!
# Legal production of the Figure-4 normal forms

The coordinate transitions are now connected to the actual temperature-two
aTAM semantics.  Sixteen transition families have one already-present
strength-two predecessor.  The keystone is the sole cooperative event: its
north and south strength-one bonds add to two.
-/

namespace Tile
namespace Witness
namespace T18

open ATAM

private theorem canAttach_of_strongRoute (current : system.State)
    {before : Shape} {p parent : Geometry.Position 2}
    {role parentRole : Role}
    (hcurrent : current.1 = shapeAssembly before)
    (hfree : Configuration.Vacant (shapeAssembly before) p)
    (hparent : shapeAssembly before parent = some (tile parentRole))
    (hroute : ThresholdRouteStep system.temperature
      system.glue.interactionLaw (parent, tile parentRole) (p, tile role)) :
    system.CanAttach current p (tile role) := by
  refine ATAM.System.CanAttach.of_thresholdRouteStep system current
    (parent := (parent, tile parentRole)) (child := (p, tile role)) ?_ ?_ ?_ ?_
  · rw [hcurrent]
    exact hparent
  · exact tile_mem_tileSet role
  · rw [hcurrent]
    exact hfree
  · exact hroute

private theorem strongRoute (parent child : Geometry.Position 2)
    (parentRole childRole : Role) (direction : Geometry.Direction 2)
    (hposition : Geometry.Position.translate direction.step child = parent)
    (hstrength : 2 ≤ bondStrength gluePhysics.interactionLaw
      (tile childRole) (tile parentRole) direction) :
    ThresholdRouteStep system.temperature system.glue.interactionLaw
      (parent, tile parentRole) (child, tile childRole) := by
  exact ⟨direction, hposition, by simpa [system] using hstrength⟩

private theorem horizontalTopParent_zero (bottom : Branch) (tail : TailStage) :
    shapeAssembly ⟨.open 0, bottom, tail⟩ (point 0 3) =
      some (tile .topArmTurn) := by
  simp [shapeAssembly, roleAt, topValue, topArmValue]

private theorem horizontalTopParent_succ (n : ℕ) (bottom : Branch)
    (tail : TailStage) :
    shapeAssembly ⟨.open (n + 1), bottom, tail⟩ (point (n + 1) 3) =
      some (tile .topArmRepeat) := by
  have hne : (n : ℤ) + 1 ≠ 0 := by omega
  simp [shapeAssembly, roleAt, topValue, topArmValue, hne]

private theorem horizontalBottomParent_zero (top : Branch) (tail : TailStage) :
    shapeAssembly ⟨top, .open 0, tail⟩ (point 0 (-3)) =
      some (tile .bottomArmTurn) := by
  have htop := topValue_eq_none_of_nonpositive top (point 0 (-3)) (by simp)
  simp [shapeAssembly, roleAt, htop, bottomValue, bottomArmValue]

private theorem horizontalBottomParent_succ (n : ℕ) (top : Branch)
    (tail : TailStage) :
    shapeAssembly ⟨top, .open (n + 1), tail⟩ (point (n + 1) (-3)) =
      some (tile .bottomArmRepeat) := by
  have hne : (n : ℤ) + 1 ≠ 0 := by omega
  have htop := topValue_eq_none_of_nonpositive top (point (n + 1) (-3)) (by simp)
  simp [shapeAssembly, roleAt, htop, bottomValue, bottomArmValue, hne]

/-- Every advertised Figure-4 transition is enabled in any legal state whose
raw assembly is its source normal form. -/
theorem Next.canAttach {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) (current : system.State)
    (hcurrent : current.1 = shapeAssembly before) :
    system.CanAttach current p (tile role) := by
  have hfree := hnext.shapeAssembly_before_vacant
  cases hnext with
  | topStem0 bottom tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := Geometry.Position.origin) (parentRole := .seed)
      · simp [shapeAssembly, roleAt]
      · apply strongRoute Geometry.Position.origin (point 0 1)
          .seed .topArm0 south
        · simp
        · decide
  | topStem1 bottom tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point 0 1) (parentRole := .topArm0)
      · simp [shapeAssembly, roleAt, topValue]
      · apply strongRoute (point 0 1) (point 0 2)
          .topArm0 .topArm1 south
        · simp
        · decide
  | topOpen bottom tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point 0 2) (parentRole := .topArm1)
      · simp [shapeAssembly, roleAt, topValue]
      · apply strongRoute (point 0 2) (point 0 3)
          .topArm1 .topArmTurn south
        · simp
        · decide
  | topRepeat n bottom tail =>
      cases n with
      | zero =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point 0 3) (parentRole := .topArmTurn)
          · exact horizontalTopParent_zero bottom tail
          · apply strongRoute (point 0 3) (point 1 3)
              .topArmTurn .topArmRepeat west
            · simp
            · decide
      | succ n =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point (n + 1) 3) (parentRole := .topArmRepeat)
          · exact horizontalTopParent_succ n bottom tail
          · apply strongRoute (point (n + 1) 3) (point (n + 2) 3)
              .topArmRepeat .topArmRepeat west
            · simp
              omega
            · decide
  | topTurn n bottom tail =>
      cases n with
      | zero =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point 0 3) (parentRole := .topArmTurn)
          · exact horizontalTopParent_zero bottom tail
          · apply strongRoute (point 0 3) (point 1 3)
              .topArmTurn .topFingerTurn west
            · simp
            · decide
      | succ n =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point (n + 1) 3) (parentRole := .topArmRepeat)
          · exact horizontalTopParent_succ n bottom tail
          · apply strongRoute (point (n + 1) 3) (point (n + 2) 3)
              .topArmRepeat .topFingerTurn west
            · simp
              omega
            · decide
  | topMid n bottom tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point (n + 1) 3) (parentRole := .topFingerTurn)
      · simp [shapeAssembly, roleAt, topValue]
      · apply strongRoute (point (n + 1) 3) (point (n + 1) 2)
          .topFingerTurn .topFingerMid north
        · simp
        · decide
  | topTip n bottom tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point (n + 1) 2) (parentRole := .topFingerMid)
      · simp [shapeAssembly, roleAt, topValue]
      · apply strongRoute (point (n + 1) 2) (point (n + 1) 1)
          .topFingerMid .topFingerTip north
        · simp
        · decide
  | bottomStem0 top tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := Geometry.Position.origin) (parentRole := .seed)
      · simp [shapeAssembly, roleAt]
      · apply strongRoute Geometry.Position.origin (point 0 (-1))
          .seed .bottomArm0 north
        · simp
        · decide
  | bottomStem1 top tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point 0 (-1)) (parentRole := .bottomArm0)
      · have htop := topValue_eq_none_of_nonpositive top (point 0 (-1)) (by simp)
        simp [shapeAssembly, roleAt, htop, bottomValue]
      · apply strongRoute (point 0 (-1)) (point 0 (-2))
          .bottomArm0 .bottomArm1 north
        · simp
        · decide
  | bottomOpen top tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point 0 (-2)) (parentRole := .bottomArm1)
      · have htop := topValue_eq_none_of_nonpositive top (point 0 (-2)) (by simp)
        simp [shapeAssembly, roleAt, htop, bottomValue]
      · apply strongRoute (point 0 (-2)) (point 0 (-3))
          .bottomArm1 .bottomArmTurn north
        · simp
        · decide
  | bottomRepeat n top tail =>
      cases n with
      | zero =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point 0 (-3)) (parentRole := .bottomArmTurn)
          · exact horizontalBottomParent_zero top tail
          · apply strongRoute (point 0 (-3)) (point 1 (-3))
              .bottomArmTurn .bottomArmRepeat west
            · simp
            · decide
      | succ n =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point (n + 1) (-3)) (parentRole := .bottomArmRepeat)
          · exact horizontalBottomParent_succ n top tail
          · apply strongRoute (point (n + 1) (-3)) (point (n + 2) (-3))
              .bottomArmRepeat .bottomArmRepeat west
            · simp
              omega
            · decide
  | bottomTurn n top tail =>
      cases n with
      | zero =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point 0 (-3)) (parentRole := .bottomArmTurn)
          · exact horizontalBottomParent_zero top tail
          · apply strongRoute (point 0 (-3)) (point 1 (-3))
              .bottomArmTurn .bottomFingerTurn west
            · simp
            · decide
      | succ n =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point (n + 1) (-3)) (parentRole := .bottomArmRepeat)
          · exact horizontalBottomParent_succ n top tail
          · apply strongRoute (point (n + 1) (-3)) (point (n + 2) (-3))
              .bottomArmRepeat .bottomFingerTurn west
            · simp
              omega
            · decide
  | bottomMid n top tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point (n + 1) (-3)) (parentRole := .bottomFingerTurn)
      · have htop := topValue_eq_none_of_nonpositive top (point (n + 1) (-3)) (by simp)
        simp [shapeAssembly, roleAt, htop, bottomValue]
      · apply strongRoute (point (n + 1) (-3)) (point (n + 1) (-2))
          .bottomFingerTurn .bottomFingerMid south
        · simp
        · decide
  | bottomTip n top tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point (n + 1) (-2)) (parentRole := .bottomFingerMid)
      · have htop := topValue_eq_none_of_nonpositive top (point (n + 1) (-2)) (by simp)
        simp [shapeAssembly, roleAt, htop, bottomValue]
      · apply strongRoute (point (n + 1) (-2)) (point (n + 1) (-1))
          .bottomFingerMid .bottomFingerTip south
        · simp
        · decide
  | key n =>
      refine ⟨tile_mem_tileSet .keystone, ?_⟩
      refine ⟨by rw [hcurrent]; exact hfree, ?_⟩
      rw [hcurrent]
      change 2 ≤ ∑ direction, contribution gluePhysics.interactionLaw
        (shapeAssembly ⟨.tip n, .tip n, .absent⟩) (point (n + 1) 0)
        (tile .keystone) direction
      have htop : shapeAssembly ⟨.tip n, .tip n, .absent⟩
          (point (n + 1) 1) = some (tile .topFingerTip) := by
        simp [shapeAssembly, roleAt, topValue]
      have hbottom : shapeAssembly ⟨.tip n, .tip n, .absent⟩
          (point (n + 1) (-1)) = some (tile .bottomFingerTip) := by
        have htopNone := topValue_eq_none_of_nonpositive (.tip n)
          (point (n + 1) (-1)) (by simp)
        simp [shapeAssembly, roleAt, htopNone, bottomValue]
      have hnorth : contribution gluePhysics.interactionLaw
          (shapeAssembly ⟨.tip n, .tip n, .absent⟩) (point (n + 1) 0)
          (tile .keystone) north = 1 := by
        unfold contribution
        rw [translate_north]
        simp only [zero_add]
        rw [htop]
        decide
      have hsouth : contribution gluePhysics.interactionLaw
          (shapeAssembly ⟨.tip n, .tip n, .absent⟩) (point (n + 1) 0)
          (tile .keystone) south = 1 := by
        unfold contribution
        rw [translate_south]
        simp only [zero_sub]
        rw [hbottom]
        decide
      have hpair := Finset.add_le_sum
        (s := (Finset.univ : Finset (Geometry.Direction 2)))
        (f := fun direction => contribution gluePhysics.interactionLaw
          (shapeAssembly ⟨.tip n, .tip n, .absent⟩) (point (n + 1) 0)
          (tile .keystone) direction)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ north)
        (Finset.mem_univ south) (by decide : north ≠ south)
      rw [hnorth, hsouth] at hpair
      exact hpair
  | pole n =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point (n + 1) 0) (parentRole := .keystone)
      · have hpositive : (0 : ℤ) < (n : ℤ) + 1 := by omega
        have htopNone := topValue_eq_none_of_nonpositive (.tip n) (point (n + 1) 0) (by simp)
        have hbottomNone := bottomValue_eq_none_of_nonnegative (.tip n) (point (n + 1) 0) (by simp)
        simp [shapeAssembly, roleAt, htopNone, hbottomNone, tailValue, ne_of_gt hpositive]
      · apply strongRoute (point (n + 1) 0) (point (n + 2) 0)
          .keystone .flagpole west
        · simp
          omega
        · decide
  | flag n =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point (n + 2) 0) (parentRole := .flagpole)
      · have hpositive : (0 : ℤ) < (n : ℤ) + 2 := by omega
        have htopNone := topValue_eq_none_of_nonpositive (.tip n) (point (n + 2) 0) (by simp)
        have hbottomNone := bottomValue_eq_none_of_nonnegative (.tip n) (point (n + 2) 0) (by simp)
        simp [shapeAssembly, roleAt, htopNone, hbottomNone, tailValue, ne_of_gt hpositive]
      · apply strongRoute (point (n + 2) 0) (point (n + 3) 0)
          .flagpole .flag west
        · simp
          omega
        · decide

/-- Unlabeled reachability in the finite Figure-4 control graph. -/
def ShapeStep (before after : Shape) : Prop :=
  ∃ p role, Next before p role after

/-- Shapes obtainable from the singleton seed by finitely many advertised
control transitions. -/
def ShapeReachable (shape : Shape) : Prop :=
  Relation.ReflTransGen ShapeStep initialShape shape

theorem ShapeReachable.initial : ShapeReachable initialShape :=
  Relation.ReflTransGen.refl

theorem ShapeReachable.valid {shape : Shape}
    (hreachable : ShapeReachable shape) : shape.Valid := by
  change Relation.ReflTransGen ShapeStep initialShape shape at hreachable
  induction hreachable with
  | refl => exact initialShape_valid
  | tail hprefix hstep ih =>
      rcases hstep with ⟨p, role, hnext⟩
      exact hnext.valid ih

private theorem topOpen_reachable (n : ℕ) (bottom : Branch)
    (tail : TailStage) :
    Relation.ReflTransGen ShapeStep ⟨.start, bottom, tail⟩
      ⟨.open n, bottom, tail⟩ := by
  have hstem0 : Relation.ReflTransGen ShapeStep ⟨.start, bottom, tail⟩
      ⟨.stem0, bottom, tail⟩ :=
    Relation.ReflTransGen.refl.tail
      ⟨point 0 1, .topArm0, Next.topStem0 bottom tail⟩
  have hstem1 := hstem0.tail
    (show ShapeStep ⟨.stem0, bottom, tail⟩ ⟨.stem1, bottom, tail⟩ from
      ⟨point 0 2, .topArm1, Next.topStem1 bottom tail⟩)
  have hopen0 := hstem1.tail
    (show ShapeStep ⟨.stem1, bottom, tail⟩ ⟨.open 0, bottom, tail⟩ from
      ⟨point 0 3, .topArmTurn, Next.topOpen bottom tail⟩)
  induction n with
  | zero => exact hopen0
  | succ n ih =>
      exact ih.tail ⟨point (n + 1) 3, .topArmRepeat,
        Next.topRepeat n bottom tail⟩

private theorem topBranch_reachable (top bottom : Branch) (tail : TailStage) :
    Relation.ReflTransGen ShapeStep ⟨.start, bottom, tail⟩
      ⟨top, bottom, tail⟩ := by
  cases top with
  | start => exact Relation.ReflTransGen.refl
  | stem0 =>
      exact Relation.ReflTransGen.refl.tail
        ⟨point 0 1, .topArm0, Next.topStem0 bottom tail⟩
  | stem1 =>
      exact (Relation.ReflTransGen.refl.tail
        (show ShapeStep ⟨.start, bottom, tail⟩ ⟨.stem0, bottom, tail⟩ from
          ⟨point 0 1, .topArm0, Next.topStem0 bottom tail⟩)).tail
        ⟨point 0 2, .topArm1, Next.topStem1 bottom tail⟩
  | «open» n => exact topOpen_reachable n bottom tail
  | turn n =>
      exact (topOpen_reachable n bottom tail).tail
        ⟨point (n + 1) 3, .topFingerTurn, Next.topTurn n bottom tail⟩
  | mid n =>
      exact ((topOpen_reachable n bottom tail).tail
        (show ShapeStep ⟨.open n, bottom, tail⟩ ⟨.turn n, bottom, tail⟩ from
          ⟨point (n + 1) 3, .topFingerTurn,
            Next.topTurn n bottom tail⟩)).tail
        ⟨point (n + 1) 2, .topFingerMid, Next.topMid n bottom tail⟩
  | tip n =>
      exact (((topOpen_reachable n bottom tail).tail
        (show ShapeStep ⟨.open n, bottom, tail⟩ ⟨.turn n, bottom, tail⟩ from
          ⟨point (n + 1) 3, .topFingerTurn,
            Next.topTurn n bottom tail⟩)).tail
        (show ShapeStep ⟨.turn n, bottom, tail⟩ ⟨.mid n, bottom, tail⟩ from
          ⟨point (n + 1) 2, .topFingerMid,
            Next.topMid n bottom tail⟩)).tail
        ⟨point (n + 1) 1, .topFingerTip, Next.topTip n bottom tail⟩

private theorem bottomOpen_reachable (n : ℕ) (top : Branch)
    (tail : TailStage) :
    Relation.ReflTransGen ShapeStep ⟨top, .start, tail⟩
      ⟨top, .open n, tail⟩ := by
  have hstem0 : Relation.ReflTransGen ShapeStep ⟨top, .start, tail⟩
      ⟨top, .stem0, tail⟩ :=
    Relation.ReflTransGen.refl.tail
      ⟨point 0 (-1), .bottomArm0, Next.bottomStem0 top tail⟩
  have hstem1 := hstem0.tail
    (show ShapeStep ⟨top, .stem0, tail⟩ ⟨top, .stem1, tail⟩ from
      ⟨point 0 (-2), .bottomArm1, Next.bottomStem1 top tail⟩)
  have hopen0 := hstem1.tail
    (show ShapeStep ⟨top, .stem1, tail⟩ ⟨top, .open 0, tail⟩ from
      ⟨point 0 (-3), .bottomArmTurn, Next.bottomOpen top tail⟩)
  induction n with
  | zero => exact hopen0
  | succ n ih =>
      exact ih.tail ⟨point (n + 1) (-3), .bottomArmRepeat,
        Next.bottomRepeat n top tail⟩

private theorem bottomBranch_reachable (top bottom : Branch)
    (tail : TailStage) :
    Relation.ReflTransGen ShapeStep ⟨top, .start, tail⟩
      ⟨top, bottom, tail⟩ := by
  cases bottom with
  | start => exact Relation.ReflTransGen.refl
  | stem0 =>
      exact Relation.ReflTransGen.refl.tail
        ⟨point 0 (-1), .bottomArm0, Next.bottomStem0 top tail⟩
  | stem1 =>
      exact (Relation.ReflTransGen.refl.tail
        (show ShapeStep ⟨top, .start, tail⟩ ⟨top, .stem0, tail⟩ from
          ⟨point 0 (-1), .bottomArm0, Next.bottomStem0 top tail⟩)).tail
        ⟨point 0 (-2), .bottomArm1, Next.bottomStem1 top tail⟩
  | «open» n => exact bottomOpen_reachable n top tail
  | turn n =>
      exact (bottomOpen_reachable n top tail).tail
        ⟨point (n + 1) (-3), .bottomFingerTurn, Next.bottomTurn n top tail⟩
  | mid n =>
      exact ((bottomOpen_reachable n top tail).tail
        (show ShapeStep ⟨top, .open n, tail⟩ ⟨top, .turn n, tail⟩ from
          ⟨point (n + 1) (-3), .bottomFingerTurn,
            Next.bottomTurn n top tail⟩)).tail
        ⟨point (n + 1) (-2), .bottomFingerMid, Next.bottomMid n top tail⟩
  | tip n =>
      exact (((bottomOpen_reachable n top tail).tail
        (show ShapeStep ⟨top, .open n, tail⟩ ⟨top, .turn n, tail⟩ from
          ⟨point (n + 1) (-3), .bottomFingerTurn,
            Next.bottomTurn n top tail⟩)).tail
        (show ShapeStep ⟨top, .turn n, tail⟩ ⟨top, .mid n, tail⟩ from
          ⟨point (n + 1) (-2), .bottomFingerMid,
            Next.bottomMid n top tail⟩)).tail
        ⟨point (n + 1) (-1), .bottomFingerTip, Next.bottomTip n top tail⟩

/-- The declarative cross-branch invariant is exact: it contains no
unreachable partial normal forms. -/
theorem Shape.Valid.reachable {shape : Shape} (hvalid : shape.Valid) :
    ShapeReachable shape := by
  rcases shape with ⟨top, bottom, tail⟩
  cases tail with
  | absent =>
      exact (topBranch_reachable top .start .absent).trans
        (bottomBranch_reachable top bottom .absent)
  | key n =>
      rcases hvalid with ⟨rfl, rfl⟩
      exact ((topBranch_reachable (.tip n) .start .absent).trans
        (bottomBranch_reachable (.tip n) (.tip n) .absent)).tail
          ⟨point (n + 1) 0, .keystone, Next.key n⟩
  | pole n =>
      rcases hvalid with ⟨rfl, rfl⟩
      have hkey := ((topBranch_reachable (.tip n) .start .absent).trans
        (bottomBranch_reachable (.tip n) (.tip n) .absent)).tail
          (show ShapeStep ⟨.tip n, .tip n, .absent⟩
              ⟨.tip n, .tip n, .key n⟩ from
            ⟨point (n + 1) 0, .keystone, Next.key n⟩)
      exact hkey.tail ⟨point (n + 2) 0, .flagpole, Next.pole n⟩
  | flag n =>
      rcases hvalid with ⟨rfl, rfl⟩
      have hkey := ((topBranch_reachable (.tip n) .start .absent).trans
        (bottomBranch_reachable (.tip n) (.tip n) .absent)).tail
          (show ShapeStep ⟨.tip n, .tip n, .absent⟩
              ⟨.tip n, .tip n, .key n⟩ from
            ⟨point (n + 1) 0, .keystone, Next.key n⟩)
      have hpole := hkey.tail
        (show ShapeStep ⟨.tip n, .tip n, .key n⟩
            ⟨.tip n, .tip n, .pole n⟩ from
          ⟨point (n + 2) 0, .flagpole, Next.pole n⟩)
      exact hpole.tail ⟨point (n + 3) 0, .flag, Next.flag n⟩

/-- One abstract transition has a genuine aTAM successor with precisely the
advertised target normal form. -/
theorem Next.exists_oneStep {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) (current : system.State)
    (hcurrent : current.1 = shapeAssembly before) :
    ∃ nextState : system.State,
      system.OneStep current nextState ∧
        nextState.1 = shapeAssembly after := by
  let hattach := hnext.canAttach current hcurrent
  let nextState := system.attachState current p (tile role) hattach
  refine ⟨nextState, system.canAttach_oneStep current p (tile role) hattach, ?_⟩
  rw [system.attachState_val, hcurrent, ← hnext.shapeAssembly_place]

/-- Every reachable coordinate normal form is a legal finite production of
the exact Figure-4 system. -/
theorem ShapeReachable.exists_finiteProduction {shape : Shape}
    (hreachable : ShapeReachable shape) :
    ∃ state : system.State,
      system.FiniteProduces system.seedState state ∧
        state.1 = shapeAssembly shape := by
  change Relation.ReflTransGen ShapeStep initialShape shape at hreachable
  induction hreachable with
  | refl =>
      exact ⟨system.seedState, Relation.ReflTransGen.refl,
        initialShape_assembly.symm⟩
  | @tail middle finish hprefix hstep ih =>
      rcases ih with ⟨middleState, hproduces, hmiddle⟩
      rcases hstep with ⟨p, role, hnext⟩
      rcases hnext.exists_oneStep middleState hmiddle with
        ⟨finishState, hfinishStep, hfinish⟩
      exact ⟨finishState, hproduces.tail hfinishStep, hfinish⟩

end T18
end Witness
end Tile
