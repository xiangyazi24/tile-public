/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReturnGeometry

/-!
# Sentinel-safe geometry of the final typed rail

The straight height-zero rail intersects every permanent reader sentinel at
lane `20*i+4`.  This module records a finite-period replacement.  After the
initial west step to a phase-one selector, each writer block contributes
seventeen further west steps, a two-step descent, three west steps below the
sentinel, and a two-step rise.  Thus one block advances twenty lanes while
using twenty-four unit edges.

This file is geometric only.  The fresh flat, dip, rejoin, and stop roles are
defined later with the final inventory.  In particular, the definitions below
do not claim candidate uniqueness or selector timing.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

/-! ## 1. Semantic cells of one period -/

set_option backward.isDefEq.respectTransparency false in
/-- Six cells of the below-sentinel underpass. -/
inductive FinalRailDipStage
  | s0 | s1 | s2 | s3 | s4 | s5
  deriving DecidableEq, Fintype, Repr

/-- Phase-one surface cell at block boundary `k`.  Boundary zero is the
genuine endpoint; boundary `width` is the first cell west of the rail head. -/
def finalRailPhaseOneCell (plane : ℤ) (k : ℕ) :
    Tile.Geometry.Position 3 :=
  finalPt (20 * (k : ℤ) + 2) (plane + 1) 0

/-- The seventeen surface cells of block `i`, ordered from spatial phase two
through phase eighteen. -/
def finalRailFlatCell (plane : ℤ) (i : ℕ) (stage : Fin 17) :
    Tile.Geometry.Position 3 :=
  finalPt (20 * (i : ℤ) + 21 - (stage : ℕ)) (plane + 1) 0

/-- The six typed cells that descend, cross below the sentinel, and rejoin
the surface at the next phase-one boundary. -/
def finalRailDipCell (plane : ℤ) (i : ℕ) : FinalRailDipStage →
    Tile.Geometry.Position 3
  | .s0 => finalPt (20 * (i : ℤ) + 5) (plane + 1) (-1)
  | .s1 => finalPt (20 * (i : ℤ) + 5) (plane + 1) (-2)
  | .s2 => finalPt (20 * (i : ℤ) + 4) (plane + 1) (-2)
  | .s3 => finalPt (20 * (i : ℤ) + 3) (plane + 1) (-2)
  | .s4 => finalPt (20 * (i : ℤ) + 2) (plane + 1) (-2)
  | .s5 => finalPt (20 * (i : ℤ) + 2) (plane + 1) (-1)

/-- The old index-based endpoint name is the semantic boundary-zero cell. -/
theorem finalRailPhaseOneCell_zero (plane : ℤ) (width : ℕ) :
    finalRailPhaseOneCell plane 0 =
  finalTypedRailCell plane width (finalTypedRailEndpoint width) := by
  apply finalPt_eq_iff.mpr
  simp [finalTypedRailEndpoint, finalRailHeadLane]

/-- The first west step from the head reaches boundary `width`. -/
theorem finalRailHead_west_eq_phaseOne (plane : ℤ) (width : ℕ) :
    Tile.Geometry.Position.translate finalWest.step
        (finalTypedRailCell plane width 0) =
      finalRailPhaseOneCell plane width := by
  simp [finalTypedRailCell, finalRailPhaseOneCell, finalRailHeadLane]
  apply finalPt_eq_iff.mpr
  omega

/-- Ordinary selector `i` sits directly above boundary `i+1`. -/
theorem finalTypedRailSelectorCell_eq_phaseOne_up (plane : ℤ)
    (width i : ℕ) (hi : i < width) :
    finalTypedRailStopCell plane width
        (finalTypedRailSelectorIndex width i) =
      Tile.Geometry.Position.translate finalUp.step
        (finalRailPhaseOneCell plane (i + 1)) := by
  rw [finalTypedRailStopCell, finalRailPhaseOneCell, final_translate_up]
  apply finalPt_eq_iff.mpr
  simp [finalTypedRailSelectorIndex, finalRailHeadLane]
  omega

/-! ## 2. One period and the width-dependent route -/

/-- One sentinel-safe rail period, starting and ending on the height-zero
track.  Its net displacement is twenty lanes west. -/
def finalRailUnderpassBlockDirections :
    List (Tile.Geometry.Direction 3) :=
  List.replicate 17 finalWest ++
  List.replicate 2 finalDown ++
  List.replicate 3 finalWest ++
  List.replicate 2 finalUp

/-- Recursive concatenation of `width` underpass periods.  This form exposes
the same block induction later used by the schedule and dynamics proofs. -/
def finalRailUnderpassBlocksDirections : ℕ →
    List (Tile.Geometry.Direction 3)
  | 0 => []
  | width + 1 => finalRailUnderpassBlockDirections ++
      finalRailUnderpassBlocksDirections width

/-- The complete sentinel-safe rail program.  The first west step reaches the
eastmost phase-one selector; every later block reaches the next one. -/
def finalDetouredRailDirections (width : ℕ) :
    List (Tile.Geometry.Direction 3) :=
  [finalWest] ++ finalRailUnderpassBlocksDirections width

/-- The sentinel-safe rail path from the existing receipt head to lane two. -/
def finalDetouredRailPath (plane : ℤ) (width : ℕ) :
    List (Tile.Geometry.Position 3) :=
  finalWalkCells (finalTypedRailCell plane width 0)
    (finalDetouredRailDirections width)

/-- Closed trace of block `i`, including both phase-one boundary cells. -/
def finalRailUnderpassBlockPath (plane : ℤ) (i : ℕ) :
    List (Tile.Geometry.Position 3) :=
  finalWalkCells (finalRailPhaseOneCell plane (i + 1))
    finalRailUnderpassBlockDirections

/-- Recursive tail from boundary `width` through all blocks to boundary zero. -/
def finalRailUnderpassTailPath (plane : ℤ) (width : ℕ) :
    List (Tile.Geometry.Position 3) :=
  finalWalkCells (finalRailPhaseOneCell plane width)
    (finalRailUnderpassBlocksDirections width)

/-! ## 3. Exact endpoints and size -/

/-- One complete underpass period moves twenty lanes west and returns to
height zero. -/
theorem finalRailUnderpassBlock_end (x y : ℤ) :
    finalWalkEnd (finalPt x y 0) finalRailUnderpassBlockDirections =
      finalPt (x - 20) y 0 := by
  rw [finalRailUnderpassBlockDirections]
  change finalWalkEnd (finalPt x y 0)
      (List.replicate 17 finalWest ++
        (List.replicate 2 finalDown ++
          (List.replicate 3 finalWest ++ List.replicate 2 finalUp))) = _
  rw [finalWalkEnd_append, finalWalkEnd_replicate_west]
  rw [finalWalkEnd_append, finalWalkEnd_replicate_down]
  rw [finalWalkEnd_append, finalWalkEnd_replicate_west]
  rw [finalWalkEnd_replicate_up]
  apply finalPt_eq_iff.mpr
  omega

/-- A semantic block runs from boundary `i+1` to boundary `i`. -/
theorem finalRailUnderpassBlockPath_last (plane : ℤ) (i : ℕ) :
    (finalRailUnderpassBlockPath plane i).getLast? =
      some (finalRailPhaseOneCell plane i) := by
  rw [finalRailUnderpassBlockPath, finalWalkCells_getLast,
    finalRailPhaseOneCell, finalRailUnderpassBlock_end]
  apply congrArg some
  apply finalPt_eq_iff.mpr
  omega

/-- Repeating the underpass period `width` times moves exactly `20*width`
lanes west. -/
private theorem finalRailUnderpassBlocks_end (width : ℕ) (x y : ℤ) :
    finalWalkEnd (finalPt x y 0)
        (finalRailUnderpassBlocksDirections width) =
      finalPt (x - 20 * (width : ℤ)) y 0 := by
  induction width generalizing x with
  | zero => simp [finalRailUnderpassBlocksDirections, finalWalkEnd]
  | succ width ih =>
      rw [finalRailUnderpassBlocksDirections, finalWalkEnd_append,
        finalRailUnderpassBlock_end, ih]
      apply finalPt_eq_iff.mpr
      simp
      omega

/-- The detoured rail still ends at the canonical lane-two track cell. -/
theorem finalDetouredRailDirections_endpoint (plane : ℤ) (width : ℕ) :
    finalWalkEnd (finalTypedRailCell plane width 0)
        (finalDetouredRailDirections width) =
  finalTypedRailCell plane width (finalTypedRailEndpoint width) := by
  rw [finalDetouredRailDirections, finalWalkEnd_append]
  simp only [finalTypedRailCell, finalWalkEnd, final_translate_west]
  rw [finalRailUnderpassBlocks_end]
  apply finalPt_eq_iff.mpr
  simp [finalRailHeadLane, finalTypedRailEndpoint]
  omega

/-- The recursive underpass tail ends at semantic boundary zero. -/
theorem finalRailUnderpassTailPath_last (plane : ℤ) (width : ℕ) :
    (finalRailUnderpassTailPath plane width).getLast? =
      some (finalRailPhaseOneCell plane 0) := by
  rw [finalRailUnderpassTailPath, finalWalkCells_getLast,
    finalRailPhaseOneCell, finalRailUnderpassBlocks_end]
  apply congrArg some
  apply finalPt_eq_iff.mpr
  omega

/-- One period contains twenty-four edges. -/
@[simp]
theorem length_finalRailUnderpassBlockDirections :
    finalRailUnderpassBlockDirections.length = 24 := by
  norm_num [finalRailUnderpassBlockDirections]

/-- `width` recursive underpass periods contain exactly `24*width` edges. -/
@[simp]
theorem length_finalRailUnderpassBlocksDirections (width : ℕ) :
    (finalRailUnderpassBlocksDirections width).length = 24 * width := by
  induction width with
  | zero => rfl
  | succ width ih =>
      simp [finalRailUnderpassBlocksDirections, ih]
      omega

/-- A width-`width` detoured rail uses `24*width+1` edges. -/
theorem length_finalDetouredRailDirections (width : ℕ) :
    (finalDetouredRailDirections width).length = 24 * width + 1 := by
  simp [finalDetouredRailDirections]

/-- The detoured rail therefore contains exactly `24*width+2` cells. -/
theorem length_finalDetouredRailPath (plane : ℤ) (width : ℕ) :
    (finalDetouredRailPath plane width).length = 24 * width + 2 := by
  rw [finalDetouredRailPath, finalWalkCells_length,
    length_finalDetouredRailDirections]

/-! ## 4. Chain and boundary normal forms -/

/-- The detoured rail is an explicit unit-step cubic-grid chain. -/
theorem finalDetouredRailPath_isChain (plane : ℤ) (width : ℕ) :
    List.IsChain Tile.Geometry.Adjacent
      (finalDetouredRailPath plane width) :=
  finalWalkCells_isChain _ _

/-- Every semantic block is an explicit unit-step chain. -/
theorem finalRailUnderpassBlockPath_isChain (plane : ℤ) (i : ℕ) :
    List.IsChain Tile.Geometry.Adjacent
      (finalRailUnderpassBlockPath plane i) :=
  finalWalkCells_isChain _ _

/-- The recursive block tail is an explicit unit-step chain. -/
theorem finalRailUnderpassTailPath_isChain (plane : ℤ) (width : ℕ) :
    List.IsChain Tile.Geometry.Adjacent
      (finalRailUnderpassTailPath plane width) :=
  finalWalkCells_isChain _ _

/-! ## 5. Structural simplicity -/

private theorem walkCells_eq_cons_tail (p : Tile.Geometry.Position 3)
    (ds : List (Tile.Geometry.Direction 3)) :
    finalWalkCells p ds = p :: (finalWalkCells p ds).tail := by
  have hne : finalWalkCells p ds ≠ [] := by
    intro hempty
    have hhead := finalWalkCells_head p ds
    rw [hempty] at hhead
    simp at hhead
  calc
    finalWalkCells p ds =
        (finalWalkCells p ds).head hne :: (finalWalkCells p ds).tail :=
      (List.cons_head_tail hne).symm
    _ = p :: (finalWalkCells p ds).tail := by
      have hhead := finalWalkCells_head p ds
      rw [List.head?_eq_some_head hne] at hhead
      exact congrArg (fun q => q :: (finalWalkCells p ds).tail)
        (Option.some.inj hhead)

/-- The closed trace of one underpass period does not visit a cell twice. -/
theorem finalRailUnderpassBlockPath_nodup (plane : ℤ) (i : ℕ) :
    (finalRailUnderpassBlockPath plane i).Nodup := by
  simp [finalRailUnderpassBlockPath, finalRailUnderpassBlockDirections,
    finalRailPhaseOneCell, finalWalkCells, final_translate_west,
    final_translate_down, final_translate_up, finalPt_eq_iff]
  all_goals omega

/-- Every cell of block `i` lies between its two semantic boundary lanes. -/
theorem finalRailUnderpassBlockPath_mem_x_bounds
    {plane : ℤ} {i : ℕ} {q : Tile.Geometry.Position 3}
    (h : q ∈ finalRailUnderpassBlockPath plane i) :
    20 * (i : ℤ) + 2 ≤ q 0 ∧ q 0 ≤ 20 * (i : ℤ) + 22 := by
  simp [finalRailUnderpassBlockPath, finalRailUnderpassBlockDirections,
    finalRailPhaseOneCell, finalWalkCells, final_translate_west,
    final_translate_down, final_translate_up] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  all_goals simp [finalPt]
  all_goals omega

private theorem finalRailUnderpassBlockPath_tail_x_lt
    {plane : ℤ} {i : ℕ} {q : Tile.Geometry.Position 3}
    (h : q ∈ (finalRailUnderpassBlockPath plane i).tail) :
    q 0 < 20 * (i : ℤ) + 22 := by
  simp [finalRailUnderpassBlockPath, finalRailUnderpassBlockDirections,
    finalRailPhaseOneCell, finalWalkCells, final_translate_west,
    final_translate_down, final_translate_up] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals simp [finalPt]
  all_goals omega

private theorem finalRailUnderpassBlock_end_eq (plane : ℤ) (i : ℕ) :
    finalWalkEnd (finalRailPhaseOneCell plane (i + 1))
        finalRailUnderpassBlockDirections =
      finalRailPhaseOneCell plane i := by
  rw [finalRailPhaseOneCell, finalRailUnderpassBlock_end,
    finalRailPhaseOneCell]
  apply finalPt_eq_iff.mpr
  omega

private theorem finalRailUnderpassTailPath_succ (plane : ℤ) (width : ℕ) :
    finalRailUnderpassTailPath plane (width + 1) =
      finalRailUnderpassBlockPath plane width ++
        (finalRailUnderpassTailPath plane width).tail := by
  rw [finalRailUnderpassTailPath, finalRailUnderpassBlocksDirections,
    finalWalkCells_append, finalRailUnderpassBlockPath,
    finalRailUnderpassBlock_end_eq]
  rfl

/-- The recursive tail stays inside the lane interval from two through its
starting semantic boundary. -/
theorem finalRailUnderpassTailPath_mem_x_bounds
    {plane : ℤ} {width : ℕ} {q : Tile.Geometry.Position 3}
    (h : q ∈ finalRailUnderpassTailPath plane width) :
    2 ≤ q 0 ∧ q 0 ≤ 20 * (width : ℤ) + 2 := by
  induction width with
  | zero =>
      simp [finalRailUnderpassTailPath, finalRailUnderpassBlocksDirections,
        finalRailPhaseOneCell, finalWalkCells] at h
      subst q
      simp [finalPt]
  | succ width ih =>
      rw [show width + 1 = Nat.succ width by rfl,
        finalRailUnderpassTailPath_succ] at h
      rcases List.mem_append.mp h with h | h
      · have bounds := finalRailUnderpassBlockPath_mem_x_bounds h
        omega
      · exact ⟨(ih (List.mem_of_mem_tail h)).1,
          le_trans (ih (List.mem_of_mem_tail h)).2 (by omega)⟩

private theorem finalRailUnderpassTailPath_tail_x_lt
    {plane : ℤ} {width : ℕ} {q : Tile.Geometry.Position 3}
    (h : q ∈ (finalRailUnderpassTailPath plane width).tail) :
    q 0 < 20 * (width : ℤ) + 2 := by
  induction width with
  | zero =>
      simp [finalRailUnderpassTailPath, finalRailUnderpassBlocksDirections,
        finalWalkCells] at h
  | succ width ih =>
      rw [show width + 1 = Nat.succ width by rfl,
        finalRailUnderpassTailPath_succ] at h
      unfold finalRailUnderpassBlockPath at h
      rw [finalWalkCells_append_tail] at h
      rcases List.mem_append.mp h with h | h
      · exact finalRailUnderpassBlockPath_tail_x_lt h
      · exact lt_trans (ih h) (by omega)

/-- The recursive concatenation of underpass blocks never revisits a cell. -/
theorem finalRailUnderpassTailPath_nodup (plane : ℤ) (width : ℕ) :
    (finalRailUnderpassTailPath plane width).Nodup := by
  induction width with
  | zero =>
      simp [finalRailUnderpassTailPath,
        finalRailUnderpassBlocksDirections, finalWalkCells]
  | succ width ih =>
      rw [show width + 1 = Nat.succ width by rfl,
        finalRailUnderpassTailPath_succ]
      apply List.Nodup.append
      · exact finalRailUnderpassBlockPath_nodup plane width
      · exact ih.tail
      · intro q hblock htail
        have lower := finalRailUnderpassBlockPath_mem_x_bounds hblock
        have upper := finalRailUnderpassTailPath_tail_x_lt htail
        omega

/-- The complete detoured rail, including its receipt-facing head, does not
visit a cell twice for any width. -/
theorem finalDetouredRailPath_nodup (plane : ℤ) (width : ℕ) :
    (finalDetouredRailPath plane width).Nodup := by
  have path_eq : finalDetouredRailPath plane width =
      finalTypedRailCell plane width 0 ::
        finalRailUnderpassTailPath plane width := by
    rw [finalDetouredRailPath, finalDetouredRailDirections,
      finalWalkCells_append]
    rw [show finalWalkEnd (finalTypedRailCell plane width 0) [finalWest] =
        finalRailPhaseOneCell plane width by
      simp only [finalWalkEnd]
      exact finalRailHead_west_eq_phaseOne plane width]
    change [finalTypedRailCell plane width 0,
        Tile.Geometry.Position.translate finalWest.step
          (finalTypedRailCell plane width 0)] ++
        (finalRailUnderpassTailPath plane width).tail =
      finalTypedRailCell plane width 0 ::
        finalRailUnderpassTailPath plane width
    rw [finalRailHead_west_eq_phaseOne]
    unfold finalRailUnderpassTailPath
    rw [walkCells_eq_cons_tail]
    rfl
  rw [path_eq, List.nodup_cons]
  constructor
  · intro h
    have bounds := finalRailUnderpassTailPath_mem_x_bounds h
    have hx : (finalTypedRailCell plane width 0) 0 =
        20 * (width : ℤ) + 3 := by
      simp [finalTypedRailCell, finalRailHeadLane, finalPt]
    omega
  · exact finalRailUnderpassTailPath_nodup plane width

/-- The first rail cell remains the existing receipt-facing head. -/
theorem finalDetouredRailPath_head (plane : ℤ) (width : ℕ) :
    (finalDetouredRailPath plane width).head? =
      some (finalTypedRailCell plane width 0) :=
  finalWalkCells_head _ _

/-- The last rail cell remains the canonical lane-two endpoint. -/
theorem finalDetouredRailPath_last (plane : ℤ) (width : ℕ) :
    (finalDetouredRailPath plane width).getLast? =
      some (finalTypedRailCell plane width (finalTypedRailEndpoint width)) := by
  rw [finalDetouredRailPath, finalWalkCells_getLast,
    finalDetouredRailDirections_endpoint]

/-- At width zero the detour degenerates to the original one-edge rail. -/
theorem finalDetouredRailPath_zero (plane : ℤ) :
    finalDetouredRailPath plane 0 =
      [finalPt 3 (plane + 1) 0, finalPt 2 (plane + 1) 0] := by
  norm_num [finalDetouredRailPath, finalDetouredRailDirections,
    finalRailUnderpassBlocksDirections,
    finalTypedRailCell, finalRailHeadLane, finalWalkCells,
    final_translate_west, finalPt_eq_iff]

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
