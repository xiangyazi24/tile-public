/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.StageNear

@[expose] public section


/-! Small source rectangles restrict conditional stage contacts before
checking the component coordinates. No stock or key catalogue is involved. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.StageBoxes
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Positions
open Tile.Construction.Passes.Delay.StageGeometry
open Tile.Construction.Passes.Delay.SegmentGeometry
open Tile.Construction.Passes.Delay.StageNear

structure Rect where
  xlo : Int
  xhi : Int
  ylo : Int
  yhi : Int

def InRect (R : Rect) (q : Position 3) : Prop :=
  R.xlo ≤ q 0 ∧ q 0 ≤ R.xhi ∧ R.ylo ≤ q 1 ∧ q 1 ≤ R.yhi

instance (R : Rect) (q : Position 3) : Decidable (InRect R q) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def Encloses (R : Rect) (A : List (Position 3)) : Prop := ∀ q ∈ A, InRect R q

/-- Keep only points whose translated positions can lie in the other
family's rectangle. The filter is a necessary condition, not a certificate. -/
def clip (R : Rect) (m n : Int) (A : List (Position 3)) : List (Position 3) :=
  A.filter fun q => decide (InRect R (Position.translate (pos (32*m) (17*n) 0) q))

/-- A collision belongs to both clipped lists. -/
theorem apart_of_clip (A B : List (Position 3)) (RA RB : Rect) (m n : Int)
    (hA : Encloses RA A) (hB : Encloses RB B)
    (h : NearApart (clip RB m n A) (clip RA (-m) (-n) B) m n) :
    NearApart A B m n := by
  intro q hq r hr heq
  apply h q (List.mem_filter.mpr ⟨hq,?_⟩) r (List.mem_filter.mpr ⟨hr,?_⟩) heq
  · simp only [decide_eq_true_eq]
    rw [heq]
    exact hB r hr
  · simp only [decide_eq_true_eq]
    have hback : Position.translate (pos (32 * -m) (17 * -n) 0) r = q := by
      rw [← heq]
      funext i
      fin_cases i <;> simp [Position.translate_apply,pos] <;> ring
    rw [hback]
    exact hA q hq

def stationRect : Rect := ⟨-3,31,-1,20⟩
def segmentRect : Rect := ⟨-1,32,8,19⟩
def headRect : Rect := ⟨-3,1,8,25⟩

private theorem reader_rect (b : Bool) : Encloses stationRect (readerPositions b) := by
  unfold Encloses
  cases b <;> decide

private theorem store_rect (p : Parity) (b w : Bool) :
    Encloses stationRect (nativeStorePositions p b w) := by
  unfold Encloses
  cases p <;> cases b <;> cases w <;> decide

private theorem return_rect (p : Parity) (w : Bool) :
    Encloses stationRect (nativeReturnPositions p w) := by
  unfold Encloses
  cases p <;> cases w <;> decide

private theorem guide_rect : Encloses stationRect guidePositions := by
  unfold Encloses
  decide

/-- The station occupies y≤20; the reset segment and head begin at y=8.
This rules out their forward-generation contact without a pair census. -/
theorem station_rect (p : Parity) (b w : Bool) :
    Encloses stationRect (stationPositions p b w) := by
  intro q hq
  simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hq
  rcases hq with hr | hs | ht | hg | hf
  · exact reader_rect b q hr
  · exact store_rect p b w q hs
  · exact return_rect p w q ht
  · exact guide_rect q hg
  · subst q; decide

theorem segment_rect (first : Bool) : Encloses segmentRect (segmentPositions first) := by
  unfold Encloses
  cases first <;> decide

theorem head_rect : Encloses headRect headGeom := by
  unfold Encloses
  decide

/-- Disjoint y intervals suffice for any horizontal offset. -/
theorem apart_of_y (A B : List (Position 3)) (RA RB : Rect) (m n : Int)
    (hA : Encloses RA A) (hB : Encloses RB B) (hy : RA.yhi + 17*n < RB.ylo) :
    NearApart A B m n := by
  intro q hq r hr heq
  have ha := hA q hq
  have hb := hB r hr
  have he := congrFun heq 1
  simp only [InRect] at ha hb
  simp [Position.translate_apply,pos] at he
  omega

theorem station_next_segment_apart (p : Parity) (b w first : Bool) (m : Int) :
    NearApart (stationPositions p b w) (segmentPositions first) m (-1) :=
  apart_of_y _ _ _ _ _ _ (station_rect p b w) (segment_rect first) (by decide)

theorem station_next_head_apart (p : Parity) (b w : Bool) (m : Int) :
    NearApart (stationPositions p b w) headGeom m (-1) :=
  apart_of_y _ _ _ _ _ _ (station_rect p b w) head_rect (by decide)


/-- Disjoint x intervals suffice at any generation offset. -/
theorem apart_of_x (A B : List (Position 3)) (RA RB : Rect) (m n : Int)
    (hA : Encloses RA A) (hB : Encloses RB B) (hx : RB.xhi < RA.xlo + 32*m) :
    NearApart A B m n := by
  intro q hq r hr heq
  have ha := hA q hq
  have hb := hB r hr
  have he := congrFun heq 0
  simp only [InRect] at ha hb
  simp [Position.translate_apply,pos] at he
  omega

private theorem reader_same_head (b : Bool) : NearApart (readerPositions b) headGeom 0 0 := by
  apply apart_of_clip _ _ stationRect headRect _ _ (reader_rect b) head_rect
  unfold NearApart
  cases b <;> decide

private theorem store_same_head (p : Parity) (b w : Bool) :
    NearApart (nativeStorePositions p b w) headGeom 0 0 := by
  apply apart_of_clip _ _ stationRect headRect _ _ (store_rect p b w) head_rect
  unfold NearApart
  cases p <;> cases b <;> cases w <;> decide

private theorem return_same_head (p : Parity) (w : Bool) :
    NearApart (nativeReturnPositions p w) headGeom 0 0 := by
  apply apart_of_clip _ _ stationRect headRect _ _ (return_rect p w) head_rect
  unfold NearApart
  cases p <;> cases w <;> decide

private theorem guide_same_head  : NearApart (guidePositions) headGeom 0 0 := by
  apply apart_of_clip _ _ stationRect headRect _ _ (guide_rect) head_rect
  unfold NearApart
  skip <;> decide

private theorem fork_same_head  : NearApart ([pos 31 1 0]) headGeom 0 0 := by
  apply apart_of_clip _ _ stationRect headRect _ _ ((by unfold Encloses; decide)) head_rect
  unfold NearApart
  skip <;> decide

private theorem reader_same_segment (b : Bool) (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    NearApart (readerPositions b) (segmentPositions first) m 0 := by
  apply apart_of_clip _ _ stationRect segmentRect _ _ (reader_rect b) (segment_rect first)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> cases b <;> cases first <;> decide

private theorem store_same_segment (p : Parity) (b w : Bool) (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    NearApart (nativeStorePositions p b w) (segmentPositions first) m 0 := by
  apply apart_of_clip _ _ stationRect segmentRect _ _ (store_rect p b w) (segment_rect first)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> cases p <;> cases b <;> cases w <;> cases first <;> decide

private theorem return_same_segment (p : Parity) (w : Bool) (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    NearApart (nativeReturnPositions p w) (segmentPositions first) m 0 := by
  apply apart_of_clip _ _ stationRect segmentRect _ _ (return_rect p w) (segment_rect first)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> cases p <;> cases w <;> cases first <;> decide

private theorem guide_same_segment  (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    NearApart (guidePositions) (segmentPositions first) m 0 := by
  apply apart_of_clip _ _ stationRect segmentRect _ _ (guide_rect) (segment_rect first)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> skip <;> cases first <;> decide

private theorem fork_same_segment  (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    NearApart ([pos 31 1 0]) (segmentPositions first) m 0 := by
  apply apart_of_clip _ _ stationRect segmentRect _ _ ((by unfold Encloses; decide))
      (segment_rect first)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> skip <;> cases first <;> decide

/-- Same-generation source pieces are separated within one pitch. -/
theorem station_same_segment_apart (p : Parity) (b w first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    NearApart (stationPositions p b w) (segmentPositions first) m 0 := by
  intro q hq r hr
  simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hq
  rcases hq with h | h | h | h | h
  · exact reader_same_segment b first m hm q h r hr
  · exact store_same_segment p b w first m hm q h r hr
  · exact return_same_segment p w first m hm q h r hr
  · exact guide_same_segment first m hm q h r hr
  · subst q; exact fork_same_segment first m hm _ (by simp) r hr

/-- The reset head has index at least the station index. -/
theorem station_same_head_apart (p : Parity) (b w : Bool) (m : Int)
    (hm : m = 0 ∨ m = 1) : NearApart (stationPositions p b w) headGeom m 0 := by
  rcases hm with rfl | rfl
  · intro q hq r hr
    simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hq
    rcases hq with h | h | h | h | h
    · exact reader_same_head b q h r hr
    · exact store_same_head p b w q h r hr
    · exact return_same_head p w q h r hr
    · exact guide_same_head q h r hr
    · subst q; exact fork_same_head _ (by simp) r hr
  · exact apart_of_x _ _ _ _ _ _ (station_rect p b w) head_rect (by decide)

private theorem segment_next_reader (b : Bool) (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) (hf : first = true → 0 ≤ m) :
    NearApart (segmentPositions first) (readerPositions b) m (-1) := by
  apply apart_of_clip _ _ segmentRect stationRect _ _ (segment_rect first) (reader_rect b)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> cases first <;> cases b
  all_goals first | (have h := hf rfl; omega) | decide

private theorem head_next_reader (b : Bool) (m : Int) (hm : m = -1 ∨ m = 0) :
    NearApart headGeom (readerPositions b) m (-1) := by
  apply apart_of_clip _ _ headRect stationRect _ _ head_rect (reader_rect b)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases b <;> decide

private theorem segment_next_store (p : Parity) (b w : Bool) (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) (hf : first = true → 0 ≤ m) :
    NearApart (segmentPositions first) (nativeStorePositions p b w) m (-1) := by
  apply apart_of_clip _ _ segmentRect stationRect _ _ (segment_rect first) (store_rect p b w)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> cases first <;> cases p <;> cases b <;> cases w
  all_goals first | (have h := hf rfl; omega) | decide

private theorem head_next_store (p : Parity) (b w : Bool) (m : Int) (hm : m = -1 ∨ m = 0) :
    NearApart headGeom (nativeStorePositions p b w) m (-1) := by
  apply apart_of_clip _ _ headRect stationRect _ _ head_rect (store_rect p b w)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases b <;> cases w <;> decide

private theorem segment_next_return (p : Parity) (w : Bool) (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) (hf : first = true → 0 ≤ m) :
    NearApart (segmentPositions first) (nativeReturnPositions p w) m (-1) := by
  apply apart_of_clip _ _ segmentRect stationRect _ _ (segment_rect first) (return_rect p w)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> cases first <;> cases p <;> cases w
  all_goals first | (have h := hf rfl; omega) | decide

private theorem head_next_return (p : Parity) (w : Bool) (m : Int) (hm : m = -1 ∨ m = 0) :
    NearApart headGeom (nativeReturnPositions p w) m (-1) := by
  apply apart_of_clip _ _ headRect stationRect _ _ head_rect (return_rect p w)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases w <;> decide

private theorem segment_next_guide  (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) (hf : first = true → 0 ≤ m) :
    NearApart (segmentPositions first) (guidePositions) m (-1) := by
  apply apart_of_clip _ _ segmentRect stationRect _ _ (segment_rect first) (guide_rect)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> cases first <;> skip
  all_goals first | (have h := hf rfl; omega) | decide

private theorem head_next_guide  (m : Int) (hm : m = -1 ∨ m = 0) :
    NearApart headGeom (guidePositions) m (-1) := by
  apply apart_of_clip _ _ headRect stationRect _ _ head_rect (guide_rect)
  unfold NearApart
  rcases hm with rfl | rfl <;> skip <;> decide

private theorem segment_next_fork  (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) (hf : first = true → 0 ≤ m) :
    NearApart (segmentPositions first) ([pos 31 1 0]) m (-1) := by
  apply apart_of_clip _ _ segmentRect stationRect _ _ (segment_rect first)
      ((by unfold Encloses; decide))
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> cases first <;> skip
  all_goals first | (have h := hf rfl; omega) | decide

private theorem head_next_fork  (m : Int) (hm : m = -1 ∨ m = 0) :
    NearApart headGeom ([pos 31 1 0]) m (-1) := by
  apply apart_of_clip _ _ headRect stationRect _ _ head_rect ((by unfold Encloses; decide))
  unfold NearApart
  rcases hm with rfl | rfl <;> skip <;> decide

/-- The first reset segment is at index zero; later segments may have
stations on either side. This is precisely the stage's index condition. -/
theorem segment_next_station_apart (p : Parity) (b w first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) (hf : first = true → 0 ≤ m) :
    NearApart (segmentPositions first) (stationPositions p b w) m (-1) := by
  intro q hq r hr
  simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hr
  rcases hr with h | h | h | h | h
  · exact segment_next_reader b first m hm hf q hq r h
  · exact segment_next_store p b w first m hm hf q hq r h
  · exact segment_next_return p w first m hm hf q hq r h
  · exact segment_next_guide first m hm hf q hq r h
  · subst r; exact segment_next_fork first m hm hf q hq _ (by simp)

theorem head_next_station_apart (p : Parity) (b w : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0) :
    NearApart headGeom (stationPositions p b w) m (-1) := by
  intro q hq r hr
  simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hr
  rcases hr with h | h | h | h | h
  · exact head_next_reader b m hm q hq r h
  · exact head_next_store p b w m hm q hq r h
  · exact head_next_return p w m hm q hq r h
  · exact head_next_guide m hm q hq r h
  · subst r; exact head_next_fork m hm q hq _ (by simp)

/-- Segment generations are separated by their y intervals. -/
theorem segment_next_segment_apart (first next : Bool) (m : Int) :
    NearApart (segmentPositions first) (segmentPositions next) m (-1) :=
  apart_of_y _ _ _ _ _ _ (segment_rect first) (segment_rect next) (by decide)

theorem segment_next_head_apart (first : Bool) (m : Int) :
    NearApart (segmentPositions first) headGeom m (-1) :=
  apart_of_y _ _ _ _ _ _ (segment_rect first) head_rect (by decide)

/-- Same-generation segments do not reach west beyond the reset head. -/
theorem segment_same_head_apart (first : Bool) (m : Int) (hm : m = 0 ∨ m = 1) :
    NearApart (segmentPositions first) headGeom m 0 := by
  rcases hm with rfl | rfl
  · apply apart_of_clip _ _ segmentRect headRect _ _ (segment_rect first) head_rect
    unfold NearApart
    cases first <;> decide
  · exact apart_of_x _ _ _ _ _ _ (segment_rect first) head_rect (by decide)

/-- In a later round no segment lies west of the previous head index. -/
theorem head_next_segment_apart (first : Bool) (m : Int) (hm : m = -1 ∨ m = 0) :
    NearApart headGeom (segmentPositions first) m (-1) := by
  apply apart_of_clip _ _ headRect segmentRect _ _ head_rect (segment_rect first)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases first <;> decide

theorem head_next_head_apart : NearApart headGeom headGeom 0 (-1) := by
  apply apart_of_clip _ _ headRect headRect _ _ head_rect head_rect
  unfold NearApart
  decide


private theorem reader_y_low (b : Bool) : ∀ q ∈ readerPositions b, q 1 ≤ 9 := by
  cases b <;> decide
private theorem guide_y_low : ∀ q ∈ guidePositions, q 1 ≤ 9 := by decide

private theorem store_reader_cross (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) : NearApart (nativeStorePositions p b w) (readerPositions br) m (-1) := by
  apply apart_of_clip _ _ stationRect stationRect _ _ (store_rect p b w) (reader_rect br)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases b <;> cases w <;> cases br <;> decide

private theorem store_store_cross (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) : NearApart (nativeStorePositions p b w) (nativeStorePositions pr br wr) m
        (-1) := by
  apply apart_of_clip _ _ stationRect stationRect _ _ (store_rect p b w) (store_rect pr br wr)
  unfold NearApart
  rcases hm with
      rfl | rfl <;> cases
                      p <;> cases pr <;> cases b <;> cases w <;> cases br <;> cases wr <;> decide

private theorem store_return_cross (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) : NearApart (nativeStorePositions p b w) (nativeReturnPositions pr wr) m
        (-1) := by
  apply apart_of_clip _ _ stationRect stationRect _ _ (store_rect p b w) (return_rect pr wr)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases pr <;> cases b <;> cases w <;> cases wr <;> decide

private theorem store_guide_cross (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) : NearApart (nativeStorePositions p b w) (guidePositions) m (-1) := by
  apply apart_of_clip _ _ stationRect stationRect _ _ (store_rect p b w) (guide_rect)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases b <;> cases w <;> decide

private theorem store_fork_cross (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) : NearApart (nativeStorePositions p b w) ([pos 31 1 0]) m (-1) := by
  apply apart_of_clip _ _ stationRect stationRect _ _ (store_rect p b w)
      ((by unfold Encloses; decide))
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases b <;> cases w <;> decide

private theorem return_reader_cross (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) : NearApart (nativeReturnPositions p w) (readerPositions br) m (-1) := by
  apply apart_of_clip _ _ stationRect stationRect _ _ (return_rect p w) (reader_rect br)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases w <;> cases br <;> decide

private theorem return_store_cross (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) : NearApart (nativeReturnPositions p w) (nativeStorePositions pr br wr) m
        (-1) := by
  apply apart_of_clip _ _ stationRect stationRect _ _ (return_rect p w) (store_rect pr br wr)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases pr <;> cases w <;> cases br <;> cases wr <;> decide

private theorem return_return_cross (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) : NearApart (nativeReturnPositions p w) (nativeReturnPositions pr wr) m
        (-1) := by
  apply apart_of_clip _ _ stationRect stationRect _ _ (return_rect p w) (return_rect pr wr)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases pr <;> cases w <;> cases wr <;> decide

private theorem return_guide_cross (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) : NearApart (nativeReturnPositions p w) (guidePositions) m (-1) := by
  apply apart_of_clip _ _ stationRect stationRect _ _ (return_rect p w) (guide_rect)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases w <;> decide

private theorem return_fork_cross (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) : NearApart (nativeReturnPositions p w) ([pos 31 1 0]) m (-1) := by
  apply apart_of_clip _ _ stationRect stationRect _ _ (return_rect p w)
      ((by unfold Encloses; decide))
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases w <;> decide

/-- Adjacent columns in consecutive generations are separated regardless
of their data bits. Same-column separation uses the matched write/read bit. -/
theorem station_cross_generation_apart (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) :
    NearApart (stationPositions p b w) (stationPositions pr br wr) m (-1) := by
  intro q hq r hr heq
  have hlo := (station_rect pr br wr r hr).2.2.1
  have hy := congrFun heq 1
  simp [Position.translate_apply,pos] at hy
  have hu : 16 ≤ q 1 := by change -1 ≤ r 1 at hlo; omega
  simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hq
  rcases hq with hread | hstore | hret | hguide | hfork
  · have := reader_y_low b q hread; omega
  · simp only [stationPositions,List.mem_append,or_assoc] at hr
    rcases hr with h | h | h | h | h
    · exact store_reader_cross p pr b w br wr m hm q hstore r h heq
    · exact store_store_cross p pr b w br wr m hm q hstore r h heq
    · exact store_return_cross p pr b w br wr m hm q hstore r h heq
    · exact store_guide_cross p pr b w br wr m hm q hstore r h heq
    · exact store_fork_cross p pr b w br wr m hm q hstore r h heq
  · simp only [stationPositions,List.mem_append,or_assoc] at hr
    rcases hr with h | h | h | h | h
    · exact return_reader_cross p pr b w br wr m hm q hret r h heq
    · exact return_store_cross p pr b w br wr m hm q hret r h heq
    · exact return_return_cross p pr b w br wr m hm q hret r h heq
    · exact return_guide_cross p pr b w br wr m hm q hret r h heq
    · exact return_fork_cross p pr b w br wr m hm q hret r h heq
  · have := guide_y_low q hguide; omega
  · subst q; norm_num [pos] at hu

#print axioms station_rect
#print axioms station_cross_generation_apart
#print axioms segment_next_station_apart
#print axioms head_next_station_apart
#print axioms segment_next_segment_apart
#print axioms segment_next_head_apart
#print axioms segment_same_head_apart
#print axioms head_next_segment_apart
#print axioms head_next_head_apart
#print axioms station_same_segment_apart
#print axioms station_same_head_apart
#print axioms station_next_segment_apart
#print axioms station_next_head_apart
end Tile.Construction.Passes.Delay.StageBoxes
