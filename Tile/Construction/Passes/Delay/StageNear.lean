/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.StageGeometry

@[expose] public section


/-! Conditional near-offset separation of source DELAY coordinate families.
Only offsets required by actual stage consumers are asserted. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.StageNear
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.SegmentGeometry
open Tile.Construction.Passes.Delay.Positions
open Tile.Construction.Passes.Delay.StageGeometry

/-- Physical coordinate separation at a stage-relative offset. -/
def NearApart (A B : List (Position 3)) (m n : Int) : Prop :=
  ∀ q ∈ A, ∀ r ∈ B, Position.translate (pos (32*m) (17*n) 0) q ≠ r

private def upperBand (A : List (Position 3)) : List (Position 3) :=
  A.filter (fun q => decide (16 ≤ q 1))

private def lowerBand (A : List (Position 3)) : List (Position 3) :=
  A.filter (fun q => decide (q 1 ≤ 8))

/-- Bounds restrict a possible consecutive-generation intersection to two
small coordinate bands.  The reduction is independent of tile labels. -/
private theorem adjacent_of_bands (A B : List (Position 3))
    (hA : Bounded (-1) A) (hB : Bounded (-1) B)
    (hband : NearApart (upperBand A) (lowerBand B) 0 (-1)) :
    NearApart A B 0 (-1) := by
  intro q hq r hr heq
  have hy := congrFun heq 1
  simp [Position.translate_apply,pos] at hy
  have ha := hA q hq
  have hb := hB r hr
  apply hband q (List.mem_filter.mpr ⟨hq,?_⟩) r (List.mem_filter.mpr ⟨hr,?_⟩) heq
  · simp only [decide_eq_true_eq]
    omega
  · simp only [decide_eq_true_eq]
    omega

private theorem reader_upper_empty (b : Bool) : upperBand (readerPositions b) = [] := by
  cases b <;> decide

private theorem guide_upper_empty : upperBand guidePositions = [] := by decide

private theorem upper_station (p : Parity) (b w : Bool) :
    upperBand (stationPositions p b w) =
      upperBand (nativeStorePositions p b w) ++ upperBand (nativeReturnPositions p w) := by
  simp only [stationPositions,upperBand,List.filter_append]
  change upperBand (readerPositions b) ++ upperBand (nativeStorePositions p b w) ++
    upperBand (nativeReturnPositions p w) ++ upperBand guidePositions ++ [] = _
  rw [reader_upper_empty,guide_upper_empty]
  simp [upperBand]

private theorem store_reader_band (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (nativeStorePositions p b bp)) (lowerBand (readerPositions bp)) 0
        (-1) := by
  unfold NearApart
  cases p <;> cases b <;> cases bp <;> cases bq <;> decide

private theorem store_store_band (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (nativeStorePositions p b bp))
        (lowerBand (nativeStorePositions p.flip bp bq)) 0 (-1) := by
  unfold NearApart
  cases p <;> cases b <;> cases bp <;> cases bq <;> decide

private theorem store_return_band (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (nativeStorePositions p b bp))
        (lowerBand (nativeReturnPositions p.flip bq)) 0 (-1) := by
  unfold NearApart
  cases p <;> cases b <;> cases bp <;> cases bq <;> decide

private theorem store_guide_band (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (nativeStorePositions p b bp)) (lowerBand (guidePositions)) 0 (-1) := by
  unfold NearApart
  cases p <;> cases b <;> cases bp <;> cases bq <;> decide

private theorem store_fork_band (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (nativeStorePositions p b bp)) (lowerBand ([pos 31 1 0])) 0 (-1) := by
  unfold NearApart
  cases p <;> cases b <;> cases bp <;> cases bq <;> decide

private theorem return_reader_band (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (nativeReturnPositions p bp)) (lowerBand (readerPositions bp)) 0 (-1) := by
  unfold NearApart
  cases p <;> cases b <;> cases bp <;> cases bq <;> decide

private theorem return_store_band (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (nativeReturnPositions p bp))
        (lowerBand (nativeStorePositions p.flip bp bq)) 0 (-1) := by
  unfold NearApart
  cases p <;> cases b <;> cases bp <;> cases bq <;> decide

private theorem return_return_band (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (nativeReturnPositions p bp)) (lowerBand (nativeReturnPositions p.flip bq))
        0 (-1) := by
  unfold NearApart
  cases p <;> cases b <;> cases bp <;> cases bq <;> decide

private theorem return_guide_band (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (nativeReturnPositions p bp)) (lowerBand (guidePositions)) 0 (-1) := by
  unfold NearApart
  cases p <;> cases b <;> cases bp <;> cases bq <;> decide

private theorem return_fork_band (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (nativeReturnPositions p bp)) (lowerBand ([pos 31 1 0])) 0 (-1) := by
  unfold NearApart
  cases p <;> cases b <;> cases bp <;> cases bq <;> decide

private theorem station_bands_apart (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (stationPositions p b bp))
      (lowerBand (stationPositions p.flip bp bq)) 0 (-1) := by
  rw [upper_station]
  intro q hq r hr
  simp only [List.mem_append] at hq
  simp only [lowerBand,stationPositions,List.filter_append,List.mem_append] at hr
  rcases hq with hs | ht <;> rcases hr with (((hr | hr) | hr) | hr) | hr
  · exact store_reader_band p b bp bq q hs r hr
  · exact store_store_band p b bp bq q hs r hr
  · exact store_return_band p b bp bq q hs r hr
  · exact store_guide_band p b bp bq q hs r hr
  · exact store_fork_band p b bp bq q hs r hr
  · exact return_reader_band p b bp bq q ht r hr
  · exact return_store_band p b bp bq q ht r hr
  · exact return_return_band p b bp bq q ht r hr
  · exact return_guide_band p b bp bq q ht r hr
  · exact return_fork_band p b bp bq q ht r hr

/-- The next generation reads precisely the bit written by this station.
Only the intersecting source-coordinate bands enter the finite check. -/
theorem station_next_generation_apart (p : Parity) (b bp bq : Bool) :
    NearApart (stationPositions p b bp) (stationPositions p.flip bp bq) 0 (-1) :=
  adjacent_of_bands _ _ (station_bound p b bp) (station_bound p.flip bp bq)
    (station_bands_apart p b bp bq)


#print axioms station_next_generation_apart
end Tile.Construction.Passes.Delay.StageNear
