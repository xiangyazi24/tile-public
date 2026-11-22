/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.IndexedRoute
public import Tile.Construction.Passes.Delay.PrefixAdjacency
public import Tile.Construction.Passes.Delay.PrefixReceivers
public import Tile.Construction.Passes.Delay.SegmentReceivers
public import Tile.Construction.Passes.Delay.StageGeometry
public import Tile.Construction.Passes.Delay.SegmentRoute
public import Tile.Construction.Passes.Delay.ContinuingGeometry
public import Tile.Construction.Passes.Delay.SegmentStarts

@[expose] public section


/-! Indexed continuing prefix, reset fork, and first lower receiver. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.ContinuingIndexed
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.StageGeometry
open Tile.Construction.Passes.Delay.PrefixIndexed (count pointPosition_injective)
open Tile.Construction.Passes.Delay.IndexedRoute Tile.Construction.Passes.Delay.ContinuingGeometry

def forkMove (μ : Mode) (p : Parity) (s : DState) : PhysicalMove 3 Label :=
  (pos 31 8 5,tailForkTile μ p (keyOf s))
def lowerMove (μ : Mode) (p : Parity) (s : DState) : PhysicalMove 3 Label :=
  Tile.Construction.Passes.Delay.SegmentRoute.lowerMove μ p (keyOf s) true
      (Tile.Construction.Passes.Delay.SegmentStarts.lowerZero true)

theorem lowerMove_position (μ : Mode) (p : Parity) (s : DState) :
    (lowerMove μ p s).1 = pos 31 8 4 := by rfl

def sourceMoves (μ : Mode) (p : Parity) (s : DState) : List (PhysicalMove 3 Label) :=
  prefixPiece μ p (keyOf s) 31 0 ++ [forkMove μ p s,lowerMove μ p s]
def sourceMove (μ : Mode) (p : Parity) (s : DState) (n : Nat) : PhysicalMove 3 Label :=
  ((sourceMoves μ p s)[n]?).getD (lowerMove μ p s)

theorem source_length (μ : Mode) (p : Parity) (s : DState) :
    (sourceMoves μ p s).length = count s+2 := by simp [sourceMoves,prefixPiece,count]

theorem source_prefix (μ : Mode) (p : Parity) (s : DState) (n : Nat) (hn : n < count s) :
    sourceMove μ p s n = Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove μ p s n := by
  have hl : n < (prefixPiece μ p (keyOf s) 31 0).length := by simpa [prefixPiece,count] using hn
  simp [sourceMove,sourceMoves,Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove,
      List.getElem?_append,hl]

theorem source_fork (μ : Mode) (p : Parity) (s : DState) :
    sourceMove μ p s (count s) = forkMove μ p s := by
  simp [sourceMove,sourceMoves,prefixPiece,count,List.getElem?_append]

theorem source_lower (μ : Mode) (p : Parity) (s : DState) :
    sourceMove μ p s (count s+1) = lowerMove μ p s := by
  simp [sourceMove,sourceMoves,prefixPiece,count,List.getElem?_append]

theorem source_eq_range (μ : Mode) (p : Parity) (s : DState) :
    sourceMoves μ p s = (List.range (count s+2)).map (sourceMove μ p s) := by
  apply List.ext_getElem
  · simp [source_length]
  · intro n hn hm
    simp only [List.getElem_map,List.getElem_range]
    simp [sourceMove,hn]

/-- Column exclusion transfers through the exact source placement map. -/
theorem prefix_position_avoids (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) (z : Int) :
    pos 31 8 z ∉ (prefixPiece μ p (keyOf s) 31 0).map Prod.fst := by
  rw [prefixPiece_positions]
  intro h
  obtain ⟨i,hi,he⟩ := List.mem_map.mp h
  apply prefix_avoids s hs z
  have hp : point (prefixPoints 31 0 (keyOf s)) i = (31,8,z) :=
    pointPosition_injective he
  rw [←hp]
  exact List.getElem_mem _

theorem source_nodup (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    ((sourceMoves μ p s).map Prod.fst).Nodup := by
  simp only [sourceMoves,List.map_append,List.map_cons,List.map_nil,forkMove,lowerMove_position]
  rw [List.nodup_append]
  refine ⟨Tile.Construction.Passes.Delay.PrefixIndexed.source_nodup μ p s,?_,?_⟩
  · simp [pos]
  · intro a ha b hb he
    simp only [List.mem_cons,List.mem_singleton,List.mem_nil_iff,or_false] at hb
    rcases hb with rfl | rfl
    · exact prefix_position_avoids μ p s hs 5 (he ▸ ha)
    · exact prefix_position_avoids μ p s hs 4 (he ▸ ha)

def occupied (μ : Mode) (p : Parity) (s : DState) (n : Nat) : Finset (Position 3) :=
  rangeOccupied {pos 31 1 0,pos 31 8 6} (sourceMove μ p s) n

/-- The old prefix cut embeds in the continuing cut before the same source index. -/
theorem prefix_occupied_subset (μ : Mode) (p : Parity) (s : DState)
    (n : Nat) (hn : n ≤ count s) :
    Tile.Construction.Passes.Delay.PrefixIndexed.prefixOccupied μ p s n ⊆ occupied μ p s n := by
  intro q h
  rcases Finset.mem_union.mp h with hb | hp
  · apply Finset.mem_union_left; simpa using Or.inl (Finset.mem_singleton.mp hb)
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hp
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨j,hj,?_⟩
    rw [source_prefix μ p s j (by have := Finset.mem_range.mp hj; omega)]
    exact he

/-- Every valid future index is absent from the two blockers and all earlier indices. -/
theorem future_vacant (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (n m : Nat) (hnm : n ≤ m) (hm : m < count s+2) :
    (sourceMove μ p s m).1 ∉ occupied μ p s n := by
  intro h
  rcases Finset.mem_union.mp h with hb | hp
  · by_cases hpre : m < count s
    · rw [source_prefix μ p s m hpre] at hb
      rcases Finset.mem_insert.mp hb with he | he
      · apply Tile.Construction.Passes.Delay.PrefixIndexed.future_vacant μ p s 0 m (by omega) hpre
        exact Finset.mem_union_left _ (Finset.mem_singleton.mpr he)
      · have he := Finset.mem_singleton.mp he
        apply prefix_position_avoids μ p s hs 6
        rw [←he,Tile.Construction.Passes.Delay.PrefixIndexed.source_eq_range]
        exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨m,List.mem_range.mpr hpre,rfl⟩,rfl⟩
    · have he : m = count s ∨ m = count s+1 := by omega
      rcases he with rfl | rfl
      · simpa [source_fork,forkMove,pos] using hb
      · simpa [source_lower,lowerMove_position,pos] using hb
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hp
    have hjn := Finset.mem_range.mp hj
    have hj' : j < (sourceMoves μ p s).length := by rw [source_length]; omega
    have hm' : m < (sourceMoves μ p s).length := by rw [source_length]; exact hm
    simp only [sourceMove,List.getElem?_eq_getElem hj',List.getElem?_eq_getElem hm',
        Option.getD_some] at he
    have hnd := source_nodup μ p s hs
    have hij : j = m := (hnd.getElem_inj_iff
      (hi := by simpa using hj') (hj := by simpa using hm')).mp (by
        simpa only [List.getElem_map] using he)
    omega

/-- The last serial index is physically east of the fork. -/
theorem last_position (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (i : Fin (count s)) (hi : i.val+1 = count s) :
    (sourceMove μ p s i.val).1 = pos 32 8 5 := by
  rw [source_prefix μ p s i.val i.isLt,Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove_at μ
      p s i]
  have hp := prefix_last s hs
  rw [List.getLast?_eq_getElem?] at hp
  have he : (prefixPoints 31 0 (keyOf s)).length-1 = i.val := by change count s-1 = i.val; omega
  rw [he,List.getElem?_eq_getElem i.isLt] at hp
  have hpoint : point (prefixPoints 31 0 (keyOf s)) i = (32,8,5) := by simpa [point] using hp
  rw [hpoint]
  rfl

#print axioms future_vacant
#print axioms last_position
#print axioms source_nodup
#print axioms prefix_occupied_subset
end Tile.Construction.Passes.Delay.ContinuingIndexed
