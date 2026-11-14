/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralReceivers
public import Tile.Section4.Round3.PassDriver

@[expose] public section


/-! The source station generator in the actual driver-frame interface.  This
uses the same `stationPiece` family image as the U4 inventory.  Obligation
proofs and replacement of the generated control-state dependency are
separate; this definition is not a forcing theorem. -/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralPassDriver

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.Round3.PassDriver
open Tile.Section4.U4.DelayStructuralReader
open Tile.Section4.U4.DelayStructuralGuide
open Tile.Section4.U4.DelayStructuralReturn
open Tile.Section4.U4.DelayStructuralStore
open Tile.Section4.U4.DelayStructuralStation
open Tile.Section4.U4.DelayStructuralRoutePrefix
open Tile.Section4.U4.DelayStructuralRouteGeometry
open Tile.Section4.U4.DelayStructuralCore

def localMoves (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (PhysicalMove 3 DelayStructuralCore.Label) :=
  stationPiece μ p s b

def luTile (μ : Mode) (p : Parity) (s : DState) :
    PhysicalTile 3 DelayStructuralCore.Label :=
  readerTile μ p s false .lu

/-- The first keyed reset route row, with a total fallback for dormant keys.
A dormant key is never a live final exit of the pass driver. -/
def headTile (μ : Mode) (p : Parity) (t : DState) :
    PhysicalTile 3 DelayStructuralCore.Label :=
  ((prefixPiece μ p (keyOf t) 31 0).head?).map Prod.snd |>.getD (luTile μ p t)

def exitGuard (final : Bool) : Position 3 :=
  if final then pos 31 1 1 else pos 31 2 0

def readGuard (b : Bool) : Position 3 :=
  if b then pos 2 0 0 else pos 2 2 0

def driver (μ : Mode) (p : Parity) : Driver 3 DelayStructuralCore.Label where
  State := DState
  step := fun s b => (delta s b).2
  shift := pos (-32) 0 0
  template := localMoves μ p
  first := fun s _ => (pos (-1) 1 1, luTile μ p s)
  exit := fun s b final =>
    if final then (pos 31 2 0, headTile μ p (delta s b).2)
    else (pos 31 1 1, luTile μ p (delta s b).2)
  carried := fun _ b final => {readGuard b, exitGuard final}
  parent := fun _ _ _ => {pos (-1) 1 0}
  live := fun s b => (keyOf (delta s b).2).live

theorem localMoves_head (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (localMoves μ p s b).head? = some (pos (-1) 1 1, luTile μ p s) := by
  simp [localMoves, stationPiece, nativeStationPiece, readerPiece,
    luTile, readerTile, readerPos]

theorem driver_head_first (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((driver μ p).template s b).head? = some ((driver μ p).first s b) := by
  exact localMoves_head μ p s b

/-- The next station's launch parent is written by the actual source fork. -/
theorem driver_parent_produced (μ : Mode) (p : Parity) :
    ∀ s b b' final, ∀ q ∈ (driver μ p).parent ((driver μ p).step s b) b' final,
      ∃ m ∈ (driver μ p).template s b,
        q = Position.translate (driver μ p).shift m.1 := by
  intro s b b' final q hq
  have hfork : (pos 31 1 0, forkTile μ p s b) ∈ stationPiece μ p s b := by
    simp [stationPiece]
  refine ⟨(pos 31 1 0, forkTile μ p s b), hfork, ?_⟩
  simp only [driver, Finset.mem_singleton] at hq
  subst q
  funext axis
  fin_cases axis <;> simp [driver, pos, Position.translate_apply]

theorem driver_exit_nonfinal (μ : Mode) (p : Parity) :
    ∀ s b b', (driver μ p).first ((driver μ p).step s b) b' =
      translateMove (driver μ p).shift ((driver μ p).exit s b false) := by
  intro s b b'
  apply Prod.ext
  · funext axis
    fin_cases axis <;> simp [driver, translateMove, pos, Position.translate_apply]
  · rfl

/-- The eight semantic reader roles satisfy the actual station extent. -/
theorem reader_geometry (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 DelayStructuralCore.Label)
    (hq : q ∈ readerPiece μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  obtain ⟨role, hrole, heq⟩ := List.mem_map.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrole
  rcases hrole with h | h | h | h | h | h | h | h <;> subst role <;>
    cases b <;> subst q <;> simp [readerPos, pos]

private theorem reader_x_upper (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 DelayStructuralCore.Label)
    (hq : q ∈ readerPiece μ p s b) : q.1 0 ≤ 2 := by
  obtain ⟨role, hrole, heq⟩ := List.mem_map.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrole
  rcases hrole with h | h | h | h | h | h | h | h <;> subst role <;>
    cases b <;> subst q <;> simp [readerPos, pos]

/-- The fixed source guide has 63 interior positions. This finite terminal
geometry check concerns those positions only, not a stock or route census. -/
private theorem guide_point_geometry :
    ∀ i : Fin 63,
      let a := Tile.Section4.U4.FanStructuralGuide.thisPoint i;
      -1 ≤ a.1 ∧ a.1 ≤ 31 ∧
      (a.1 = -1 → a.2.2 ≤ 2 ∧ pos a.1 a.2.1 a.2.2 ≠ pos (-1) 1 0) ∧
      (a.1 = 31 → pos a.1 a.2.1 a.2.2 = pos 31 1 0 ∨ 6 ≤ a.2.2) := by
  decide

theorem guide_geometry (μ : Mode) (p : Parity) (next : DState)
    (q : PhysicalMove 3 DelayStructuralCore.Label)
    (hq : q ∈ guidePiece μ p next) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  obtain ⟨i, _, heq⟩ := List.mem_map.mp hq
  subst q
  exact guide_point_geometry i

/-- The bounded source return polylines have this x-range, independently of
state labels and stock. -/
private theorem returnPoint_x_bounds :
    ∀ (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length),
      3 ≤ (returnPoint p w i).1 ∧ (returnPoint p w i).1 ≤ 6 := by
  decide

/-- The source store's horizontal footprint is confined to x = -1, 0, 1, 2. -/
theorem rawStore_x_bounds (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 DelayStructuralCore.Label)
    (hq : q ∈ rawStorePiece μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 2 := by
  unfold rawStorePiece at hq
  rcases List.mem_append.mp hq with hpre | hterminal
  · rcases List.mem_append.mp hpre with hstart | hrun
    · cases p with
      | even =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h <;> subst q <;> simp [pos]
      | odd =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h | h <;> subst q <;> simp [pos]
    · obtain ⟨i, _, heq⟩ := List.mem_map.mp hrun
      subst q
      cases p <;> simp [storeX, pos]
  · cases p with
    | even =>
        simp [evenTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h <;> subst q <;> simp [pos]
    | odd =>
        simp [oddTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h | h <;> subst q <;> simp [pos]

private theorem rawStore_low_face (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 DelayStructuralCore.Label)
    (hq : q ∈ rawStorePiece μ p s b) (hlo : q.1 0 = -1) :
    q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0 := by
  unfold rawStorePiece at hq
  rcases List.mem_append.mp hq with hpre | hterminal
  · rcases List.mem_append.mp hpre with hstart | hrun
    · cases p with
      | even =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h <;> subst q <;> simp [pos] at hlo
      | odd =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h | h <;> subst q <;>
            cases b <;> simp [sourceStartY, pos] at hlo ⊢
    · obtain ⟨i, _, heq⟩ := List.mem_map.mp hrun
      subst q
      cases p <;> simp [storeX, pos] at hlo ⊢
  · cases p with
    | even =>
        simp [evenTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h <;> subst q <;> simp [pos] at hlo
    | odd =>
        simp [oddTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h | h <;> subst q <;> simp [pos] at hlo ⊢

private theorem northShift_low_face (y : Int) (hy : 2 ≤ y)
    (r : Position 3) (hx : r 0 = -1) (hz : r 2 ≤ 2)
    (hne : r ≠ pos (-1) 1 0) :
    (northShift y r) 2 ≤ 2 ∧ northShift y r ≠ pos (-1) 1 0 := by
  constructor
  · simpa [northShift, pos] using hz
  · intro heq
    have hy' := congrArg (fun q : Position 3 => q 1) heq
    have hz' := congrArg (fun q : Position 3 => q 2) heq
    simp [northShift, pos] at hy' hz'
    by_cases hc : y ≤ r 1
    · simp [hc] at hy'
      omega
    · simp [hc] at hy'
      apply hne
      funext axis
      fin_cases axis <;> simp [pos, hx, hy', hz']

theorem nativeStore_x_bounds (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 DelayStructuralCore.Label)
    (hq : q ∈ nativeStorePiece μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 2 := by
  unfold nativeStorePiece at hq
  obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.mp hq
  have hx := rawStore_x_bounds μ p s b a ha
  by_cases hc : a.1 = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · rw [hc] at hx
    simp only [hc, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hqa
    rcases hqa with h | h
    · subst q
      cases p <;> simp [storeBridge, storeX, pos]
    · subst q
      simpa [northShift, pos] using hx
  · simp only [hc, ↓reduceIte, List.mem_singleton] at hqa
    subst q
    simpa [northShift, pos] using hx

theorem nativeStore_low_face (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 DelayStructuralCore.Label)
    (hq : q ∈ nativeStorePiece μ p s b) (hlo : q.1 0 = -1) :
    q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0 := by
  unfold nativeStorePiece at hq
  obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.mp hq
  have hy : 2 ≤ sourceStoreY (delta s b).1 := by
    cases (delta s b).1 <;> simp [sourceStoreY]
  by_cases hc : a.1 = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp [hc] at hqa
    rcases hqa with h | h
    · subst q
      cases p <;> simp [storeBridge, sourceStoreY, pos] at hlo ⊢
    · subst q
      have hrawx : a.1 0 = -1 := by
        rw [hc]
        simpa [northShift, pos] using hlo
      obtain ⟨hz, hne⟩ := rawStore_low_face μ p s b a ha hrawx
      simpa [hc] using northShift_low_face _ hy a.1 hrawx hz hne
  · simp [hc] at hqa
    subst q
    have hrawx : a.1 0 = -1 := by simpa [northShift, pos] using hlo
    obtain ⟨hz, hne⟩ := rawStore_low_face μ p s b a ha hrawx
    exact northShift_low_face _ hy a.1 hrawx hz hne

theorem nativeReturnPath_x_bounds (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 DelayStructuralCore.Label)
    (hq : q ∈ nativeReturnPath μ p s b) :
    3 ≤ q.1 0 ∧ q.1 0 ≤ 6 := by
  unfold nativeReturnPath at hq
  obtain ⟨i, _, hqi⟩ := List.mem_flatMap.mp hq
  have hx := returnPoint_x_bounds p (delta s b).1 i
  by_cases hc : crossesDown p (delta s b).1 i
  · simp [hc] at hqi
    rcases hqi with h | h
    · subst q
      simpa [northShift, pos] using hx
    · subst q
      cases p <;> simp [returnBridge, pos]
  · simp [hc] at hqi
    subst q
    simpa [northShift, pos] using hx

theorem nativeReturn_x_bounds (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 DelayStructuralCore.Label)
    (hq : q ∈ nativeReturnPiece μ p s b) :
    3 ≤ q.1 0 ∧ q.1 0 ≤ 7 := by
  unfold nativeReturnPiece at hq
  rcases List.mem_append.mp hq with hpath | htail
  · have hx := nativeReturnPath_x_bounds μ p s b q hpath
    omega
  · obtain ⟨a, ha, heq⟩ := List.mem_map.mp htail
    subst q
    cases p <;> simp [evenLoTail, oddLoTail, pos] at ha ⊢
    · rcases ha with h | h | h <;> subst a <;> simp [pos]
    · subst a; simp [pos]

theorem nativeStation_x_bounds (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 DelayStructuralCore.Label)
    (hq : q ∈ nativeStationPiece μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 7 := by
  unfold nativeStationPiece at hq
  rcases List.mem_append.mp hq with hpre | hreturn
  · rcases List.mem_append.mp hpre with hreader | hstore
    · have h := reader_geometry μ p s b q hreader
      have hupper := reader_x_upper μ p s b q hreader
      omega
    · have h := nativeStore_x_bounds μ p s b q hstore
      omega
  · have h := nativeReturn_x_bounds μ p s b q hreturn
    omega

theorem nativeStation_geometry (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 DelayStructuralCore.Label)
    (hq : q ∈ nativeStationPiece μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  unfold nativeStationPiece at hq
  rcases List.mem_append.mp hq with hpre | hreturn
  · rcases List.mem_append.mp hpre with hreader | hstore
    · exact reader_geometry μ p s b q hreader
    · have hx := nativeStore_x_bounds μ p s b q hstore
      refine ⟨hx.1, by omega, ?_, ?_⟩
      · intro hlow
        exact nativeStore_low_face μ p s b q hstore hlow
      · intro hhigh
        omega
  · have hx := nativeReturn_x_bounds μ p s b q hreturn
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro hlow
      omega
    · intro hhigh
      omega

theorem localMoves_x_bounds (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 DelayStructuralCore.Label)
    (hq : q ∈ localMoves μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 := by
  change q ∈ stationPiece μ p s b at hq
  unfold stationPiece at hq
  rcases List.mem_append.mp hq with hpre | hfork
  · rcases List.mem_append.mp hpre with hnative | hguide
    · have h := nativeStation_x_bounds μ p s b q hnative
      omega
    · have h := guide_geometry μ p (delta s b).2 q hguide
      exact ⟨h.1, h.2.1⟩
  · simp at hfork
    subst q
    simp [pos]

theorem localMoves_geometry (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 DelayStructuralCore.Label)
    (hq : q ∈ localMoves μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  change q ∈ stationPiece μ p s b at hq
  unfold stationPiece at hq
  rcases List.mem_append.mp hq with hpre | hfork
  · rcases List.mem_append.mp hpre with hnative | hguide
    · exact nativeStation_geometry μ p s b q hnative
    · exact guide_geometry μ p (delta s b).2 q hguide
  · simp at hfork
    subst q
    simp [pos]

/-- The exact station extent consumed by `PassDriverDelay.delay_obligations`:
the low boundary excludes the future parent, and the high boundary is either
the source fork or above the reader's height. -/
def delayExtent (μ : Mode) (p : Parity) : (driver μ p).Extent where
  axis := 0
  lo := -1
  hi := 31
  Lo := fun q => q 2 ≤ 2 ∧ q ≠ pos (-1) 1 0
  Hi := fun q => q = pos 31 1 0 ∨ 6 ≤ q 2
  lo_lt_hi := by norm_num
  shift_axis := by simp [driver, pos]
  extent := fun s b q hq =>
    ⟨(localMoves_geometry μ p s b q hq).1,
      (localMoves_geometry μ p s b q hq).2.1⟩
  lo_face := fun s b q hq h => (localMoves_geometry μ p s b q hq).2.2.1 h
  hi_face := fun s b q hq h => (localMoves_geometry μ p s b q hq).2.2.2 h
  faces_apart := by
    rintro q (rfl | h6) ⟨h1, h2⟩
    · apply h2
      funext axis
      fin_cases axis <;> simp [driver, pos, Position.translate_apply]
    · simp [driver, pos, Position.translate_apply] at h1
      omega
  exit_extent := by
    intro s b _
    simp [driver, pos]
  exit_lo := by
    intro s b _ h
    exfalso
    simp [driver, pos] at h

theorem driver_separated (μ : Mode) (p : Parity) :
    ∀ j, 1 ≤ j → ∀ s b s' b', ∀ q ∈ (driver μ p).template s b,
      ∀ q' ∈ (driver μ p).template s' b',
        Position.translate ((driver μ p).origin j) q.1 ≠ q'.1 :=
  (delayExtent μ p).separated

/-- Stations at least two pitches apart have disjoint source positions. The
adjacent-pitch case still needs the boundary-face clauses of `Driver.Extent`. -/
theorem driver_far_separated (μ : Mode) (p : Parity) (j : Nat) (hj : 2 ≤ j)
    (s : DState) (b : Bool) (q : PhysicalMove 3 DelayStructuralCore.Label)
    (hq : q ∈ (driver μ p).template s b)
    (s' : DState) (b' : Bool) (q' : PhysicalMove 3 DelayStructuralCore.Label)
    (hq' : q' ∈ (driver μ p).template s' b') :
    Position.translate ((driver μ p).origin j) q.1 ≠ q'.1 := by
  intro heq
  have hx := localMoves_x_bounds μ p s b q hq
  have hx' := localMoves_x_bounds μ p s' b' q' hq'
  have hcoord := congrArg (fun z : Position 3 => z 0) heq
  have horigin : (driver μ p).origin j 0 = (j : Int) * (-32) := by
    rw [Driver.origin_apply]
    rfl
  rw [Position.translate_apply, horigin] at hcoord
  omega

/-- Every translated earlier station misses the next station's final exit,
whose source x coordinate is 31. -/
theorem driver_exit_separated (μ : Mode) (p : Parity) :
    ∀ j, 1 ≤ j → ∀ s b s' b', (driver μ p).live s' b' = true →
      ∀ q ∈ (driver μ p).template s b,
        Position.translate ((driver μ p).origin j) q.1 ≠
          ((driver μ p).exit s' b' true).1 := by
  intro j hj s b s' b' _ q hq heq
  have hx := localMoves_x_bounds μ p s b q hq
  have hcoord := congrArg (fun z : Position 3 => z 0) heq
  have horigin : (driver μ p).origin j 0 = (j : Int) * (-32) := by
    rw [Driver.origin_apply]
    rfl
  rw [Position.translate_apply, horigin] at hcoord
  simp [driver, pos] at hcoord
  omega

#check driver_head_first
#print axioms driver_head_first
#check driver_parent_produced
#print axioms driver_parent_produced
#check driver_exit_nonfinal
#print axioms driver_exit_nonfinal
#check reader_geometry
#print axioms reader_geometry
#check guide_geometry
#print axioms guide_geometry
#check rawStore_x_bounds
#print axioms rawStore_x_bounds
#check nativeStore_x_bounds
#print axioms nativeStore_x_bounds
#check nativeReturnPath_x_bounds
#print axioms nativeReturnPath_x_bounds
#check nativeReturn_x_bounds
#print axioms nativeReturn_x_bounds
#check localMoves_x_bounds
#print axioms localMoves_x_bounds
#check localMoves_geometry
#print axioms localMoves_geometry
#check driver_separated
#print axioms driver_separated
#check driver_far_separated
#print axioms driver_far_separated
#check driver_exit_separated
#print axioms driver_exit_separated

end Tile.Section4.U4.DelayStructuralPassDriver
