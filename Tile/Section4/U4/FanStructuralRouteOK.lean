/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralReceivers

@[expose] public section


/-! A source-native route certificate for the complete 63-tile guide component.
The stock is the joint canonical FAN family. The entrance cell is the sole
initial blocker; the proof exposes no premise asserting a route certificate.
This does not yet certify the other station components or their handoffs. -/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralRouteOK

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralCanonicalInventory
open Tile.Section4.U4.FanStructuralGuideJoint

/-- Total indexing is used only below 63 in the route proof. -/
def guideIndex (i : Nat) : Fin 63 := ⟨i % 63, Nat.mod_lt _ (by decide)⟩

def guidePos (i : Nat) : Position 3 :=
  let q := thisPoint (guideIndex i)
  pos q.1 q.2.1 q.2.2

def guideMove (p : Parity) (s : State) (i : Nat) : PhysicalMove 3 Label :=
  (guidePos i, guideTile p s (guideIndex i))

/-- The source entrance and precisely the already traversed guide cells. -/
def guideOccupied (i : Nat) : Finset (Position 3) :=
  insert (pos 7 1 0) ((Finset.range i).image guidePos)

theorem guideIndex_eq (i : Nat) (hi : i < 63) : guideIndex i = ⟨i,hi⟩ := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt hi

private theorem next_position (i : Fin 63) (hi : i.val + 1 < 63) :
    nbr (guidePos i.val) (toward (thisPoint i) (nextPoint i)) =
      guidePos (i.val + 1) := by
  decide +revert

private theorem next_vacant (i : Fin 63) (hi : i.val + 1 < 63) :
    guidePos (i.val + 1) ∉ guideOccupied i.val := by
  decide +revert

private theorem previous_occupied (i : Fin 63) :
    nbr (guidePos i.val) (toward (thisPoint i) (prevPoint i)) ∈
      guideOccupied i.val := by
  decide +revert

theorem guideOccupied_succ (i : Nat) :
    guideOccupied (i + 1) = insert (guidePos i) (guideOccupied i) := by
  have hr : Finset.range (i + 1) = insert i (Finset.range i) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  simp [guideOccupied, hr, Finset.insert_comm]

/-- Each actual guide edge satisfies the canonical FAN local step check,
with source coordinates and prefix occupancy discharged from the polyline. -/
theorem guide_source_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (hstate : ∃ u b, nextState u b = s)
    (i : Fin 63) (hi : i.val + 1 < 63) :
    LocalStepOK S (canonicalIndex S.tileSet) (guideOccupied i.val)
      ⟨guideMove p s i.val, toward (thisPoint i) (nextPoint i),
        guideMove p s (i.val + 1)⟩ := by
  have h := guide_localStep S hstock hpos p s hstate i hi
    (guidePos i.val) (guideOccupied i.val)
    (by rw [next_position i hi]; exact next_vacant i hi)
    (previous_occupied i)
  simpa only [guideMove, guideIndex_eq i.val i.isLt,
    guideIndex_eq (i.val + 1) hi, next_position i hi] using h

/-- Recursive assembly of any bounded suffix of the source guide. -/
theorem guide_range_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (hstate : ∃ u b, nextState u b = s)
    (n k : Nat) (hbound : k + n ≤ 63) :
    RouteOK S (canonicalIndex S.tileSet) (guideOccupied k)
      ((List.range' k n).map (guideMove p s)) := by
  induction n generalizing k with
  | zero => simp [RouteOK]
  | succ n ih =>
    cases n with
    | zero => simp [List.range', RouteOK]
    | succ n =>
      rw [List.range'_succ, List.map_cons]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet) (guideOccupied k)
        ⟨guideMove p s k, out, guideMove p s (k + 1)⟩) ∧ _
      constructor
      · have hk : k < 63 := by omega
        have hk1 : k + 1 < 63 := by omega
        exact ⟨_, guide_source_localStep S hstock hpos p s hstate ⟨k,hk⟩ hk1⟩
      · have hb : k + 1 + (n + 1) ≤ 63 := by omega
        have h := ih (k + 1) hb
        simpa only [guideOccupied_succ, List.range'_succ, List.map_cons, guideMove] using h

/-- The complete native guide component is a route over the joint FAN stock.
Its control state is the actual successor of a station transition. -/
theorem guidePiece_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (u : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) {pos 7 1 0}
      (guidePiece p (nextState u b)) := by
  have h := guide_range_route S hstock hpos p (nextState u b) ⟨u,b,rfl⟩ 63 0 (by omega)
  have heq : (List.range' 0 63).map (guideMove p (nextState u b)) =
      guidePiece p (nextState u b) := by
    apply List.ext_getElem
    · simp [guidePiece]
    · intro i h₁ h₂
      simp only [List.getElem_map, List.getElem_range']
      simp [guidePiece, guideMove, guidePos, guideIndex_eq i (by simpa using h₁)]
  simpa only [heq, guideOccupied, Finset.range_zero, Finset.image_empty,
    Finset.insert_empty] using h

#check guidePiece_route
#print axioms guide_source_localStep
#print axioms guide_range_route
#print axioms guidePiece_route

end Tile.Section4.U4.FanStructuralRouteOK
