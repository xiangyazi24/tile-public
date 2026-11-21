/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.HeadSteps

@[expose] public section


/-! One indexed RouteOK induction supplies the three straight FAN head bays.
It deliberately stops before each continuing fork; the pending gate of that
fork is a separate step in the pass consumer. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadRanges

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.HeadSegments
open Tile.Construction.Passes.Fan.HeadSteps

def headMoveNat (p : Parity) (k : Nat) : PhysicalMove 3 Label :=
  if h : k < (headPoints (-1)).length then headMove p ⟨k,h⟩
  else headMove p ⟨0,by decide +kernel⟩

def headOccupiedNat (k : Nat) : Finset (Position 3) :=
  insert (pos (-1) 8 5) ((Finset.range k).image headPositionNat)

theorem headMoveNat_eq (p : Parity) (k : Nat)
    (hk : k < (headPoints (-1)).length) :
    headMoveNat p k = headMove p ⟨k,hk⟩ := by
  simp [headMoveNat,hk]

theorem headOccupiedNat_succ (k : Nat) :
    headOccupiedNat (k+1) = insert (headPositionNat k) (headOccupiedNat k) := by
  simp only [headOccupiedNat,Finset.range_add_one,Finset.image_insert]
  simp only [Finset.insert_comm]

/-- A bounded head range is a route when it excludes the two continuing
forks. The occupied set contains the entry parent and every earlier head
cell, including the preceding fork when the range begins at a later bay. -/
theorem head_range_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (lo hi n k : Nat)
    (hk : k < (headPoints (-1)).length)
    (hlo : lo ≤ k) (hbound : k + n ≤ hi)
    (hhi : hi ≤ (headPoints (-1)).length)
    (hskip : ∀ j, lo ≤ j → j + 1 < hi → j ≠ 49 ∧ j ≠ 92) :
    RouteOK S (canonicalIndex S.tileSet) (headOccupiedNat k)
      ((List.range' k n).map (headMoveNat p)) := by
  induction n generalizing k with
  | zero => simp [RouteOK]
  | succ n ih =>
    cases n with
    | zero => simp [List.range',RouteOK]
    | succ n =>
      rw [List.range'_succ,List.map_cons]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (headOccupiedNat k)
        ⟨headMoveNat p k,out,headMoveNat p (k+1)⟩) ∧ _
      constructor
      · have hk1 : k+1 < (headPoints (-1)).length := by omega
        have hj : k+1 < hi := by omega
        refine ⟨headDirection ⟨k,hk⟩ hk1, ?_⟩
        have hstep := head_localStep S hstock hpos p ⟨k,hk⟩ hk1
          (hskip k hlo hj)
        simpa only [headMoveNat_eq p k hk,
          headMoveNat_eq p (k+1) hk1, headNext,
          headOccupiedNat,headOccupied] using hstep
      · have hk1 : k+1 < (headPoints (-1)).length := by omega
        have h := ih (k+1) hk1 (by omega) (by omega)
        rw [headMoveNat_eq p k hk]
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (headPosition ⟨k,hk⟩) (headOccupiedNat k)) _
        have heq : headPositionNat k = headPosition ⟨k,hk⟩ := by
          simp [headPositionNat,hk]
        rw [← heq, ← headOccupiedNat_succ]
        simpa only [List.range'_succ,List.map_cons] using h

/-- The first bay runs from source index zero through the F0 sentinel. -/
theorem headA_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet) (headOccupiedNat 0)
      ((List.range' 0 50).map (headMoveNat p)) := by
  exact head_range_route S hstock hpos p 0 50 50 0 (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by intro j _ hj; omega)

/-- The second bay begins after F0 and ends at the F1 sentinel. -/
theorem headB_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet) (headOccupiedNat 50)
      ((List.range' 50 43).map (headMoveNat p)) := by
  exact head_range_route S hstock hpos p 50 93 43 50 (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by intro j hj hj'; omega)

/-- The third bay begins after F1 and ends at terminal F3. -/
theorem headC_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet) (headOccupiedNat 93)
      ((List.range' 93 43).map (headMoveNat p)) := by
  exact head_range_route S hstock hpos p 93 136 43 93 (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by intro j hj _; omega)

#print axioms head_range_route
#print axioms headA_route
#print axioms headB_route
#print axioms headC_route

end Tile.Construction.Passes.Fan.HeadRanges
