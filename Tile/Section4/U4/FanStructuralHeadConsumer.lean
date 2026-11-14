/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralHeadRanges
public import Tile.Section4.U4.FanStructuralHeadForkSteps
public import Tile.Checker.FiniteSingletonRouteRegional
public import Tile.Section4.Round3.PassDriverDeclared
public import Tile.Section4.Round3.PassDriverProbe
public import Tile.Section4.Round3.WindowRunEffect

@[expose] public section


/-! Source-native three-bay FAN head pass. The upstream state has exactly the
source head corridor vacant, its parent occupied, and all gates vacant. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralHeadConsumer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.CrossBlock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralCanonicalInventory
open Tile.Section4.U4.FanStructuralHeadBays
open Tile.Section4.U4.FanStructuralHeadSegments
open Tile.Section4.U4.FanStructuralHeadRanges
open Tile.Section4.U4.FanStructuralHeadForkSteps

def gateMove (p : Parity) (k : Bay) : PhysicalMove 3 Label :=
  (gatePosition k,roleTile p (.gate k))

def HeadCut (S : System 3 Label) (st : S.State) (n : Nat) : Prop :=
  (¬ Configuration.Vacant st.1 (pos (-1) 8 5)) ∧
  (∀ j, j < n → j < (headPoints (-1)).length →
    ¬ Configuration.Vacant st.1 (headPositionNat j)) ∧
  (∀ j, n ≤ j → j < (headPoints (-1)).length →
    Configuration.Vacant st.1 (headPositionNat j)) ∧
  (∀ k : Bay, Configuration.Vacant st.1 (gatePosition k))

theorem gatePosition_ne_headPosition (k : Bay)
    (i : Fin (headPoints (-1)).length) :
    gatePosition k ≠ headPosition i := by
  intro h
  have hp : gatePoint k = point (headPoints (-1)) i := by
    apply ptPos_injective
    simpa [gatePoint,gatePosition_eq,headPosition] using h
  exact gatePoint_not_headPoints k (by
    rw [hp]
    exact List.getElem_mem i.isLt)

theorem headPositionNat_ne_gatePosition (j : Nat)
    (hj : j < (headPoints (-1)).length) (k : Bay) :
    headPositionNat j ≠ gatePosition k := by
  simp only [headPositionNat,dif_pos hj]
  exact (gatePosition_ne_headPosition k ⟨j,hj⟩).symm

theorem headPositionNat_inj (i j : Nat)
    (hi : i < (headPoints (-1)).length)
    (hj : j < (headPoints (-1)).length)
    (h : headPositionNat i = headPositionNat j) : i = j := by
  have h' : headPosition ⟨i,hi⟩ = headPosition ⟨j,hj⟩ := by
    simpa [headPositionNat,hi,hj] using h
  exact congrArg Fin.val (headPosition_injective ⟨i,hi⟩ ⟨j,hj⟩ h')

theorem headPosition_fin_eq_nat (i : Fin (headPoints (-1)).length) :
    headPosition i = headPositionNat i.val := by
  simp [headPositionNat,i.isLt]

/-- A window run placing a consecutive source head range advances the
whole corridor cut. This single effect lemma handles every bay and fork. -/
theorem headCut_after_range (S : System 3 Label) (W : Set (Position 3))
    (p : Parity) (start : S.State) (lo n : Nat)
    (R : WindowRun S W n)
    (hstart : R.state 0 = start)
    (hplaces : R.placements = ((List.range' lo n).map (headMoveNat p)).map
      (Move.toPlacement S))
    (hbound : lo + n ≤ (headPoints (-1)).length)
    (hcut : HeadCut S start lo) :
    HeadCut S (R.state (Fin.last n)) (lo+n) := by
  have hocc : ∀ q, ¬ Configuration.Vacant start.1 q →
      ¬ Configuration.Vacant (R.state (Fin.last n)).1 q := by
    intro q h
    exact R.endpoint_occupied_of_initial q (by rw [hstart]; exact h)
  have hvac : ∀ q, Configuration.Vacant start.1 q →
      (∀ move ∈ ((List.range' lo n).map (headMoveNat p)).map (Move.toPlacement S),
        q ≠ move.position) →
      Configuration.Vacant (R.state (Fin.last n)).1 q := by
    intro q h hmiss
    exact R.endpoint_vacant_of_not_mem _ hplaces q (by rw [hstart]; exact h) hmiss
  refine ⟨hocc _ hcut.1,?_,?_,?_⟩
  · intro j hj hjlen
    by_cases hprior : j < lo
    · exact hocc _ (hcut.2.1 j hprior hjlen)
    · have hmem : j ∈ List.range' lo n := by
        apply List.mem_range'.mpr
        refine ⟨j-lo,by omega,by omega⟩
      have hmove : Move.toPlacement S (headMoveNat p j) ∈
          ((List.range' lo n).map (headMoveNat p)).map (Move.toPlacement S) := by
        exact List.mem_map.mpr ⟨headMoveNat p j,
          List.mem_map.mpr ⟨j,hmem,rfl⟩,rfl⟩
      have hh := R.endpoint_occupied_of_mem _ hplaces
        (Move.toPlacement S (headMoveNat p j)) hmove
      rw [← headPosition_fin_eq_nat ⟨j,hjlen⟩]
      simpa [headMoveNat_eq p j hjlen,headMove,Move.toPlacement] using hh
  · intro j hj hjlen
    apply hvac _ (hcut.2.2.1 j (by omega) hjlen)
    intro move hm heq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    obtain ⟨d,hd,rfl⟩ := List.mem_range'.mp hi
    have hib : lo+d < (headPoints (-1)).length := by omega
    have hneq : headPositionNat j ≠ headPositionNat (lo+d) := by
      intro he
      have := headPositionNat_inj j (lo+d) hjlen hib he
      omega
    have hp : headPositionNat (lo+d) = headPosition ⟨lo+d,hib⟩ := by
      simp [headPositionNat,hib]
    have he : headPositionNat j = headPosition ⟨lo+d,hib⟩ := by
      simpa [headMoveNat_eq p (lo+d) hib,headMove,Move.toPlacement] using heq
    exact hneq (he.trans hp.symm)
  · intro k
    apply hvac _ (hcut.2.2.2 k)
    intro move hm heq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    obtain ⟨d,hd,rfl⟩ := List.mem_range'.mp hi
    have hib : lo+d < (headPoints (-1)).length := by omega
    have hp : headPositionNat (lo+d) = headPosition ⟨lo+d,hib⟩ := by
      simp [headPositionNat,hib]
    have he : gatePosition k = headPosition ⟨lo+d,hib⟩ := by
      simpa [headMoveNat_eq p (lo+d) hib,headMove,Move.toPlacement] using heq
    exact (headPositionNat_ne_gatePosition (lo+d) hib k).symm (he.trans hp.symm)

theorem headCut_route (S : System 3 Label) (p : Parity)
    (st : S.State) (lo n : Nat)
    (hbound : lo+n ≤ (headPoints (-1)).length)
    (hcut : HeadCut S st lo) :
    RouteCut S st (headOccupiedNat lo)
      ((List.range' lo n).map (headMoveNat p)) := by
  constructor
  · intro q hq
    rcases Finset.mem_insert.mp hq with hparent | hpast
    · subst q
      exact hcut.1
    · obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hpast
      have hjlt : j < lo := Finset.mem_range.mp hj
      have hjlen : j < (headPoints (-1)).length := by omega
      rw [← heq]
      exact hcut.2.1 j hjlt hjlen
  · intro move hm
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hj
    have hib : lo+i < (headPoints (-1)).length := by omega
    have h := hcut.2.2.1 (lo+i) (by omega) hib
    rw [← headPosition_fin_eq_nat ⟨lo+i,hib⟩] at h
    simpa [headMoveNat_eq p (lo+i) hib,headMove] using h

theorem headCut_headOccupied (S : System 3 Label) (st : S.State)
    (i : Fin (headPoints (-1)).length)
    (hcut : HeadCut S st i.val) :
    ∀ q ∈ headOccupied i, ¬ Configuration.Vacant st.1 q := by
  intro q hq
  rcases Finset.mem_insert.mp hq with hparent | hpast
  · subst q
    exact hcut.1
  · obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hpast
    have hjlt : j < i.val := Finset.mem_range.mp hj
    have hjlen : j < (headPoints (-1)).length := by omega
    rw [← heq]
    exact hcut.2.1 j hjlt hjlen

theorem gateMove_not_on_head_range (p : Parity) (k : Bay)
    (lo n : Nat) (hbound : lo+n ≤ (headPoints (-1)).length) :
    (gateMove p k).1 ∉ (((List.range' lo n).map (headMoveNat p)).map Prod.fst) := by
  intro hm
  obtain ⟨move,hmove,heq⟩ := List.mem_map.mp hm
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hmove
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hj
  have hib : lo+i < (headPoints (-1)).length := by omega
  have hp : gatePosition k = headPosition ⟨lo+i,hib⟩ := by
    simpa [gateMove,headMoveNat_eq p (lo+i) hib,headMove] using heq.symm
  exact gatePosition_ne_headPosition k ⟨lo+i,hib⟩ hp

def headSchedule (p : Parity) : List (PhysicalMove 3 Label) :=
  headAList p ++ [headMoveNat p 49] ++
  headBList p ++ [headMoveNat p 92] ++
  headCList p ++ [headMoveNat p 135]

def endGates (p : Parity) : Finset (PhysicalMove 3 Label) :=
  {gateMove p 0,gateMove p 1,gateMove p 2}

#print axioms headCut_after_range
#print axioms headCut_route
#print axioms gateMove_not_on_head_range
end Tile.Section4.U4.FanStructuralHeadConsumer
