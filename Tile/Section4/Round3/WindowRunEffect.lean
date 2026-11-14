/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.WindowRunAppend

@[expose] public section


/-!
# Effects and chronological runs of a window run

These facts use the legal recorded placements and their raw state updates.
Scoped frontier uniqueness is not needed for occupancy, vacancy, support, or
the existence of the canonical finite production run.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.CrossBlock.WindowRun

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable {S : System d Label} {W : Set (Position d)} {N : ℕ}
variable (R : WindowRun S W N)

/-- Each recorded step is an actual one-step production. -/
theorem state_oneStep (j : Fin N) :
    S.OneStep (R.state j.castSucc) (R.state j.succ) := by
  have hnext :
      S.attachState (R.state j.castSucc) (R.pos j) (R.tile j) (R.legal j) =
        R.state j.succ := by
    apply Subtype.ext
    rw [S.attachState_val, R.next_raw j]
  rw [← hnext]
  exact S.canAttach_oneStep
    (R.state j.castSucc) (R.pos j) (R.tile j) (R.legal j)

/-- Recorded states are monotone in their index. -/
theorem state_isSubconfiguration_of_le
    {i j : Fin (N + 1)} (hij : i ≤ j) :
    Configuration.IsSubconfiguration (R.state i).1 (R.state j).1 := by
  induction j using Fin.induction generalizing i with
  | zero =>
      have hi : i = 0 := le_antisymm hij i.zero_le
      subst i
      exact Configuration.isSubconfiguration_refl _
  | succ j ih =>
      by_cases hi : i = j.succ
      · subst i
        exact Configuration.isSubconfiguration_refl _
      · have hlt : i < j.succ := lt_of_le_of_ne hij hi
        have hij' : i ≤ j.castSucc := by
          change i.val ≤ j.val
          change i.val < j.val + 1 at hlt
          exact Nat.le_of_lt_succ hlt
        exact (ih hij').trans
          ((R.state_oneStep j).isSubconfiguration S)

/-- Vacancy at a later state implies vacancy at an earlier state. -/
theorem vacant_of_le
    {i j : Fin (N + 1)} (hij : i ≤ j)
    {position : Position d}
    (hvac : Configuration.Vacant (R.state j).1 position) :
    Configuration.Vacant (R.state i).1 position := by
  unfold Configuration.Vacant at hvac ⊢
  cases hi : (R.state i).1 position with
  | none => rfl
  | some tile =>
      have hj : (R.state j).1 position = some tile :=
        R.state_isSubconfiguration_of_le hij position tile hi
      rw [hvac] at hj
      contradiction

/-- Every future route position is vacant before its recorded attachment. -/
theorem future_position_vacant
    (i : Fin (N + 1)) (j : Fin N) (hij : i.val ≤ j.val) :
    Configuration.Vacant (R.state i).1 (R.pos j) := by
  apply R.vacant_of_le (i := i) (j := j.castSucc)
    (by change i.val ≤ j.val; exact hij)
  exact (R.legal j).2.1

/-- A coordinate missed by all preceding placements keeps its initial value. -/
theorem state_apply_eq_initial_of_no_prior_hit
    (i : Fin (N + 1)) (position : Position d)
    (hmiss : ∀ j : Fin N, j.val < i.val → position ≠ R.pos j) :
    (R.state i).1 position = (R.state 0).1 position := by
  revert hmiss
  induction i using Fin.induction with
  | zero =>
      intro _
      rfl
  | succ j ih =>
      intro hmiss
      rw [R.next_raw j]
      rw [Configuration.place_of_ne _ _ (hmiss j (by simp))]
      apply ih
      intro k hk
      apply hmiss k
      simpa using Nat.lt_trans hk (Nat.lt_succ_self j.val)

/-- Initial occupied cells persist through the canonical run. -/
theorem endpoint_occupied_of_initial (p : Position d)
    (h : ¬ Configuration.Vacant (R.state 0).1 p) :
    ¬ Configuration.Vacant (R.state (Fin.last N)).1 p := by
  have hs := R.state_isSubconfiguration_of_le
    (i := 0) (j := Fin.last N) (by simp)
  cases hp : (R.state 0).1 p with
  | none => exact False.elim (h hp)
  | some tile =>
      have he := hs p tile hp
      simpa [Configuration.Vacant, he]

/-- Every scheduled placement is occupied at the endpoint. -/
theorem endpoint_occupied_of_mem
    (schedule : List S.Placement)
    (hplaces : R.placements = schedule)
    (move : S.Placement) (hm : move ∈ schedule) :
    ¬ Configuration.Vacant (R.state (Fin.last N)).1 move.position := by
  rw [← hplaces, WindowRun.placements, List.mem_ofFn] at hm
  obtain ⟨i, hi⟩ := hm
  have hp : R.pos i = move.position := congrArg System.Placement.position hi
  have hafter : (R.state i.succ).1 (R.pos i) = some (R.tile i) := by
    rw [R.next_raw i, Configuration.place_same]
  have hsub := R.state_isSubconfiguration_of_le
    (i := i.succ) (j := Fin.last N)
    (by change i.val + 1 ≤ N; exact Nat.succ_le_of_lt i.isLt)
  have he := hsub (R.pos i) (R.tile i) hafter
  rw [hp] at he
  simpa [Configuration.Vacant, he]

/-- An initially vacant coordinate missed by the schedule stays vacant. -/
theorem endpoint_vacant_of_not_mem
    (schedule : List S.Placement)
    (hplaces : R.placements = schedule)
    (p : Position d) (hv : Configuration.Vacant (R.state 0).1 p)
    (hmiss : ∀ move ∈ schedule, p ≠ move.position) :
    Configuration.Vacant (R.state (Fin.last N)).1 p := by
  have hno : ∀ i : Fin N, p ≠ R.pos i := by
    intro i
    apply hmiss ⟨R.pos i, R.tile i⟩
    rw [← hplaces, WindowRun.placements, List.mem_ofFn]
    exact ⟨i, rfl⟩
  unfold Configuration.Vacant at hv ⊢
  rw [R.state_apply_eq_initial_of_no_prior_hit (Fin.last N) p
    (by intro i _; exact hno i)]
  exact hv

/-- An initial support bound is preserved when all placements stay in W. -/
theorem support_of_initial_and_placements
    (hinit : ∀ q, q ∉ W → (R.state 0).1 q = none)
    (hpos : ∀ j, R.pos j ∈ W) :
    ∀ i q, q ∉ W → (R.state i).1 q = none := by
  intro i q hq
  have hmiss : ∀ j : Fin N, j.val < i.val → q ≠ R.pos j := by
    intro j _ heq
    exact hq (heq.symm ▸ hpos j)
  rw [R.state_apply_eq_initial_of_no_prior_hit i q hmiss]
  exact hinit q hq

/-- Every recorded state is finitely produced from the first state. -/
theorem finiteProduces_state (i : Fin (N + 1)) :
    S.FiniteProduces (R.state 0) (R.state i) := by
  induction i using Fin.induction with
  | zero => exact Relation.ReflTransGen.refl
  | succ j ih =>
      exact ih.trans (Relation.ReflTransGen.single (R.state_oneStep j))

/-- Drop the first placement while retaining the same canonical states. -/
def tail (P : WindowRun S W (N + 1)) : WindowRun S W N where
  state i := P.state i.succ
  pos i := P.pos i.succ
  tile i := P.tile i.succ
  legal i := by
    rw [Fin.succ_castSucc]
    exact P.legal i.succ
  next_raw i := by
    rw [Fin.succ_castSucc]
    exact P.next_raw i.succ
  unique i p hp t := by
    rw [Fin.succ_castSucc]
    exact P.unique i.succ p hp t

/-- The exact recorded placement list is a legal chronological run. -/
theorem placementRun :
    S.PlacementRun (R.state 0)
      (List.ofFn (fun i : Fin N =>
        ({ position := R.pos i, tile := R.tile i } : S.Placement)))
      (R.state (Fin.last N)) := by
  induction N with
  | zero =>
      simpa using System.PlacementRun.nil (R.state 0)
  | succ N ih =>
      have hcast : ((0 : Fin (N + 1)).castSucc) = (0 : Fin (N + 2)) := by simp
      have hlegal : S.CanAttach (R.state 0) (R.pos 0) (R.tile 0) := by
        rw [← hcast]
        exact R.legal 0
      have hstep :
          S.attachState (R.state 0) (R.pos 0) (R.tile 0) hlegal =
            R.state ((0 : Fin (N + 1)).succ) := by
        apply Subtype.ext
        rw [S.attachState_val, R.next_raw 0, hcast]
      rw [List.ofFn_succ]
      refine System.PlacementRun.cons
        (placement := { position := R.pos 0, tile := R.tile 0 }) hlegal ?_
      rw [hstep]
      simpa [WindowRun.tail] using ih R.tail

#print axioms endpoint_occupied_of_initial
#print axioms endpoint_occupied_of_mem
#print axioms endpoint_vacant_of_not_mem
#print axioms future_position_vacant
#print axioms finiteProduces_state
#print axioms placementRun

end Tile.Section4.Round3.CrossBlock.WindowRun
