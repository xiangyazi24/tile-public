/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.FiniteRun

/-!
# First physical glue occurrence in a placement list

Late-publication arguments must inspect the final physical tiles, not role
names.  This module provides an executable scan for the first placement whose
tile carries a selected glue on any face, together with exact list-level
normal forms.  Construction-specific modules remain responsible for computing
the permitted occurrence index in their concrete schedule.
-/

set_option autoImplicit false

namespace Tile.ATAM.System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable {S : System d Label}

/-- A concrete placement tile carries the selected glue on some physical
face. -/
def Placement.CarriesGlue (placement : S.Placement) (glue : Label) : Prop :=
  ∃ direction : Geometry.Direction d,
    placement.tile direction = some glue

/-- Executable scan of all `2d` faces of one concrete placement tile. -/
def allDirections (d : ℕ) : List (Geometry.Direction d) :=
  (List.ofFn fun axis : Fin d =>
    Geometry.Direction.mk axis .negative) ++
  (List.ofFn fun axis : Fin d =>
    Geometry.Direction.mk axis .positive)

/-- Executable scan of all `2d` faces of one concrete placement tile. -/
def Placement.carriesGlueB (placement : S.Placement) (glue : Label) : Bool :=
  (allDirections d).any fun direction =>
    decide (placement.tile direction = some glue)

theorem Placement.carriesGlueB_eq_true_iff
    (placement : S.Placement) (glue : Label) :
    placement.carriesGlueB glue = true ↔ placement.CarriesGlue glue := by
  constructor
  · intro h
    simp only [Placement.carriesGlueB, List.any_eq_true,
      decide_eq_true_eq] at h
    rcases h with ⟨direction, _hmem, hdirection⟩
    exact ⟨direction, hdirection⟩
  · rintro ⟨⟨axis, sign⟩, hdirection⟩
    simp only [Placement.carriesGlueB, List.any_eq_true,
      decide_eq_true_eq]
    refine ⟨⟨axis, sign⟩, ?_, hdirection⟩
    cases sign <;> simp [allDirections]

theorem Placement.carriesGlueB_eq_false_iff
    (placement : S.Placement) (glue : Label) :
    placement.carriesGlueB glue = false ↔ ¬placement.CarriesGlue glue := by
  constructor
  · intro hfalse hcarries
    have htrue :=
      (Placement.carriesGlueB_eq_true_iff placement glue).2 hcarries
    rw [hfalse] at htrue
    contradiction
  · intro hnot
    cases hvalue : placement.carriesGlueB glue with
    | false => rfl
    | true =>
        exact (hnot
          ((Placement.carriesGlueB_eq_true_iff placement glue).1 hvalue)).elim

/-- First chronological placement index whose physical tile carries `glue`. -/
def firstGlueOccurrence? (glue : Label) :
    List S.Placement → Option ℕ
  | [] => none
  | placement :: rest =>
      if placement.carriesGlueB glue then some 0
      else (firstGlueOccurrence? glue rest).map Nat.succ

@[simp]
theorem firstGlueOccurrence?_nil (glue : Label) :
    firstGlueOccurrence? (S := S) glue [] = none := rfl

@[simp]
theorem firstGlueOccurrence?_cons (glue : Label)
    (placement : S.Placement) (rest : List S.Placement) :
    firstGlueOccurrence? glue (placement :: rest) =
      if placement.carriesGlueB glue then some 0
      else (firstGlueOccurrence? glue rest).map Nat.succ := rfl

/-- Exact prefix normal form of a successful first-occurrence scan. -/
theorem firstGlueOccurrence?_eq_some_iff
    (glue : Label) (events : List S.Placement) (index : ℕ) :
    firstGlueOccurrence? glue events = some index ↔
      ∃ before placement suffix,
        events = before ++ placement :: suffix ∧
          before.length = index ∧
          (∀ prior ∈ before, prior.carriesGlueB glue = false) ∧
          placement.carriesGlueB glue = true := by
  induction events generalizing index with
  | nil => simp
  | cons head tail ih =>
      by_cases hhead : head.carriesGlueB glue = true
      · constructor
        · intro hscan
          rw [firstGlueOccurrence?, if_pos hhead] at hscan
          have hindex : index = 0 := (Option.some.inj hscan).symm
          subst index
          exact ⟨[], head, tail, rfl, rfl, by simp, hhead⟩
        · rintro ⟨before, placement, suffix, hevents, hlength,
            hbefore, hplacement⟩
          cases before with
          | nil =>
              simp only [List.nil_append, List.length_nil] at hevents hlength
              subst index
              simp [firstGlueOccurrence?, hhead]
          | cons first before =>
              have hfirst : first = head := by
                simpa using (congrArg List.head? hevents).symm
              have hfalse := hbefore first (by simp)
              rw [hfirst, hhead] at hfalse
              contradiction
      · have hheadFalse : head.carriesGlueB glue = false := by
          cases value : head.carriesGlueB glue with
          | false => rfl
          | true => exact (hhead value).elim
        cases index with
        | zero =>
            constructor
            · intro hscan
              rw [firstGlueOccurrence?, if_neg hhead] at hscan
              cases htail : firstGlueOccurrence? glue tail with
              | none => simp [htail] at hscan
              | some value => simp [htail] at hscan
            · rintro ⟨before, placement, suffix, hevents, hlength,
                _hbefore, hplacement⟩
              cases before with
              | nil =>
                  simp only [List.nil_append] at hevents
                  have hplacementHead : placement = head := by
                    simpa using (congrArg List.head? hevents).symm
                  rw [hplacementHead, hheadFalse] at hplacement
                  contradiction
              | cons first before => simp at hlength
        | succ index =>
            rw [firstGlueOccurrence?_cons, hheadFalse, if_neg (by simp)]
            constructor
            · intro hscan
              rcases Option.map_eq_some_iff.mp hscan with
                ⟨value, hvalue, hsucc⟩
              have hvalueEq : value = index := Nat.succ.inj hsucc
              subst value
              rcases (ih index).1 hvalue with
                ⟨before, placement, suffix, rfl, hlength,
                  hbefore, hplacement⟩
              exact ⟨head :: before, placement, suffix, by simp,
                by simp [hlength], by
                  intro prior hprior
                  rcases List.mem_cons.mp hprior with rfl | hprior
                  · exact hheadFalse
                  · exact hbefore prior hprior,
                hplacement⟩
            · rintro ⟨before, placement, suffix, hevents, hlength,
                hbefore, hplacement⟩
              cases before with
              | nil => simp at hlength
              | cons first before =>
                  have hfirst : first = head := by
                    simpa using (congrArg List.head? hevents).symm
                  subst first
                  have htail :
                      tail = before ++ placement :: suffix := by
                    simpa using congrArg List.tail hevents
                  apply Option.map_eq_some_iff.mpr
                  refine ⟨index, (ih index).2 ?_, rfl⟩
                  refine ⟨before, placement, suffix, htail, ?_, ?_, hplacement⟩
                  · simpa using Nat.succ.inj hlength
                  · intro prior hprior
                    exact hbefore prior (List.mem_cons_of_mem head hprior)

/-- The scan returns no index exactly when no placement carries the glue. -/
theorem firstGlueOccurrence?_eq_none_iff
    (glue : Label) (events : List S.Placement) :
    firstGlueOccurrence? glue events = none ↔
      ∀ placement ∈ events, placement.carriesGlueB glue = false := by
  induction events with
  | nil => simp
  | cons head tail ih =>
      by_cases hhead : head.carriesGlueB glue = true
      · simp [firstGlueOccurrence?, hhead]
      · have hheadFalse : head.carriesGlueB glue = false := by
          cases value : head.carriesGlueB glue with
          | false => rfl
          | true => exact (hhead value).elim
        simp [firstGlueOccurrence?, hheadFalse, ih]

/-- Check that the first physical glue occurrence is a construction-computed
index. -/
def firstGlueAtIndexB
    (events : List S.Placement) (glue : Label) (permitted : ℕ) : Bool :=
  decide (firstGlueOccurrence? glue events = some permitted)

@[simp]
theorem firstGlueAtIndexB_eq_true_iff
    (events : List S.Placement) (glue : Label) (permitted : ℕ) :
    firstGlueAtIndexB events glue permitted = true ↔
      firstGlueOccurrence? glue events = some permitted := by
  simp [firstGlueAtIndexB]

/-- An early physical publication at the head is rejected by every positive
permitted index, independently of the later readback. -/
theorem firstGlueAtIndexB_cons_early_false
    (glue : Label) (head : S.Placement) (tail : List S.Placement)
    (permitted : ℕ)
    (hhead : head.carriesGlueB glue = true) :
    firstGlueAtIndexB (head :: tail) glue (permitted + 1) = false := by
  simp [firstGlueAtIndexB, firstGlueOccurrence?, hhead]

end Tile.ATAM.System

/-! ## Probes -/

#check Tile.ATAM.System.Placement.CarriesGlue
#check Tile.ATAM.System.Placement.carriesGlueB
#check Tile.ATAM.System.Placement.carriesGlueB_eq_true_iff
#check Tile.ATAM.System.firstGlueOccurrence?
#check Tile.ATAM.System.firstGlueOccurrence?_eq_some_iff
#check Tile.ATAM.System.firstGlueOccurrence?_eq_none_iff
#check Tile.ATAM.System.firstGlueAtIndexB
#check Tile.ATAM.System.firstGlueAtIndexB_cons_early_false

#print axioms Tile.ATAM.System.firstGlueOccurrence?_eq_some_iff
#print axioms Tile.ATAM.System.firstGlueOccurrence?_eq_none_iff
#print axioms Tile.ATAM.System.firstGlueAtIndexB_cons_early_false
