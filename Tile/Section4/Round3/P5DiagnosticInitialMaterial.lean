/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.ProbeRowsRegionalComplete

@[expose] public section


set_option autoImplicit false

/-!
# Finite initial material for the diagnostic crop

The initial chain and row-zero ledger need occupied and vacant positions, not
a history of the 211,013-cell crop. Concrete generated files can check short
position lists in chunks. The frontier is a separate attachment certificate;
occupancy and vacancy alone do not establish it.
-/

namespace Tile.Section4.Round3.P5DiagnosticInitialMaterial

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.CrossBlock
open Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriverChain
open Tile.Section4.Round3.ProbeLedgerChainSeparation
open Tile.Section4.Round3.ProbeRowsAllCuts

/-- Chain blockers that must already be occupied. -/
def chainBlockerPos (n m : ℕ) : Finset (Position 3) :=
  ((blockers n m).map cellPos).toFinset

/-- Chain route and exposed handoff that must initially be vacant. -/
def chainVacantPos (n m : ℕ) : Finset (Position 3) :=
  ((walkMoves n m ++ [exitMove n m]).map (·.1)).toFinset

/-- All initial occupied requirements used by the chain and row-zero ledger. -/
def initialOccNeed (n m : ℕ) (ds : List Bool) : Finset (Position 3) :=
  (chainBlockerPos n m ∪ initialReadCells n m ds) ∪
    {resetHeadGuard n m ds 0}

/-- All initial vacancy requirements, including the finite future reserve. -/
def initialVacNeed (S : System 3 Label) (n m : ℕ) (ds : List Bool) :
    Finset (Position 3) :=
  chainVacantPos n m ∪ initialVacantReserve S n m ds

/-- A short list of positions is occupied by the supplied raw assembly. -/
def presentB {α : Type*} (raw : Configuration (Position 3) α)
    (qs : List (Position 3)) : Bool :=
  qs.all fun q => (raw q).isSome

/-- A short list of positions is vacant in the supplied raw assembly. -/
def absentB {α : Type*} (raw : Configuration (Position 3) α)
    (qs : List (Position 3)) : Bool :=
  qs.all fun q => (raw q).isNone

theorem presentB_mem {α : Type*} {raw : Configuration (Position 3) α}
    {qs : List (Position 3)}
    (h : presentB raw qs = true)
    {q : Position 3} (hq : q ∈ qs) : raw q ≠ none := by
  have hq' : (raw q).isSome = true :=
    (List.all_eq_true.mp h) q hq
  cases hv : raw q with
  | none => simp [hv] at hq'
  | some _ => simp

theorem absentB_mem {α : Type*} {raw : Configuration (Position 3) α}
    {qs : List (Position 3)}
    (h : absentB raw qs = true)
    {q : Position 3} (hq : q ∈ qs) : raw q = none := by
  have hq' : (raw q).isNone = true :=
    (List.all_eq_true.mp h) q hq
  cases hv : raw q with
  | none => rfl
  | some _ => simp [hv] at hq'

/-- Bounded occupied-list checks imply every semantically required position
is occupied once the lists cover the finite need set. -/
theorem occupied_of_chunks {α : Type*}
    (raw : Configuration (Position 3) α)
    (need : Finset (Position 3))
    (chunks : List (List (Position 3)))
    (hchunks : ∀ qs ∈ chunks, presentB raw qs = true)
    (hcover : ∀ q ∈ need, ∃ qs ∈ chunks, q ∈ qs) :
    ∀ q ∈ need, ¬ Configuration.Vacant raw q := by
  intro q hq
  obtain ⟨qs, hqs, hmem⟩ := hcover q hq
  exact presentB_mem (hchunks qs hqs) hmem

/-- Bounded vacant-list checks imply every semantically reserved position is
vacant. The checks may be evaluated independently for each chunk. -/
theorem vacant_of_chunks {α : Type*}
    (raw : Configuration (Position 3) α)
    (need : Finset (Position 3))
    (chunks : List (List (Position 3)))
    (hchunks : ∀ qs ∈ chunks, absentB raw qs = true)
    (hcover : ∀ q ∈ need, ∃ qs ∈ chunks, q ∈ qs) :
    ∀ q ∈ need, Configuration.Vacant raw q := by
  intro q hq
  obtain ⟨qs, hqs, hmem⟩ := hcover q hq
  exact absentB_mem (hchunks qs hqs) hmem

/-- Contradictory material checks cannot certify overlapping needs. -/
theorem initialNeeds_disjoint (S : System 3 Label) (st : S.State)
    (n m : ℕ) (ds : List Bool)
    (hocc : ∀ q ∈ initialOccNeed n m ds,
      ¬ Configuration.Vacant st.1 q)
    (hvac : ∀ q ∈ initialVacNeed S n m ds,
      Configuration.Vacant st.1 q) :
    Disjoint (initialOccNeed n m ds) (initialVacNeed S n m ds) := by
  apply Finset.disjoint_left.mpr
  intro q ho hv
  exact hocc q ho (hvac q hv)

/-- The concrete material checks construct a ledger internally. -/
def initialLedger (S : System 3 Label) (st : S.State)
    (n m : ℕ) (ds : List Bool)
    (hocc : ∀ q ∈ initialOccNeed n m ds,
      ¬ Configuration.Vacant st.1 q)
    (hvac : ∀ q ∈ initialVacNeed S n m ds,
      Configuration.Vacant st.1 q) : Ledger 3 where
  occupied := initialOccNeed n m ds
  vacant := initialVacNeed S n m ds
  disjoint := initialNeeds_disjoint S st n m ds hocc hvac

/-- The constructed ledger supplies the exact initial PROBE ledger contract. -/
theorem initialLedger_holds (S : System 3 Label) (st : S.State)
    (n m : ℕ) (ds : List Bool)
    (hocc : ∀ q ∈ initialOccNeed n m ds,
      ¬ Configuration.Vacant st.1 q)
    (hvac : ∀ q ∈ initialVacNeed S n m ds,
      Configuration.Vacant st.1 q) :
    initial_probe_ledger_holds S n m ds st
      (initialLedger S st n m ds hocc hvac) := by
  refine ⟨⟨hocc, hvac⟩, ?_, ?_, ?_⟩
  · intro q hq
    exact Finset.mem_union_left _
      (Finset.mem_union_right _ hq)
  · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  · intro q hq
    exact Finset.mem_union_right _ hq

end Tile.Section4.Round3.P5DiagnosticInitialMaterial

#print axioms Tile.Section4.Round3.P5DiagnosticInitialMaterial.occupied_of_chunks
#print axioms Tile.Section4.Round3.P5DiagnosticInitialMaterial.vacant_of_chunks
#print axioms Tile.Section4.Round3.P5DiagnosticInitialMaterial.initialLedger_holds