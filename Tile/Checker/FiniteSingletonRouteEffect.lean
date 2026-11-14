/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSingletonRouteHandoff

@[expose] public section


/-! Endpoint effects needed when transporting a suffix cut through a station. -/
set_option autoImplicit false
namespace Tile.ATAM.ForcedPrefix
open Tile.Geometry
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable {S : System d Label} {N : ℕ} (P : ForcedPrefix S N)

/-- Existing blockers persist through every forced prefix. -/
theorem endpoint_occupied_of_initial (p : Position d)
    (h : ¬ Configuration.Vacant (P.state 0).1 p) :
    ¬ Configuration.Vacant (P.state (Fin.last N)).1 p := by
  have hs := P.state_isSubconfiguration_of_le (i := 0) (j := Fin.last N) (by simp)
  cases hp : (P.state 0).1 p with
  | none => exact False.elim (h hp)
  | some tile =>
      have he := hs p tile hp
      simpa [Configuration.Vacant, he]

/-- Every cell listed in the prefix schedule is occupied at its endpoint. -/
theorem endpoint_occupied_of_mem
    (schedule : List S.Placement)
    (hplaces : List.ofFn (fun i : Fin N =>
      ({ position := P.pos i, tile := P.tile i } : S.Placement)) = schedule)
    (move : S.Placement) (hm : move ∈ schedule) :
    ¬ Configuration.Vacant (P.state (Fin.last N)).1 move.position := by
  rw [← hplaces, List.mem_ofFn] at hm
  obtain ⟨i, hi⟩ := hm
  have hp : P.pos i = move.position := congrArg System.Placement.position hi
  have h := P.state_apply_eq_tile_of_hit i (Fin.last N) i.isLt
    (by intro k hik hkn heq; have := P.pos_injective heq; subst k; exact (lt_irrefl _ hik))
  rw [hp] at h
  simpa [Configuration.Vacant, h]

/-- A future vacant cell remains vacant when the current schedule misses it. -/
theorem endpoint_vacant_of_not_mem
    (schedule : List S.Placement)
    (hplaces : List.ofFn (fun i : Fin N =>
      ({ position := P.pos i, tile := P.tile i } : S.Placement)) = schedule)
    (p : Position d) (hv : Configuration.Vacant (P.state 0).1 p)
    (hmiss : ∀ move ∈ schedule, p ≠ move.position) :
    Configuration.Vacant (P.state (Fin.last N)).1 p := by
  apply P.vacant_of_no_prior_hit _ p hv
  intro i _hi
  apply hmiss ⟨P.pos i, P.tile i⟩
  rw [← hplaces, List.mem_ofFn]
  exact ⟨i, rfl⟩

#print axioms endpoint_occupied_of_initial
#print axioms endpoint_occupied_of_mem
#print axioms endpoint_vacant_of_not_mem
end Tile.ATAM.ForcedPrefix
