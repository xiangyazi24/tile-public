/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Boundary provenance is reduced to five first roles, five last roles and
   the two forks, without enumerating any internal source position. -/
module
public import Tile.Section4.Round3.WorkingResetBoundaryGeometry

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.WorkingResetFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6StructuralStitch (ResetPhase points)
open Tile.Section4.Round3.Q6StructuralWorkingReset
open Tile.Section4.Round3.Q6StructuralReturn (xm xp ym yp zm zp)

theorem faces_boundary_source (r : ResetRole) (b : Boundary) (d : Direction 3)
    (h : faces r d = some (boundaryLabel b)) :
    (∃ p, r = .inl ⟨p, firstIndex p⟩ ∧ firstBoundary p = b ∧ d = firstDirection p) ∨
    (∃ p, r = .inl ⟨p, lastIndex p⟩ ∧ finalBoundary p = b ∧ d = finalDirection p) ∨
    (∃ f, r = .inr f ∧
      ((d = xp ∧ b = if f then .tailFork else .arrive) ∨
       (d = zm ∧ b = if f then .lowerFirst else .lowerMiddle) ∨
       (d = zp ∧ b = .upper))) := by
  rcases r with ⟨p, i⟩ | f
  · rcases resetTile_boundary_source p i b d h with ⟨rfl, hb, hd⟩ | ⟨rfl, hb, hd⟩
    · exact Or.inl ⟨p, rfl, hb, hd.trans (incoming_first p)⟩
    · exact Or.inr (Or.inl ⟨p, rfl, hb, hd⟩)
  · exact Or.inr (Or.inr ⟨f, rfl, resetFork_boundary_source f d b h⟩)

/-- The west-in reverse face has exactly the two lower-phase endpoints. -/
theorem westIn_reverse_source (r : ResetRole)
    (h : faces r xm = some (boundaryLabel .westIn)) :
    r = .inl ⟨.lowerFirst, lastIndex .lowerFirst⟩ ∨
      r = .inl ⟨.lowerMiddle, lastIndex .lowerMiddle⟩ := by
  rcases faces_boundary_source r .westIn xm h with
    ⟨p, hr, hb, hd⟩ | ⟨p, hr, hb, hd⟩ | ⟨f, hr, hf⟩
  · cases p <;> simp_all [firstBoundary, firstDirection, xm, xp]
  · cases p <;> simp_all [finalBoundary]
  · cases f <;> simp_all

/-- Both reset forks really retain the reverse upper receiver face. -/
theorem upper_reverse_source (r : ResetRole)
    (h : faces r zp = some (boundaryLabel .upper)) :
    r = .inr true ∨ r = .inr false := by
  rcases faces_boundary_source r .upper zp h with
    ⟨p, hr, hb, hd⟩ | ⟨p, hr, hb, hd⟩ | ⟨f, hr, hf⟩
  · cases p <;> simp_all [firstBoundary, firstDirection, zm, zp]
  · cases p <;> simp_all [finalBoundary]
  · cases f <;> simp_all

theorem tailFork_forward_unique (r : ResetRole)
    (h : faces r xp = some (boundaryLabel .tailFork)) : r = .inr true := by
  rcases faces_boundary_source r .tailFork xp h with
    ⟨p, hr, hb, hd⟩ | ⟨p, hr, hb, hd⟩ | ⟨f, hr, hf⟩
  · cases p <;> simp_all [firstBoundary]
  · cases p <;> simp_all [finalBoundary, finalDirection, xm, xp]
  · cases f <;> simp_all [xp, zm, zp]

theorem arrive_forward_unique (r : ResetRole)
    (h : faces r xp = some (boundaryLabel .arrive)) : r = .inr false := by
  rcases faces_boundary_source r .arrive xp h with
    ⟨p, hr, hb, hd⟩ | ⟨p, hr, hb, hd⟩ | ⟨f, hr, hf⟩
  · cases p <;> simp_all [firstBoundary]
  · cases p <;> simp_all [finalBoundary, finalDirection, xm, xp]
  · cases f <;> simp_all [xp, zm, zp]

theorem lowerFirst_forward_unique (r : ResetRole)
    (h : faces r zp = some (boundaryLabel .lowerFirst)) :
    r = .inl ⟨.lowerFirst, firstIndex .lowerFirst⟩ := by
  rcases faces_boundary_source r .lowerFirst zp h with
    ⟨p, hr, hb, hd⟩ | ⟨p, hr, hb, hd⟩ | ⟨f, hr, hf⟩
  · cases p <;> simp_all [firstBoundary]
  · cases p <;> simp_all [finalBoundary]
  · cases f <;> simp_all [xp, zm, zp]

theorem lowerMiddle_forward_unique (r : ResetRole)
    (h : faces r zp = some (boundaryLabel .lowerMiddle)) :
    r = .inl ⟨.lowerMiddle, firstIndex .lowerMiddle⟩ := by
  rcases faces_boundary_source r .lowerMiddle zp h with
    ⟨p, hr, hb, hd⟩ | ⟨p, hr, hb, hd⟩ | ⟨f, hr, hf⟩
  · cases p <;> simp_all [firstBoundary]
  · cases p <;> simp_all [finalBoundary]
  · cases f <;> simp_all [xp, zm, zp]

theorem westIn_forward_unique (r : ResetRole)
    (h : faces r xp = some (boundaryLabel .westIn)) :
    r = .inl ⟨.west, firstIndex .west⟩ := by
  rcases faces_boundary_source r .westIn xp h with
    ⟨p, hr, hb, hd⟩ | ⟨p, hr, hb, hd⟩ | ⟨f, hr, hf⟩
  · cases p <;> simp_all [firstBoundary]
  · cases p <;> simp_all [finalBoundary, finalDirection, xp, xm]
  · cases f <;> simp_all

theorem upper_forward_unique (r : ResetRole)
    (h : faces r zm = some (boundaryLabel .upper)) :
    r = .inl ⟨.head, firstIndex .head⟩ := by
  rcases faces_boundary_source r .upper zm h with
    ⟨p, hr, hb, hd⟩ | ⟨p, hr, hb, hd⟩ | ⟨f, hr, hf⟩
  · cases p <;> simp_all [firstBoundary]
  · cases p <;> simp_all [finalBoundary]
  · cases f <;> simp_all [xp, zm, zp]

/-- The final head's receiver belongs to the adjacent periodic-return family,
not to the working-reset source family. -/
theorem returnEntry_forward_absent (r : ResetRole)
    (h : faces r zp = some (boundaryLabel .returnEntry)) : False := by
  rcases faces_boundary_source r .returnEntry zp h with
    ⟨p, hr, hb, hd⟩ | ⟨p, hr, hb, hd⟩ | ⟨f, hr, hf⟩
  · cases p <;> simp_all [firstBoundary]
  · cases p <;> simp_all [finalBoundary, finalDirection, zp, zm]
  · cases f <;> simp_all

end Tile.Section4.Round3.WorkingResetFibres

#print axioms Tile.Section4.Round3.WorkingResetFibres.westIn_reverse_source
#print axioms Tile.Section4.Round3.WorkingResetFibres.upper_reverse_source
#print axioms Tile.Section4.Round3.WorkingResetFibres.tailFork_forward_unique
#print axioms Tile.Section4.Round3.WorkingResetFibres.returnEntry_forward_absent
