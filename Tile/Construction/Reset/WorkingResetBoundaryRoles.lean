/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Boundary provenance is reduced to five first roles, five last roles and
   the two forks, without enumerating any internal source position. -/
module
public import Tile.Construction.Reset.WorkingResetBoundaryGeometry

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Reset.WorkingResetFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Stitch (ResetPhase points)
open Tile.Construction.Prefix.WorkingReset
open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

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

end Tile.Construction.Reset.WorkingResetFibres

#print axioms Tile.Construction.Reset.WorkingResetFibres.tailFork_forward_unique
#print axioms Tile.Construction.Reset.WorkingResetFibres.returnEntry_forward_absent
