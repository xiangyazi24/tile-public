/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Exhaustive symbolic source occurrences of an actual private reset edge.
   Geometry is deliberately kept as a direction equality for the next layer. -/
module
public import Tile.Section4.Round3.WorkingResetLabels

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.WorkingResetFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6StructuralNativeReturn (toward)
open Tile.Section4.Round3.Q6StructuralStitch (ResetPhase points)
open Tile.Section4.Round3.Q6StructuralWorkingReset

/-- A private edge can occur only at its producer or the immediately following
source index. The producer occurrence retains its exact outgoing direction. -/
theorem resetTile_edge_source
    (p q : ResetPhase) (i : Fin (points p).length) (k : Nat) (d : Direction 3)
    (h : resetTile p i d = some (edge q k)) :
    p = q ∧ (i.val = k + 1 ∨ (i.val = k ∧
      ∃ hn : i.val + 1 < (points p).length,
        d = toward ((points p)[i.val]) ((points p)[i.val + 1]'hn))) := by
  let din := toward ((points p)[i.val])
    (if hi : i.val = 0 then producer p else (points p)[i.val - 1]'(by omega))
  change (if d = din then some (if i.val = 0 then firstLabel p else edge p (i.val - 1))
    else if hn : i.val + 1 < (points p).length then
      if d = toward ((points p)[i.val]) ((points p)[i.val + 1]'hn)
        then some (edge p i.val) else none
    else if d = finalDirection p then some (finalLabel p) else none) = _ at h
  by_cases hd : d = din
  · rw [if_pos hd] at h
    by_cases hi : i.val = 0
    · rw [if_pos hi] at h
      exact False.elim (firstLabel_ne_edge p q k (Option.some.inj h))
    · rw [if_neg hi] at h
      obtain ⟨hp, hk⟩ := (edge_eq_iff p q (i.val - 1) k).mp (Option.some.inj h)
      exact ⟨hp, Or.inl (by omega)⟩
  · rw [if_neg hd] at h
    by_cases hn : i.val + 1 < (points p).length
    · rw [dif_pos hn] at h
      split_ifs at h with hout
      · obtain ⟨hp, hk⟩ := (edge_eq_iff p q i.val k).mp (Option.some.inj h)
        exact ⟨hp, Or.inr ⟨hk, hn, hout⟩⟩
    · rw [dif_neg hn] at h
      split_ifs at h
      · exact False.elim (finalLabel_ne_edge p q k (Option.some.inj h))

/-- Constructor-level edge provenance for the complete actual working-reset
family. The two forks cannot add any private serial edge. -/
theorem faces_edge_source
    (r : ResetRole) (q : ResetPhase) (k : Nat) (d : Direction 3)
    (h : faces r d = some (edge q k)) :
    ∃ i : Fin (points q).length, r = .inl ⟨q, i⟩ ∧
      (i.val = k + 1 ∨ (i.val = k ∧
        ∃ hn : i.val + 1 < (points q).length,
          d = toward ((points q)[i.val]) ((points q)[i.val + 1]'hn))) := by
  rcases r with ⟨p, i⟩ | b
  · obtain ⟨hp, hi⟩ := resetTile_edge_source p q i k d h
    subst p
    exact ⟨i, rfl, hi⟩
  · exact False.elim (resetFork_ne_edge b d q k h)

end Tile.Section4.Round3.WorkingResetFibres

#print axioms Tile.Section4.Round3.WorkingResetFibres.resetTile_edge_source
#print axioms Tile.Section4.Round3.WorkingResetFibres.faces_edge_source
