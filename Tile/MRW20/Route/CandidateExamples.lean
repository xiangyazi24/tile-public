/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Route.Candidate
import Tile.MRW20.ShieldExamples

/-!
# Non-vacuity for rows 27a, 28, 28a

On the PLAN §5.11.7 instance of `ShieldExamples` (one all-glue type, seed `(−1,0)`,
`P = (0,0),(1,0),(2,0)`, shield `(0,1,1)`): the only admissible route is `P_0 P_1`, so
`q* = [(0,0),(1,0)]`, `r = r̂ = [(1,0)]` (no DEG: the translated edge family is empty when
`j = k`).

The DEG trigger itself is checked on words (trap 3 of the S2a reading): an edge equal to
`{P_k, P_{k+1}}` that is not the final edge does not trigger.
-/

namespace Tile
namespace MRW20
namespace Route
namespace CandidateExample

open Geometry Geometry.Planar ATAM ATAM.Paths ShieldExample

theorem pE0 : pathPos pathE 0 = pos2 0 0 := rfl
theorem pE1 : pathPos pathE 1 = pos2 1 0 := rfl

/-- Every admissible route of the shield `(0,1,1)` is `P_0 P_1`. -/
theorem admissible_eq {q : List (Position 2)} (hq : Admissible shieldE q) :
    q = [pos2 0 0, pos2 1 0] := by
  obtain ⟨rest, rfl⟩ := eq_cons_cons_of_take hq.firstTwo
  cases rest with
  | nil => rfl
  | cons x rest =>
    exfalso
    have hxy : GraphEdge pathE 0 1 1 (pathPos pathE (0 + 1)) x :=
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hq.edges).2).1
    rcases hxy with h | ⟨n, h1, h2, -⟩ | ⟨n, h1, h2, -⟩
    · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
      · simp only [zero_add, pE0, pE1] at h1
        exact pos2_ne (by decide) h1
      · have hnd := hq.nodup
        rw [h2] at hnd
        simp at hnd
    · omega
    · omega

/-- **Rows 27a, 28 (non-vacuity).**  On the shield `(0,1,1)`: `q* = [(0,0),(1,0)]`. -/
theorem qStar_shieldE : qStar shieldE = [pos2 0 0, pos2 1 0] :=
  admissible_eq (qStar_admissible shieldE)

theorem route_shieldE : route shieldE = [pos2 1 0] := by
  unfold route; rw [qStar_shieldE]; rfl

/-- **Row 28a (non-vacuity, no DEG).**  `r̂ = r = [(1,0)]`. -/
theorem cutRoute_shieldE : cutRoute shieldE = [pos2 1 0] := by
  unfold cutRoute
  rw [normalize_of_not, route_shieldE]
  rintro ⟨pre, a, b, he, -, n, hn1, hn2, -⟩
  omega

/-- The source route `P_{0..1}` is admissible (row 28, mrw. 1143–1145). -/
example : Admissible shieldE [pos2 0 0, pos2 1 0] := srcRoute_admissible shieldE

/-- **Row 28a, trap 3.**  On `P`, with `(i,j,k) = (0,1,1)`: the word `[(0,0),(1,0),(1,1)]`
contains the edge `{(0,0),(1,0)}` = `{P_0, P_1}` but its final edge is `{(1,0),(1,1)}`, so DEG
does not fire (for any `k`, the final edge must itself be `{P_k, P_{k+1}}`). -/
example : ¬FinalEdgeDeg pathE 0 1 0 [pos2 0 0, pos2 1 0, pos2 1 1] := by
  rintro ⟨pre, a, b, he, hab, -⟩
  have h2 : [pos2 0 0, pos2 1 0, pos2 1 1] = [pos2 0 0] ++ [pos2 1 0, pos2 1 1] := rfl
  rw [h2] at he
  obtain ⟨rfl, rfl, rfl⟩ : pre = [pos2 0 0] ∧ a = pos2 1 0 ∧ b = pos2 1 1 := by
    have := List.append_inj' he rfl
    simp at this
    exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
  simp only [zero_add, pE0, pE1] at hab
  rcases Sym2.eq_iff.mp hab with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact pos2_ne (by decide) h1
  · exact pos2_ne (by decide) h2

end CandidateExample
end Route
end MRW20
end Tile
