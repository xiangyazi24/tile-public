/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Route.Contacts
import Tile.MRW20.ShieldExamples

/-!
# Non-vacuity for row 29 (Claim 3.10) on a `j < k` shield

The four-tile instance of P10-3: one tile type (the all-glue `uTile` of `ShieldExamples`; its
north/south glues play no role below), seed `U@(0,0)`, path `P_n = U@(n+1,0)` for `n = 0..3`,
shield `(i,j,k) = (0,1,2)` (so `j < k`), pumping vector `v = P_iP_j = (1,0)`.

* Row 12 visibility: every obstacle of `O(P,σ)` (path bonds and the anchor `(1,0)–(0,0)`) lies
  on row `0`, so every glue of `P` is visible from the north and from the south.
* Row 14: `(0,1,2)` is a shield.
* Row 28: the only admissible route is `P_0 P_1 P_2`, so `q* = [(1,0),(2,0),(3,0)]`,
  `r = r̂ = [(2,0),(3,0)]` (no DEG: on a straight path the final edge `{P_2,P_3}` is not a
  translated edge).
* Row 29: `claim_3_10_cutRoute` applies with `r̂_0 = P_1`, `r̂_1 = P_2`.
-/

namespace Tile
namespace MRW20
namespace Route
namespace ContactsExample

open Geometry Geometry.Planar ATAM ATAM.Paths ShieldExample

/-- Seed `U@(0,0)`. -/
abbrev sys4 : System 2 Unit := rootSystem (pos2 0 0)

/-- `P = (1,0),(2,0),(3,0),(4,0)`. -/
def path4 : TypedPath 2 sys4.glue.interactionLaw where
  nodes := [(pos2 1 0, uTile), (pos2 2 0, uTile), (pos2 3 0, uTile), (pos2 4 0, uTile)]
  ne_nil := by simp
  simple := by
    refine ⟨by simp [TypedWord.positions], ?_⟩
    refine List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_
      (List.IsChain.cons_cons ?_ (List.isChain_singleton _)))
    · simpa using step_east (pos2 0 0) 1 0
    · simpa using step_east (pos2 0 0) 2 0
    · simpa using step_east (pos2 0 0) 3 0

theorem path4_producible : ProduciblePath sys4 path4 := by
  refine ⟨(pos2 0 0, uTile), ?_, ?_, ?_, ?_⟩
  · show System.SingletonRoot.raw (pos2 0 0) uTile (pos2 0 0) = some uTile
    exact System.SingletonRoot.raw_root _ uTile
  · simpa [path4, TypedPath.head] using step_east (pos2 0 0) 0 0
  · intro n hn
    simp only [path4, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> exact Finset.mem_singleton_self _
  · intro n hn
    simp only [path4, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact System.SingletonRoot.raw_of_ne (root := pos2 0 0) (p := pos2 1 0) uTile
        (pos2_ne (by decide))
    · exact System.SingletonRoot.raw_of_ne (root := pos2 0 0) (p := pos2 2 0) uTile
        (pos2_ne (by decide))
    · exact System.SingletonRoot.raw_of_ne (root := pos2 0 0) (p := pos2 3 0) uTile
        (pos2_ne (by decide))
    · exact System.SingletonRoot.raw_of_ne (root := pos2 0 0) (p := pos2 4 0) uTile
        (pos2_ne (by decide))

theorem obstacles4_row0 : ∀ s ∈ obstacles sys4 path4, s.1 1 = 0 ∧ s.2 1 = 0 := by
  rintro s ((hs | ⟨hadj, h1, h2⟩) | ⟨h1, -, h2⟩)
  · change s ∈ [(pos2 1 0, pos2 2 0), (pos2 2 0, pos2 3 0), (pos2 3 0, pos2 4 0)] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · rw [rootSystem_support, Set.mem_singleton_iff] at h1 h2
    exact absurd (h1.trans h2.symm) hadj.ne
  · rw [rootSystem_support, Set.mem_singleton_iff] at h2
    rw [h1, h2]; exact ⟨rfl, rfl⟩

/-- Row 12: every glue of `P` is visible from the north and from the south against `O(P,σ)`. -/
theorem vis4 (a : ℕ) (ha : a < 3) (e : Direction 2) (he : e = north ∨ e = south) :
    GlueVisible sys4 path4 a e := by
  refine ⟨by simp [path4]; omega, fun s hs x hx => row0_not_hits (obstacles4_row0 s hs) ?_ he hx⟩
  interval_cases a <;> rfl

theorem east4 (a : ℕ) (ha : a < 3) : GluePoints path4 a east := by
  rw [gluePoints_east_iff]
  refine ⟨by simp [path4]; omega, ?_⟩
  interval_cases a <;> decide

/-- Row 14: `(0, 1, 2)` is a shield of `P` with `j < k`. -/
theorem shield4 : IsShield sys4 path4 0 1 2 where
  lt_ij := by decide
  le_jk := by decide
  lt_len := by simp [path4]
  east_i := east4 0 (by decide)
  east_j := east4 1 (by decide)
  same_glue := rfl
  vis_i := vis4 0 (by decide) _ (Or.inr rfl)
  vis_j := vis4 1 (by decide) _ (Or.inr rfl)
  vis_k := vis4 2 (by decide) _ (Or.inl rfl)
  clear := by
    intro a ha hak x hx
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · exact row0_not_hits ⟨rfl, rfl⟩ (by rfl) (Or.inl rfl) hx
    · exact row0_not_hits ⟨rfl, rfl⟩ (by rfl) (Or.inl rfl) hx

theorem p0 : pathPos path4 0 = pos2 1 0 := rfl
theorem p1 : pathPos path4 1 = pos2 2 0 := rfl
theorem p2 : pathPos path4 2 = pos2 3 0 := rfl

/-- Every admissible route of the shield `(0,1,2)` is `P_0 P_1 P_2`. -/
theorem admissible_eq {q : List (Position 2)} (hq : Admissible shield4 q) :
    q = [pos2 1 0, pos2 2 0, pos2 3 0] := by
  obtain ⟨rest, rfl⟩ := eq_cons_cons_of_take hq.firstTwo
  have hnd := hq.nodup
  cases rest with
  | nil =>
    exfalso
    have ht := hq.terminal.1
    have e1 : (glueMid path4 2).1 = 14 := rfl
    have e2 : lastPos [pathPos path4 0, pathPos path4 (0 + 1)] 0 = 2 := rfl
    rw [e1, e2] at ht
    omega
  | cons x rest =>
    have hxy : GraphEdge path4 0 1 2 (pathPos path4 (0 + 1)) x :=
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hq.edges).2).1
    simp only [zero_add] at hxy hnd
    have hx : x = pos2 3 0 := by
      rcases hxy with h | ⟨n, h1, h2, h⟩ | ⟨n, h1, h2, -⟩
      · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
        · rw [p0, p1] at h1; exact absurd h1 (pos2_ne (by decide))
        · rw [h2] at hnd; simp at hnd
      · obtain rfl : n = 1 := by omega
        rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact h2
        · rw [p1, p2] at h1; exact absurd h1 (pos2_ne (by decide))
      · omega
    subst hx
    cases rest with
    | nil => rfl
    | cons y rest =>
      exfalso
      have hyz : GraphEdge path4 0 1 2 (pos2 3 0) y :=
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp
          (List.isChain_cons_cons.mp hq.edges).2).2).1
      rcases hyz with h | ⟨n, h1, h2, h⟩ | ⟨n, h1, h2, -⟩
      · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [p0] at h1; exact pos2_ne (by decide) h1
        · rw [zero_add, p1] at h1; exact pos2_ne (by decide) h1
      · obtain rfl : n = 1 := by omega
        rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
        · rw [p1] at h1; exact pos2_ne (by decide) h1
        · rw [h2] at hnd; simp at hnd
      · omega

/-- **Row 28 (non-vacuity, `j < k`).**  `q* = [(1,0),(2,0),(3,0)]`. -/
theorem qStar_shield4 : qStar shield4 = [pos2 1 0, pos2 2 0, pos2 3 0] :=
  admissible_eq (qStar_admissible shield4)

theorem route_shield4 : route shield4 = [pos2 2 0, pos2 3 0] := by
  unfold route; rw [qStar_shield4]; rfl

/-- **Row 28a (no DEG).**  `r̂ = r = [(2,0),(3,0)]`. -/
theorem cutRoute_shield4 : cutRoute shield4 = [pos2 2 0, pos2 3 0] := by
  unfold cutRoute
  rw [normalize_of_not, route_shield4]
  rintro ⟨pre, a, b, -, -, n, hn1, hn2, -⟩
  omega

/-- **Row 29 (non-vacuity, `j < k`).**  Every hypothesis of `claim_3_10_cutRoute` holds on the
shield `(0,1,2)` with `r̂_0 = pos(P_1)`, `r̂_1 = pos(P_2)` (`a = 0 < b = 1`, `d = 1`, `e = 2`), and
the claim returns `1 < 2`. -/
theorem claim_3_10_shield4 : (1 : ℕ) < 2 :=
  claim_3_10_cutRoute shield4 (a := 0) (b := 1) (d := 1) (e := 2) (by decide)
    (by rw [cutRoute_shield4]; decide) (by decide) (by decide)
    (by rw [List.getElem_of_eq cutRoute_shield4]; rfl)
    (by rw [List.getElem_of_eq cutRoute_shield4]; rfl)

/-- The hypotheses of row 29 are jointly satisfiable on this `j < k` shield (the contact set of
`r̂` with `P_{i+1..k}` is the whole of `r̂`). -/
theorem contacts_shield4 : ∃ (a b d e : ℕ) (_ : a < b) (_ : b < (cutRoute shield4).length),
    (0 + 1 ≤ d ∧ d ≤ 2) ∧ (0 + 1 ≤ e ∧ e ≤ 2) ∧
    (cutRoute shield4)[a] = pathPos path4 d ∧ (cutRoute shield4)[b] = pathPos path4 e :=
  ⟨0, 1, 1, 2, by decide, by rw [cutRoute_shield4]; decide, by decide, by decide,
    by rw [List.getElem_of_eq cutRoute_shield4]; rfl,
    by rw [List.getElem_of_eq cutRoute_shield4]; rfl⟩

end ContactsExample
end Route
end MRW20
end Tile
