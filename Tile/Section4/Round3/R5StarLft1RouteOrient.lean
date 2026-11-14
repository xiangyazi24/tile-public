/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarLft1StationOrient
import Tile.Section4.Round3.R5SpellFaithful

/-!
# Orientation of the LIFT_1 keyed routes

The tiles of `LiftLft1R5Shear.shearedRouteFamily` are the entries `en ∈ R5Lift1RouteJ.allE` of
the five fixed sheared route blocks, spelled in the context `(p, k)`:
`rTile p k en = relabel (spellR p k) en.t` (`R5Lift1RouteJ.shearedRoute_eq`).  Each entry has its
receiving face `en.ind`.

* `face_outR`: every labelled face of a route entry other than its receiving face points
  against the receiving face `dirR γ` of its label (the block check `faces_all`).
* `in_dirR`: the receiving face carries the entry's label, received there.
* `mem_route_cases`: every route tile is a block entry tile.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarLft1RouteOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.LiftLft1R5Route (RouteKey)
open Tile.Section4.Round3.R5Lift1RouteJ (LR GR EntR allE eT eLo eW eH annotateR tagR dirR recvR
  faces_all recvR_in inFaceR inLabR spellR routeR txR TR LoR WR HR shearedRoute_eq luE)
open Tile.Section4.Round3.R5Lift1J (relabel relabelMove)

abbrev Parity := Tile.Section4.U4.DelayStructuralControl.Parity

/-- Every labelled face of a route entry other than its receiving face is `(dirR γ).opposite`. -/
theorem face_outR (p : Parity) (k : RouteKey) (en : EntR) (hen : en ∈ allE) (e : Direction 3)
    (γ : GR) (h : relabel (tagR p k) en.t e = some γ) (he : e ≠ en.ind) :
    e = (dirR γ).opposite := by
  obtain ⟨-, hface⟩ := faces_all en hen
  simp only [relabel] at h
  cases ht : en.t e with
  | none => rw [ht] at h; cases h
  | some l =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rcases hface e with hb | hind | ⟨n, hn, he', hl⟩
    · rw [ht] at hb; cases hb
    · exact absurd hind he
    · rw [ht] at hl
      have hll := Option.some.inj hl
      subst hll
      rw [(recvR_in p k n hn).2]
      exact he'

/-- The receiving face of a route entry carries its label, received there. -/
theorem in_dirR (p : Parity) (k : RouteKey) (en : EntR) (hen : en ∈ allE) :
    relabel (tagR p k) en.t en.ind = some (tagR p k (inLabR en)) ∧
      dirR (tagR p k (inLabR en)) = en.ind := by
  refine ⟨?_, (recvR_in p k en hen).2⟩
  simp only [relabel, inFaceR en (faces_all en hen).1, Option.map_some]

/-- The String tile of a route entry. -/
def rTile (p : Parity) (k : RouteKey) (en : EntR) : PhysicalTile 3 String :=
  relabel (spellR p k) en.t

/-- The translation of a move keeps its tile. -/
theorem txR_snd (d : ℤ) (m : Tile.Section4.Round3.R5Lift1RouteJ.MoveR) : (txR d m).2 = m.2 := rfl

theorem annotateR_tiles : ∀ (pr : R5OutBtermLiftJ.Pt) (L : List Tile.Section4.Round3.R5Lift1RouteJ.MoveR),
    ∀ m ∈ L, ∃ en ∈ annotateR pr L, en.t = m.2
  | _, [], m, hm => by simp at hm
  | pr, a :: rest, m, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨en, hen, he⟩ := annotateR_tiles _ rest m hm
      exact ⟨en, List.mem_cons_of_mem _ hen, he⟩

theorem annotateR_mem : ∀ (pr : R5OutBtermLiftJ.Pt) (L : List Tile.Section4.Round3.R5Lift1RouteJ.MoveR),
    ∀ en ∈ annotateR pr L, ∃ m ∈ L, en.t = m.2
  | _, [], en, hen => by simp [annotateR] at hen
  | pr, a :: rest, en, hen => by
    rcases List.mem_cons.mp hen with rfl | hen
    · exact ⟨a, List.mem_cons_self, rfl⟩
    · obtain ⟨m, hm, he⟩ := annotateR_mem _ rest en hen
      exact ⟨m, List.mem_cons_of_mem _ hm, he⟩

/-- Every move of the local route is a block entry tile. -/
theorem routeR_tiles (n : ℕ) (m : Tile.Section4.Round3.R5Lift1RouteJ.MoveR) (hm : m ∈ routeR n) :
    ∃ en ∈ allE, en.t = m.2 := by
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := Tile.Section4.Round3.R5Lift1RouteJ.sub_allE
  simp only [routeR, List.mem_append, List.mem_map, List.mem_flatMap] at hm
  rcases hm with (⟨m0, hm0, rfl⟩ | ⟨i, -, m0, hm0, rfl⟩) | hm
  · obtain ⟨en, hen, he⟩ := annotateR_tiles _ _ m0 hm0
    exact ⟨en, sT en hen, he⟩
  · rw [txR_snd]
    rcases hm0 with hm0 | hm0
    · cases hf : decide (i + 1 = n)
      · rw [hf] at hm0
        obtain ⟨en, hen, he⟩ := annotateR_tiles _ _ m0 hm0
        exact ⟨en, sLf en hen, he⟩
      · rw [hf] at hm0
        obtain ⟨en, hen, he⟩ := annotateR_tiles _ _ m0 hm0
        exact ⟨en, sLt en hen, he⟩
    · obtain ⟨en, hen, he⟩ := annotateR_tiles _ _ m0 hm0
      exact ⟨en, sW en hen, he⟩
  · obtain ⟨en, hen, he⟩ := annotateR_tiles _ _ m hm
    exact ⟨en, sH en hen, he⟩

theorem routeTile_cases (i : LiftLft1R5Shear.RouteIndex) :
    ∃ p k en, en ∈ allE ∧ LiftLft1R5Shear.shearedRouteFamily.gen i = rTile p k en := by
  obtain ⟨x, j⟩ := i
  have key : ∀ m ∈ LiftLft1R5Shear.shearedRoutePiece x.1 x.2.1 x.2.2, ∃ en,
      en ∈ allE ∧ m.2 = rTile x.1 x.2.1 en := by
    intro m hm
    have h1 : LiftLft1R5Shear.shearedRoutePiece x.1 x.2.1 x.2.2 =
        (routeR (x.2.2.val + 1)).map (relabelMove (spellR x.1 x.2.1)) :=
      shearedRoute_eq x.1 x.2.1 (x.2.2.val + 1) (by omega)
    rw [h1] at hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    obtain ⟨en, hen, he⟩ := routeR_tiles _ m0 hm0
    exact ⟨en, hen, by simp only [relabelMove, rTile, he]⟩
  obtain ⟨en, hen, he⟩ := key _ (List.getElem_mem j.isLt)
  exact ⟨_, _, en, hen, he⟩

/-- **Every LIFT_1 route tile is a block entry tile.** -/
theorem mem_route_cases (t : PhysicalTile 3 String)
    (ht : t ∈ LiftLft1R5Shear.shearedRouteFamily.stock) :
    ∃ p k en, en ∈ allE ∧ t = rTile p k en := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  exact routeTile_cases i

end Tile.Section4.Round3.R5StarLft1RouteOrient

#print axioms Tile.Section4.Round3.R5StarLft1RouteOrient.face_outR
#print axioms Tile.Section4.Round3.R5StarLft1RouteOrient.in_dirR
#print axioms Tile.Section4.Round3.R5StarLft1RouteOrient.mem_route_cases
