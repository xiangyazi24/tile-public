/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.RegionD
import Tile.MRW20.Route.Candidate

/-!
# MRW20 Claim 3.13: the translated route `E[r̂] + P_iP_j` and the region `D` (row 33)

MRW20 PLAN v10 §2 row **33** (Claim 3.13, mrw. 1330–1654): "`E[r] + P_iP_j` is entirely in
`D`."  The route is the DEG-normalised `r̂ = Route.cutRoute h` (row 28a), translated by the
pumping vector `P_iP_j = pos(P_j) − pos(P_i)` (`fwdShift`); `D` is the closed right shore of
the cut `d` (`IsShield.cutD`, row 31).

Scale-four reading (as in `Route.Admissible`): "entirely in `D`" is edge-aware.  Every micro
point of the embedded curve (`EmbPt`: tile centres and the micro points of every bond) is in the
closed right shore of `d`, and every unit micro step of a bond (`EmbStep`) is a `RightEdge` of
`d` (a cut edge of `d` or both flanking cells right of `d`).

This module fixes the statement (`TranslatedRouteInD`) and the consequences that later rows
consume (`TranslatedRouteInD.vertex`: each translated route vertex is in `D`); the planar proof of
Claim 3.13 itself is open (see `comms/route3-report.md`: it needs row 29, Claim 3.10, which is
not yet in Lean).  It also records the elementary facts on the first route vertex:
`r̂_0 + P_iP_j = pos(P_{j+1})` (`fwd_head`), which lies on `d`.
-/

namespace Tile
namespace MRW20
namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Vectors

variable {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law) (i j : ℕ)

/-- `P_iP_j = pos(P_j) − pos(P_i)`: the pumping vector of the shield. -/
def fwdShift : Position 2 := pathPos P j - pathPos P i

variable {P i j}

theorem fwd_back (x : Position 2) :
    Position.translate (fwdShift P i j) (Position.translate (backShift P i j) x) = x := by
  unfold Position.translate fwdShift backShift
  funext c; simp only [Pi.add_apply, Pi.sub_apply]; omega

theorem back_fwd (x : Position 2) :
    Position.translate (backShift P i j) (Position.translate (fwdShift P i j) x) = x := by
  unfold Position.translate fwdShift backShift
  funext c; simp only [Pi.add_apply, Pi.sub_apply]; omega

theorem translate_back_eq_iff {x y : Position 2} :
    Position.translate (backShift P i j) x = y ↔ x = Position.translate (fwdShift P i j) y := by
  constructor
  · rintro rfl; rw [fwd_back]
  · rintro rfl; rw [back_fwd]

end Vectors

/-! ## The embedded curve of a word of positions -/

section Embedded

/-- Micro points of the canonical embedding `E[r]` of a word `r` of positions: its tile centres
and the micro points of its bonds. -/
def EmbPt (r : List (Position 2)) (x : Point) : Prop :=
  (∃ y ∈ r, x = scale4Position y) ∨ ∃ e ∈ r.zip r.tail, ∃ t, t ≤ 4 ∧ x = segPt e.1 e.2 t

/-- Unit micro steps of the bonds of `E[r]`. -/
def EmbStep (r : List (Position 2)) (x y : Point) : Prop :=
  ∃ e ∈ r.zip r.tail, ∃ t, t < 4 ∧ x = segPt e.1 e.2 t ∧ y = segPt e.1 e.2 (t + 1)

/-- `E[r]` lies in the closed right shore of `κ`, edge-aware. -/
structure EmbeddedInClosedRight (κ : TwoEndedCut) (r : List (Position 2)) : Prop where
  pts : ∀ x, EmbPt r x → κ.ClosedRight x
  steps : ∀ x y, EmbStep r x y → ∀ e : UnitEdge, e.Traverses x y → κ.RightEdge e

theorem EmbeddedInClosedRight.vertex {κ : TwoEndedCut} {r : List (Position 2)}
    (h : EmbeddedInClosedRight κ r) {y : Position 2} (hy : y ∈ r) :
    κ.ClosedRight (scale4Position y) :=
  h.pts _ (Or.inl ⟨y, hy, rfl⟩)

end Embedded

/-! ## Row 33: the statement of Claim 3.13 -/

section Claim313

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

variable (P i j) in
/-- `r̂ + P_iP_j`: the normalised route translated by the pumping vector. -/
def translatedRoute (r : List (Position 2)) : List (Position 2) :=
  r.map (Position.translate (fwdShift P i j))

/-- **Row 33 — Claim 3.13** (mrw. 1330–1331), statement: `E[r̂] + P_iP_j` is entirely in the
closed region `D`, edge-aware (every micro point in the closed right shore of `d`, every unit
micro step a `RightEdge` of `d`). -/
def TranslatedRouteInD (h : IsShield S P i j k) : Prop :=
  EmbeddedInClosedRight h.cutD (translatedRoute P i j (cutRoute h))

/-- **Row 33, consumed form.**  Every translated vertex `r̂_s + P_iP_j` is in `D`. -/
theorem TranslatedRouteInD.vertex {h : IsShield S P i j k} (h33 : TranslatedRouteInD h)
    {y : Position 2} (hy : y ∈ cutRoute h) :
    h.cutD.ClosedRight (scale4Position (Position.translate (fwdShift P i j) y)) :=
  EmbeddedInClosedRight.vertex h33 (List.mem_map_of_mem hy)

/-- `pos(P_{i+1}) + P_iP_j = pos(P_{j+1})`: glues `i` and `j` both point east. -/
theorem _root_.Tile.MRW20.IsShield.fwd_succ (h : IsShield S P i j k) :
    Position.translate (fwdShift P i j) (pathPos P (i + 1)) = pathPos P (j + 1) := by
  have hi := h.east_i.2
  have hj := h.east_j.2
  unfold fwdShift
  rw [hi, hj]
  unfold Position.translate
  funext c; simp only [Pi.add_apply, Pi.sub_apply]; omega

/-- The first vertex of `r̂ + P_iP_j` is `pos(P_{j+1})`. -/
theorem fwd_head (h : IsShield S P i j k) :
    ∃ rest, translatedRoute P i j (cutRoute h) = pathPos P (j + 1) :: rest := by
  obtain ⟨rest, hr⟩ := cutRoute_head h
  refine ⟨rest.map (Position.translate (fwdShift P i j)), ?_⟩
  rw [translatedRoute, hr, List.map_cons, h.fwd_succ]

end Claim313

end Route
end MRW20
end Tile
