/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.SemanticGeometry
public import Tile.Construction.Prefix.PathGeometry

@[expose] public section


/-!
# Cells of the seven Q6SER station geometries

The seven numeric geometries `Q6serGen.qgeom g` are the source station paths
`Tile.Construction.Passes.Lift.SemanticGeometry.positions b w tail trigger` (`qgeom_cases`). A
station path is the concatenation of its source links: reader, store, double (tail stations only),
return, LO, marker (tail stations only), BACKWRITE (the trigger only), guide and fork. Facts about
all seven geometries are therefore facts about these links (`positions_all`), and single cells are
found in the link that contains them (`guide_cell_mem`, `marker_cell_mem`,
`backwrite_index_mem`).
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationGeometryCells

open Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Prefix.PrefixStructuralReader (Role readerPos)
open Tile.Construction.Passes.Lift.SemanticGeometry
    (positions store returning double marker backwrite
  guide)

/-- **The seven numeric Q6SER geometries are source station paths**: a property of every
station path holds for every numeric geometry. Only geometry `4`, the trigger, has the
BACKWRITE link. -/
theorem qgeom_cases (P : List (Position 3) → Prop) (g : Fin 7)
    (h : ∀ b w tail trigger : Bool, (trigger = true → (g : ℕ) = 4) →
      P (positions b w tail trigger)) :
    P (Q6serGen.qgeom g) := by
  fin_cases g
  · have e := Tile.Construction.Passes.Lift.SemanticGeometry.ordinary_geometry false false
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    change P (Q6serGen.qgeom 0)
    rw [← e]
    exact h _ _ _ _ (fun ht => nomatch ht)
  · have e := Tile.Construction.Passes.Lift.SemanticGeometry.ordinary_geometry true true
    simp only [↓reduceIte] at e
    change P (Q6serGen.qgeom 1)
    rw [← e]
    exact h _ _ _ _ (fun ht => nomatch ht)
  · have e := Tile.Construction.Passes.Lift.SemanticGeometry.ordinary_geometry true false
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    change P (Q6serGen.qgeom 2)
    rw [← e]
    exact h _ _ _ _ (fun ht => nomatch ht)
  · have e := Tile.Construction.Passes.Lift.SemanticGeometry.ordinary_geometry false true
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    change P (Q6serGen.qgeom 3)
    rw [← e]
    exact h _ _ _ _ (fun ht => nomatch ht)
  · change P (Q6serGen.qgeom 4)
    rw [← Tile.Construction.Passes.Lift.SemanticGeometry.trigger_geometry]
    exact h _ _ _ _ (fun _ => Eq.refl 4)
  · have e := Tile.Construction.Passes.Lift.SemanticGeometry.tail_geometry false
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    change P (Q6serGen.qgeom 5)
    rw [← e]
    exact h _ _ _ _ (fun ht => nomatch ht)
  · have e := Tile.Construction.Passes.Lift.SemanticGeometry.tail_geometry true
    simp only [↓reduceIte] at e
    change P (Q6serGen.qgeom 6)
    rw [← e]
    exact h _ _ _ _ (fun ht => nomatch ht)

/-- A Boolean property of every cell of a station path, link by link. -/
theorem positions_all (P : Position 3 → Bool) (b w tail trigger : Bool)
    (hr : (([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] : List Role).map
      (readerPos b)).all P = true)
    (hs : (store b w).all P = true)
    (hd : tail = true → (double w).all P = true)
    (hret : (returning w).all P = true)
    (hlo : P (Tile.Construction.Prefix.StationShift.northShift
        (Tile.Construction.Prefix.Store.sourceStoreY w)
      (pos 7 1 0)) = true)
    (hm : tail = true → marker.all P = true)
    (hbw : trigger = true → backwrite.all P = true)
    (hg : guide.all P = true)
    (hf : P (pos 31 1 0) = true) :
    (positions b w tail trigger).all P = true := by
  unfold positions
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hr, hs⟩, ?_⟩, hret⟩, hlo⟩, ?_⟩, ?_⟩, hg⟩, hf⟩
  · cases tail
    · simp only [Bool.false_eq_true, ↓reduceIte, List.all_nil]
    · simpa only [↓reduceIte] using hd (Eq.refl true)
  · cases tail
    · simp only [Bool.false_eq_true, ↓reduceIte, List.all_nil]
    · simpa only [↓reduceIte] using hm (Eq.refl true)
  · cases trigger
    · simp only [Bool.false_eq_true, ↓reduceIte, List.all_nil]
    · simpa only [↓reduceIte] using hbw (Eq.refl true)

/-- The guide passes through `(31, 8, 6)`, its forty-first cell after LO. -/
theorem guide_cell_mem (b w tail trigger : Bool) : pos 31 8 6 ∈ positions b w tail trigger := by
  have h40 : Tile.Construction.Prefix.Guide.thisPoint (40 : Fin 63) = (31, 8, 6) := by decide
  have hg : pos 31 8 6 ∈ guide :=
    List.mem_map.mpr ⟨40, List.mem_finRange _, by simp only [h40]⟩
  simp only [positions, List.mem_append, hg, or_true, true_or]

/-- The marker of a tail station passes through `(-3, 18, -16)`, its forty-third cell. -/
theorem marker_cell_mem (b w trigger : Bool) : pos (-3) 18 (-16) ∈ positions b w true trigger := by
  have h42 : Tile.Construction.Prefix.Tail.markerPoint (42 : Fin 90) = (-3, 18, -16) := by decide
  have hm : pos (-3) 18 (-16) ∈ marker :=
    List.mem_map.mpr ⟨42, List.mem_finRange _, by simp only [h42]⟩
  simp only [positions, ↓reduceIte, List.mem_append, hm, or_true, true_or]

/-- The BACKWRITE link is its source path, read in order. -/
theorem backwrite_eq_map :
    backwrite = Tile.Construction.Prefix.Backwrite.backwritePoints.map fun q =>
        pos q.1 q.2.1 q.2.2 := by
  apply List.ext_getElem
  · simp [backwrite, Tile.Construction.Prefix.Backwrite.backwrite_length]
  · intro i h1 h2
    simp [backwrite, Tile.Construction.Prefix.Backwrite.backwritePoint]

/-- Every BACKWRITE cell is a cell of its source path. -/
theorem mem_backwrite {q : Position 3} (hq : q ∈ backwrite) :
    ∃ p ∈ Tile.Construction.Prefix.Backwrite.backwritePoints, q = pos p.1 p.2.1 p.2.2 := by
  rw [backwrite_eq_map] at hq
  obtain ⟨p, hp, he⟩ := List.mem_map.mp hq
  exact ⟨p, hp, he.symm⟩

/-- A cell of the BACKWRITE source path is a cell of the trigger station path. -/
theorem backwrite_index_mem (b w tail : Bool) (k : Nat) {x y z : ℤ}
    (h : Tile.Construction.Prefix.Backwrite.backwritePoints[k]? = some (x, y, z)) :
    pos x y z ∈ positions b w tail true := by
  have hp : ((x, y, z) : ℤ × ℤ × ℤ) ∈ Tile.Construction.Prefix.Backwrite.backwritePoints :=
    List.mem_iff_getElem?.mpr ⟨k, h⟩
  have hm : pos x y z ∈ backwrite := by
    rw [backwrite_eq_map]
    exact List.mem_map.mpr ⟨_, hp, Eq.refl _⟩
  simp only [positions, ↓reduceIte, List.mem_append, hm, or_true, true_or]

end Tile.Construction.Prefix.StationGeometryCells

#print axioms Tile.Construction.Prefix.StationGeometryCells.qgeom_cases
#print axioms Tile.Construction.Prefix.StationGeometryCells.positions_all
#print axioms Tile.Construction.Prefix.StationGeometryCells.guide_cell_mem
#print axioms Tile.Construction.Prefix.StationGeometryCells.marker_cell_mem
#print axioms Tile.Construction.Prefix.StationGeometryCells.backwrite_index_mem
