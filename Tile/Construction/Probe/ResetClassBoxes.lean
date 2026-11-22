/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.RowChainData

@[expose] public section


/-!
# Boxes of the PROBE reset classes

The five reset classes of a PROBE row (tail, first column, middle column, head, and the next
row's LU cell `(-1, 18, 1)`) are covered by the corner boxes of their source paths
(`Tile.Construction.Probe.ResetBoxes`); the eight station geometries are covered by `probeBoxes`
(`Tile.Construction.Probe.RowReset.pgCells_covers`). This module states the separation and height
facts of the row/reset history on those boxes:

* `probe_class_boxes`: a station box misses every box of a reset class one generation up, at the
  column offsets the schedule admits;
* `class_class_boxes`: the same for a reset-write class against a reset class one generation up;
* `probeBoxes_y`, `classBoxes_y`: every box lies in the height band `-1 ≤ y ≤ 25`.

`up_covers` and `all_y_of_cover` carry these box facts to the cells of a covered list.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.ResetClassBoxes

open Tile.Construction.Chain.Chain
open Tile.Construction.Probe.RowReset (probeBoxes)
open Tile.Construction.Probe.ResetBoxes (tailBoxes colBoxes headBoxes)
open Tile.Construction.Probe.RowChain (upCell upBoxes)
open Tile.Checker.SegmentBoxes (Box Cover sepAllB shift segBox inBoxB inBoxB_iff)

/-- The boxes of reset class `k`: tail, first column, middle column, head, and the next row's
LU cell `(-1, 18, 1)`. -/
def classBoxes : ℕ → List Box
  | 0 => tailBoxes
  | 1 => colBoxes true
  | 2 => colBoxes false
  | 3 => headBoxes
  | 4 => [segBox (-1, 18, 1) (-1, 18, 1)]
  | _ => []

/-- A covered list moved one generation up is covered by the boxes moved one generation up. -/
theorem up_covers {L : List Cell} {S : List Box} (h : Cover L S) :
    Cover (L.map upCell) (upBoxes S) := by
  have e : L.map upCell = L.map fun c => shift c (0, 17, 0) :=
    List.map_congr_left fun c _ => by
      change (c.1, c.2.1 + 17, c.2.2) = (c.1 + 0, c.2.1 + 17, c.2.2 + 0)
      rw [Int.add_zero, Int.add_zero]
  rw [e]
  exact h.map_shift _

/-- A box whose height range lies in `[-1, 25]`. -/
def yBox (b : Box) : Bool := decide ((-1 : ℤ) ≤ b.1.2.1 ∧ b.2.2.1 ≤ 25)

/-- A cell of a box in the height band is in the band. -/
theorem y_of_yBox {b : Box} {c : Cell} (hb : yBox b = true) (hc : inBoxB b c = true) :
    (-1 : ℤ) ≤ c.2.1 ∧ c.2.1 ≤ 25 := by
  simp only [yBox, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨_, _⟩, h3⟩, h4⟩, _⟩, _⟩ := (inBoxB_iff b c).1 hc
  exact ⟨le_trans hb.1 h3, le_trans h4 hb.2⟩

/-- Every cell of a list covered by boxes in the height band is in the band. -/
theorem all_y_of_cover {L : List Cell} {S : List Box} (h : Cover L S)
    (hS : S.all yBox = true) :
    L.all (fun c => decide ((-1 : ℤ) ≤ c.2.1 ∧ c.2.1 ≤ 25)) = true := by
  rw [List.all_eq_true] at hS ⊢
  intro c hc
  obtain ⟨b, hb, hin⟩ := h c hc
  exact decide_eq_true (y_of_yBox (hS b hb) hin)

/-- The station boxes lie in the height band. -/
theorem probeBoxes_y : probeBoxes.all yBox = true := by
  decide +kernel

/-- The reset class boxes lie in the height band. -/
theorem classBoxes_y : ∀ k : Fin 5, (classBoxes k).all yBox = true := by
  decide +kernel

/-- **Station boxes against the next generation's reset classes.** At the admitted column
offsets (the tail east of every station, the head and LU cell west of it) every station box
misses every box of reset class `k` moved one generation up. -/
theorem probe_class_boxes : ∀ k : Fin 5,
    sepAllB (fun d => if (k : ℕ) = 0 then decide (0 ≤ d)
        else if (k : ℕ) = 3 ∨ (k : ℕ) = 4 then decide (d ≤ 0) else true)
      probeBoxes (upBoxes (classBoxes k)) = true := by
  decide +kernel

/-- **Reset-write boxes against the next generation's reset classes.** A middle column never
shares the next tail's column and no column lies west of the head; at all other offsets every
box of write class `k` misses every box of class `k'` moved one generation up. -/
theorem class_class_boxes : ∀ (k : Fin 4) (k' : Fin 5),
    sepAllB (fun d => if (k : ℕ) = 2 ∧ (k' : ℕ) = 0 then decide (d ≠ 0)
        else if (k : ℕ) = 3 ∧ ((k' : ℕ) = 1 ∨ (k' : ℕ) = 2) then decide (0 ≤ d) else true)
      (classBoxes k) (upBoxes (classBoxes k')) = true := by
  decide +kernel

end Tile.Construction.Probe.ResetClassBoxes

#print axioms Tile.Construction.Probe.ResetClassBoxes.up_covers
#print axioms Tile.Construction.Probe.ResetClassBoxes.all_y_of_cover
#print axioms Tile.Construction.Probe.ResetClassBoxes.probeBoxes_y
#print axioms Tile.Construction.Probe.ResetClassBoxes.classBoxes_y
#print axioms Tile.Construction.Probe.ResetClassBoxes.probe_class_boxes
#print axioms Tile.Construction.Probe.ResetClassBoxes.class_class_boxes
