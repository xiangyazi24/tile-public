/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.Data
public import Tile.Construction.Prefix.Guide
public import Tile.Geometry.SegmentBoxes

@[expose] public section


/-!
# `sepX` from box covers of source paths

`sepX bad L1 L2` (`Tile.Construction.Chain.Data`) is the absence of the clash relation
`SegmentBoxes.colClashB bad` between the two lists (`sepX_eq_all`, by `rfl`).
So it follows from covers of both lists and a check on pairs of boxes
(`sepX_of_covers`).  The PROBE6 station geometries and the reset pieces are
Q6SER source polylines (`Tile.Construction.Prefix.Guide.polyline`), which is the library
`polyline` (`q6_polyline_eq`); their covers come from their corners
(`cover_q6polyline`), with no interpolated cell listed.

Also here: `sepX_of_split` (a check whose bad offsets are the union of two),
`sepX_of_false`, `cover_single`, `boxUnion` (a list of boxes without repeats,
so that one check serves several geometries sharing their fixed parts), and
`polyline_drop_unit` (dropping a unit first step of a polyline).
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.Checker.SegmentBoxes (Box Cover colClashB sepAllB colClashB_false_of_covers cornerBoxes
  cover_polyline segBox segBox_left)

/-- `sepX` is the absence of `colClashB`. -/
theorem sepX_eq_all (bad : ℤ → Bool) (L1 L2 : List Cell) :
    sepX bad L1 L2 = L1.all fun p => L2.all fun q => !colClashB bad p q := rfl

/-- **`sepX` from box covers.** -/
theorem sepX_of_covers {bad : ℤ → Bool} {L1 L2 : List Cell} {S T : List Box}
    (h1 : Cover L1 S) (h2 : Cover L2 T) (h : sepAllB bad S T = true) :
    sepX bad L1 L2 = true := by
  rw [sepX_eq_all]
  simp only [List.all_eq_true]
  intro p hp q hq
  rw [colClashB_false_of_covers h1 h2 h hp hq]
  rfl

/-- A check whose bad offsets are those of `bad1` or of `bad2`. -/
theorem sepX_of_split {bad bad1 bad2 : ℤ → Bool} {L1 L2 : List Cell}
    (hb : ∀ d, bad d = true → bad1 d = true ∨ bad2 d = true)
    (h1 : sepX bad1 L1 L2 = true) (h2 : sepX bad2 L1 L2 = true) : sepX bad L1 L2 = true := by
  rw [sepX_eq_all] at h1 h2 ⊢
  simp only [List.all_eq_true] at h1 h2 ⊢
  intro p hp q hq
  have e1 := h1 p hp q hq
  have e2 := h2 p hp q hq
  cases hc : colClashB bad p q
  · rfl
  · exfalso
    simp only [colClashB, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hy, hz⟩, hx⟩, hbad⟩ := hc
    rcases hb _ hbad with h | h
    · simp [colClashB, hy, hz, hx, h] at e1
    · simp [colClashB, hy, hz, hx, h] at e2

/-- A check with no bad offset. -/
theorem sepX_of_false {bad : ℤ → Bool} {L1 L2 : List Cell} (hb : ∀ d, bad d = false) :
    sepX bad L1 L2 = true := by
  rw [sepX_eq_all]
  simp only [List.all_eq_true]
  intro p _ q _
  simp [colClashB, hb]

/-- One cell, covered by its point box. -/
theorem cover_single (c : Cell) : Cover [c] [segBox c c] := by
  intro q hq
  rw [List.mem_singleton] at hq
  rw [hq]
  exact ⟨segBox c c, List.mem_singleton.mpr rfl, segBox_left c c⟩

/-! ## Q6SER source polylines -/

/-- The Q6SER `axisSegment` is the library one (same body). -/
theorem q6_axisSegment_eq (a b : Cell) :
    Tile.Construction.Prefix.Guide.axisSegment a b = Tile.Checker.SegmentBoxes.axisSegment a b :=
        rfl

/-- The Q6SER `polyline` is the library one. -/
theorem q6_polyline_eq : ∀ xs : List Cell,
    Tile.Construction.Prefix.Guide.polyline xs = Tile.Checker.SegmentBoxes.polyline xs
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    rw [Tile.Geometry.Segments.polyline_cons_cons]
    simp only [Tile.Construction.Prefix.Guide.polyline]
    rw [q6_axisSegment_eq, q6_polyline_eq (b :: rest)]

/-- **A Q6SER polyline lies in the boxes of its corner segments.** -/
theorem cover_q6polyline (xs : List Cell) :
    Cover (Tile.Construction.Prefix.Guide.polyline xs) (cornerBoxes xs) := by
  rw [q6_polyline_eq]
  exact cover_polyline xs

/-- A polyline whose first step is a single cell, without its first corner, is the
polyline from its second corner. -/
theorem polyline_drop_unit {a b : Cell} {r : List Cell}
    (h : Tile.Construction.Prefix.Guide.axisSegment a b = [b]) :
    (Tile.Construction.Prefix.Guide.polyline (a :: b :: r)).drop 1 =
        Tile.Construction.Prefix.Guide.polyline (b :: r) := by
  show Tile.Construction.Prefix.Guide.axisSegment a b ++
      (Tile.Construction.Prefix.Guide.polyline (b :: r)).drop 1 = _
  rw [h]
  cases r <;> rfl

/-! ## Boxes without repeats -/

/-- Add a box unless it is already present. -/
def addNewBox (acc : List Box) (B : Box) : List Box := if B ∈ acc then acc else B :: acc

/-- The boxes of `L`, each once. -/
def boxUnion (L : List Box) : List Box := L.foldl addNewBox []

theorem mem_foldl_addNewBox : ∀ (L acc : List Box) (B : Box), B ∈ acc ∨ B ∈ L →
    B ∈ L.foldl addNewBox acc
  | [], acc, B, h => by
    rcases h with h | h
    · exact h
    · simp at h
  | C :: L, acc, B, h => by
    rw [List.foldl_cons]
    apply mem_foldl_addNewBox L
    rcases h with h | h
    · left
      unfold addNewBox
      split
      · exact h
      · exact List.mem_cons.mpr (Or.inr h)
    · rcases List.mem_cons.mp h with h | h
      · left
        rw [← h]
        unfold addNewBox
        split
        · assumption
        · exact List.mem_cons.mpr (Or.inl rfl)
      · exact Or.inr h

theorem mem_boxUnion {L : List Box} {B : Box} (h : B ∈ L) : B ∈ boxUnion L :=
  mem_foldl_addNewBox L [] B (Or.inr h)

end Tile.Construction.Chain.Chain

#print axioms Tile.Construction.Chain.Chain.sepX_of_covers
#print axioms Tile.Construction.Chain.Chain.cover_q6polyline
