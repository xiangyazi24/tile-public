/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Geometry.Segments

@[expose] public section

/-!
# Corners and regions of a polyline

Generic facts about `Tile.Geometry.Segments.polyline`, read off its corner list:

* `corner_mem_polyline`: when consecutive corners are aligned (they differ in at most one
  coordinate), every corner is a cell of the polyline;
* `polyline_inReg`: when every corner lies in a region `[x0, x1] × [y0, y1] × [z0, z1]`, every
  cell does (a half-open segment stays in the closed box of its endpoints);
* `polyline_pairsIn`: when each two consecutive corners lie together in one of several regions,
  every cell lies in one of them.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Geometry.SegmentCorners

open Tile.Geometry.Segments (Pt axisSegment polyFrom polyline InReg)

/-- Two corners differ in at most one coordinate. -/
def CornerAligned (a b : Pt) : Prop :=
  (a.1 = b.1 ∧ a.2.1 = b.2.1) ∨ (a.1 = b.1 ∧ a.2.2 = b.2.2) ∨ (a.2.1 = b.2.1 ∧ a.2.2 = b.2.2)

/-- Consecutive corners of a corner list are aligned. -/
def CornersAligned : List Pt → Prop
  | a :: b :: rest => CornerAligned a b ∧ CornersAligned (b :: rest)
  | _ => True

private theorem axis_indexed_last (f : ℕ → Pt) (n : ℕ) :
    (f 0 :: (List.range n).map (fun i => f (i + 1))).getLast? = some (f n) := by
  have h : f 0 :: (List.range n).map (fun i => f (i + 1)) = (List.range (n + 1)).map f := by
    simp [List.range_succ_eq_map, List.map_map, Function.comp_def]
  rw [h]
  simp [List.getLast?_map, List.getLast?_range]

private theorem axis_step_endpoint (a b : ℤ) :
    a + (if 0 < b - a then 1 else -1) * ((b - a).natAbs : ℤ) = b := by
  by_cases hp : 0 < b - a
  · rw [if_pos hp, one_mul, Int.natAbs_of_nonneg (by omega)]
    omega
  · rw [if_neg hp, neg_one_mul, ← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
    omega

/-- **An axis segment between aligned corners ends at the second corner.** -/
theorem axisSegment_last (a b : Pt) (ha : CornerAligned a b) :
    (a :: axisSegment a b).getLast? = some b := by
  simp only [axisSegment, bne_iff_ne]
  split
  next hx =>
    have hy : a.2.1 = b.2.1 := by unfold CornerAligned at ha; omega
    have hz : a.2.2 = b.2.2 := by unfold CornerAligned at ha; omega
    have h := axis_indexed_last
      (fun i => (a.1 + (if 0 < b.1 - a.1 then 1 else -1) * (i : ℤ), a.2.1, a.2.2))
      (b.1 - a.1).natAbs
    simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
    rw [axis_step_endpoint] at h
    have hrest : a.2 = b.2 := Prod.ext hy hz
    simpa only [hrest, Prod.eta] using h
  next hx =>
    split
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hz : a.2.2 = b.2.2 := by unfold CornerAligned at ha; omega
      have h := axis_indexed_last
        (fun i => (a.1, a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1) * (i : ℤ), a.2.2))
        (b.2.1 - a.2.1).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [axis_step_endpoint] at h
      simpa only [hx0, hz, Prod.eta] using h
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hy0 : a.2.1 = b.2.1 := by omega
      have h := axis_indexed_last
        (fun i => (a.1, a.2.1, a.2.2 + (if 0 < b.2.2 - a.2.2 then 1 else -1) * (i : ℤ)))
        (b.2.2 - a.2.2).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [axis_step_endpoint] at h
      simpa only [hx0, hy0, Prod.eta] using h

/-- **Every corner of an aligned corner list is a cell of its polyline.** -/
theorem corner_mem_polyline : ∀ xs : List Pt, CornersAligned xs →
    ∀ c ∈ xs, c ∈ polyline xs
  | [], _, c, hc => by simp at hc
  | [a], _, c, hc => by
    change c ∈ [a]
    exact hc
  | a :: b :: rest, h, c, hc => by
    obtain ⟨hab, hr⟩ := h
    have hb : b ∈ a :: axisSegment a b := List.mem_of_getLast? (axisSegment_last a b hab)
    have hpl : polyline (b :: rest) = b :: (polyline (b :: rest)).drop 1 := by
      cases rest <;> rfl
    rw [Segments.polyline_cons_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact List.mem_append_left _ List.mem_cons_self
    · have ih := corner_mem_polyline (b :: rest) hr c hc
      rw [hpl] at ih
      rcases List.mem_cons.mp ih with rfl | ih
      · exact List.mem_append_left _ hb
      · exact List.mem_append_right _ ih

/-- A cell of a half-open segment between two points of a region lies in the region. -/
theorem axisSegment_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {a b q : Pt}
    (ha : InReg x0 x1 y0 y1 z0 z1 a) (hb : InReg x0 x1 y0 y1 z0 z1 b)
    (hq : q ∈ axisSegment a b) : InReg x0 x1 y0 y1 z0 z1 q := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Segments.axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨le_trans (le_min a1 b1) h1, le_trans h2 (max_le a2 b2),
    le_trans (le_min a3 b3) h3, le_trans h4 (max_le a4 b4),
    le_trans (le_min a5 b5) h5, le_trans h6 (max_le a6 b6)⟩

theorem polyFrom_inReg {x0 x1 y0 y1 z0 z1 : ℤ} :
    ∀ (a : Pt) (cs : List Pt), InReg x0 x1 y0 y1 z0 z1 a →
      (∀ c ∈ cs, InReg x0 x1 y0 y1 z0 z1 c) → ∀ q ∈ polyFrom a cs, InReg x0 x1 y0 y1 z0 z1 q
  | _, [], _, _, q, hq => by simp [polyFrom] at hq
  | a, c :: rest, ha, hcs, q, hq => by
    have hc := hcs c List.mem_cons_self
    simp only [polyFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · exact axisSegment_inReg ha hc hq
    · exact polyFrom_inReg c rest hc (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) q hq

/-- **A polyline lies in every region that holds its corners.** -/
theorem polyline_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {xs : List Pt}
    (h : ∀ c ∈ xs, InReg x0 x1 y0 y1 z0 z1 c) :
    ∀ q ∈ polyline xs, InReg x0 x1 y0 y1 z0 z1 q := by
  intro q hq
  cases xs with
  | nil => simp [polyline] at hq
  | cons a rest =>
    simp only [polyline, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact h q List.mem_cons_self
    · exact polyFrom_inReg a rest (h a List.mem_cons_self)
        (fun d hd => h d (List.mem_cons_of_mem _ hd)) q hq

/-! ## Regions read off consecutive corners -/

/-- Bounds `(x0, x1, y0, y1, z0, z1)` of a region `[x0, x1] × [y0, y1] × [z0, z1]`. -/
abbrev Bounds := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

/-- `q` lies in the region with bounds `r`. -/
def InBounds (r : Bounds) (q : Pt) : Prop :=
  InReg r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2 q

/-- The corners lie in the regions `rs` by consecutive pairs: each two consecutive corners lie
together in one of the regions (a single corner lies in one of them). -/
def PairsIn (rs : List Bounds) : List Pt → Prop
  | [] => True
  | [a] => ∃ r ∈ rs, InBounds r a
  | a :: b :: rest => (∃ r ∈ rs, InBounds r a ∧ InBounds r b) ∧ PairsIn rs (b :: rest)

theorem axisSegment_inBounds {r : Bounds} {a b q : Pt} (ha : InBounds r a) (hb : InBounds r b)
    (hq : q ∈ axisSegment a b) : InBounds r q := by
  unfold InBounds at ha hb ⊢
  exact axisSegment_inReg ha hb hq

theorem polyFrom_pairsIn {rs : List Bounds} : ∀ (a : Pt) (cs : List Pt), PairsIn rs (a :: cs) →
    ∀ q ∈ polyFrom a cs, ∃ r ∈ rs, InBounds r q
  | _, [], _, q, hq => by simp [polyFrom] at hq
  | a, c :: rest, h, q, hq => by
    simp only [PairsIn] at h
    obtain ⟨⟨r, hr, ha, hc⟩, hrest⟩ := h
    simp only [polyFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · exact ⟨r, hr, axisSegment_inBounds ha hc hq⟩
    · exact polyFrom_pairsIn c rest hrest q hq

/-- **A polyline lies in the union of regions that hold its consecutive corner pairs**: every
segment stays in the closed box of its two ends, hence in a region holding both. -/
theorem polyline_pairsIn {rs : List Bounds} :
    ∀ xs : List Pt, PairsIn rs xs → ∀ q ∈ polyline xs, ∃ r ∈ rs, InBounds r q
  | [], _, q, hq => by simp [polyline] at hq
  | [a], h, q, hq => by
    simp only [polyline, polyFrom, List.mem_singleton] at hq
    subst hq
    simp only [PairsIn] at h
    exact h
  | a :: b :: rest, h, q, hq => by
    simp only [polyline, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simp only [PairsIn] at h
      obtain ⟨⟨r, hr, ha, -⟩, -⟩ := h
      exact ⟨r, hr, ha⟩
    · exact polyFrom_pairsIn a (b :: rest) h q hq

end Tile.Geometry.SegmentCorners
