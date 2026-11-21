/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Cbp.Level
public import Tile.Geometry.SegmentCorners

@[expose] public section

/-!
# Slot positions of the SELECT station shapes, from their corners

The slot positions of the four station shapes of the BF tables are the polylines through the
station corners of `Tile.Construction.Passes.Cbp.Level.Boxes` (`slotPts_polyline`: the even shapes are those of
`BF.data`; the odd shapes after the elbow are those of `BF0o.data.elbow`).  This module reads
their position facts off those corners, with no slot enumerated:

* `even_points`, `odd_elbow_points`: the slot points as polylines;
* `raw_coords`, `elbow_y`: the raw odd shape (`SA, SA2, SB`) against its elbowed form
  (`SA, SA + z, SB`): `SA2 = (SB.x, SA.y, SA.z)`, and every elbowed `y` is a raw `y`;
* `even_slot_box`, `odd_slot_box`: every slot lies in `[-1, 31] × [-1, 19] × [0, 7]` (even) or
  `[-1, 31] × [-1, 20] × [0, 7]` (odd, before the elbow);
* `even_ym1`, `odd_ym1`: a shape reading `0` has a slot at `y = -1`;
* `even_west`, `even_off`: the only even slot at `x = -1` is `(-1, 1, 1)`, and no even slot is
  at `(31, 1, 1)` or `(31, 2, 0)`;
* `even_pos_nodup`, `even_length`: the even slot positions are distinct, `128` of them when
  reading `0` and `124` when reading `1`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.SlotGeometry

open Tile.Geometry Tile.Construction.Select.Select
open Tile.Construction.Passes.Cbp.Level (toPt slotPts)
open Tile.Construction.Passes.Cbp.Level.Boxes
  (stationCorners readerCorners storeCorners guideCorners slotPts_polyline nodup_S)
open Tile.Construction.Passes.Cbp.Elbow (elbowSlots storeMatch saKind elbowKind sbKind)
open Tile.Geometry.Segments (polyline pieceBoxes InReg covers_polyline PointOff)

/-! ## 1. The slot points as polylines -/

/-- **The even station slots are the polyline through the even station corners.** -/
theorem even_points (b bp : Bool) :
    (BF.data.slots b bp).map (fun s => toPt s.1) = polyline (stationCorners false b bp) :=
  slotPts_polyline false b bp

/-- **The odd station slots after the elbow are the polyline through the odd corners.** -/
theorem odd_elbow_points (b bp : Bool) :
    (elbowSlots (BF0o.data.slots b bp)).map (fun s => toPt s.1) =
      polyline (stationCorners true b bp) :=
  slotPts_polyline true b bp

theorem toPt_pos (x y z : ℤ) : toPt (pos x y z) = (x, y, z) := by
  simp [toPt, pos]

theorem toPt_inj {p q : Position 3} (h : toPt p = toPt q) : p = q := by
  simp only [toPt, Prod.mk.injEq] at h
  funext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem mem_points {l : List Slot} {cs : List Segments.Pt}
    (hl : l.map (fun s => toPt s.1) = polyline cs) {x : Slot} (hx : x ∈ l) :
    toPt x.1 ∈ polyline cs := by
  rw [← hl]
  exact List.mem_map_of_mem hx

/-! ## 2. The raw odd shapes against the elbowed ones -/

theorem storeMatch_pos {a b c : Slot} (h : storeMatch a b c = true) :
    b.1 = a.1 + pos (-1) 0 0 ∧ c.1 = a.1 + pos (-1) 0 1 := by
  unfold storeMatch at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1.1.1.1, of_decide_eq_true h.1.1.1.1.1.1.2⟩

theorem elbowSlots_match {a b c : Slot} {rest : List Slot} (h : storeMatch a b c = true) :
    elbowSlots (a :: b :: c :: rest) =
      (a.1, saKind a.2.1, a.2.2) :: (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
        (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := by
  rw [elbowSlots, if_pos h]

theorem elbowSlots_skip {a b c : Slot} {rest : List Slot} (h : ¬ storeMatch a b c = true) :
    elbowSlots (a :: b :: c :: rest) = a :: elbowSlots (b :: c :: rest) := by
  rw [elbowSlots, if_neg h]

/-- **Every raw slot takes its `x` from one elbowed slot and its `y`, `z` from another.**  The
first store triple `SA, SA2, SB` (`SA2 = SA - x`, `SB = SA - x + z`) becomes `SA, SA + z, SB`;
so `SA2 = (SB.x, SA.y, SA.z)`, and every other slot is kept. -/
theorem raw_coords : ∀ (l : List Slot) (x : Slot), x ∈ l →
    ∃ a ∈ elbowSlots l, ∃ c ∈ elbowSlots l, x.1 0 = c.1 0 ∧ x.1 1 = a.1 1 ∧ x.1 2 = a.1 2
  | [], x, hx => absurd hx List.not_mem_nil
  | [_], x, hx => ⟨x, hx, x, hx, rfl, rfl, rfl⟩
  | [_, _], x, hx => ⟨x, hx, x, hx, rfl, rfl, rfl⟩
  | a :: b :: c :: rest, x, hx => by
      by_cases h : storeMatch a b c = true
      · obtain ⟨hb, hc⟩ := storeMatch_pos h
        rw [elbowSlots_match h]
        have ha' : (a.1, saKind a.2.1, a.2.2) ∈ (a.1, saKind a.2.1, a.2.2) ::
            (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
              (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := List.mem_cons_self
        have hc' : (c.1, sbKind b.2.1 c.2.1, c.2.2) ∈ (a.1, saKind a.2.1, a.2.2) ::
            (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
              (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := by simp
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, ha', _, ha', rfl, rfl, rfl⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨_, ha', _, hc', ?_, ?_, ?_⟩
          · simp [hb, hc, pos]
          · simp [hb, pos]
          · simp [hb, pos]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, hc', _, hc', rfl, rfl, rfl⟩
        · exact ⟨x, by simp [hx], x, by simp [hx], rfl, rfl, rfl⟩
      · rw [elbowSlots_skip h]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, List.mem_cons_self, _, List.mem_cons_self, rfl, rfl, rfl⟩
        · obtain ⟨a', ha', c', hc', h0, h1, h2⟩ := raw_coords (b :: c :: rest) x hx
          exact ⟨a', List.mem_cons_of_mem _ ha', c', List.mem_cons_of_mem _ hc', h0, h1, h2⟩

/-- **Every elbowed slot has the `y` of a raw slot** (the elbow cell `SA + z` that of `SA`). -/
theorem elbow_y : ∀ (l : List Slot) (p : Slot), p ∈ elbowSlots l → ∃ q ∈ l, q.1 1 = p.1 1
  | [], p, hp => absurd hp List.not_mem_nil
  | [_], p, hp => ⟨p, hp, rfl⟩
  | [_, _], p, hp => ⟨p, hp, rfl⟩
  | a :: b :: c :: rest, p, hp => by
      by_cases h : storeMatch a b c = true
      · rw [elbowSlots_match h] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨a, List.mem_cons_self, rfl⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · refine ⟨a, List.mem_cons_self, ?_⟩
          simp [Pi.add_apply, pos]
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨c, by simp, rfl⟩
        · exact ⟨p, by simp [hp], rfl⟩
      · rw [elbowSlots_skip h] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · obtain ⟨q, hq, hy⟩ := elbow_y (b :: c :: rest) p hp
          exact ⟨q, List.mem_cons_of_mem _ hq, hy⟩

/-! ## 3. Boxes -/

/-- The even station corners lie in `[-1, 31] × [-1, 19] × [0, 7]`. -/
theorem even_corners (b bp : Bool) :
    ∀ c ∈ stationCorners false b bp, InReg (-1) 31 (-1) 19 0 7 c := by
  cases b <;> cases bp <;> simp [stationCorners, readerCorners, storeCorners, guideCorners, InReg]

/-- The odd station corners lie in `[-1, 31] × [-1, 20] × [0, 7]`. -/
theorem odd_corners (b bp : Bool) :
    ∀ c ∈ stationCorners true b bp, InReg (-1) 31 (-1) 20 0 7 c := by
  cases b <;> cases bp <;> simp [stationCorners, readerCorners, storeCorners, guideCorners, InReg]

/-- **Every even slot lies in `[-1, 31] × [-1, 19] × [0, 7]`.** -/
theorem even_slot_box (b bp : Bool) (x : Slot) (hx : x ∈ BF.data.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 19 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 :=
  SegmentCorners.polyline_inReg (even_corners b bp) _ (mem_points (even_points b bp) hx)

/-- **Every raw odd slot lies in `[-1, 31] × [-1, 20] × [0, 7]`.** -/
theorem odd_slot_box (b bp : Bool) (x : Slot) (hx : x ∈ BF0o.data.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  obtain ⟨a, ha, c, hc, h0, h1, h2⟩ := raw_coords _ x hx
  have hA := SegmentCorners.polyline_inReg (odd_corners b bp) _
    (mem_points (odd_elbow_points b bp) ha)
  have hC := SegmentCorners.polyline_inReg (odd_corners b bp) _
    (mem_points (odd_elbow_points b bp) hc)
  simp only [InReg, toPt] at hA hC
  omega

/-! ## 4. The `y = -1` slot of a shape reading `0` -/

theorem even_ym1_point (bp : Bool) :
    ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∈ polyline (stationCorners false false bp) := by
  cases bp <;> decide +kernel

theorem odd_ym1_point (bp : Bool) :
    ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∈ polyline (stationCorners true false bp) := by
  cases bp <;> decide +kernel

/-- **An even shape reading `0` has a slot at `y = -1`.** -/
theorem even_ym1 (bp : Bool) : ∃ x ∈ BF.data.slots false bp, x.1 1 = -1 := by
  have h := even_ym1_point bp
  rw [← even_points] at h
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp h
  refine ⟨x, hx, ?_⟩
  have := congrArg (fun q : Segments.Pt => q.2.1) hxe
  simpa [toPt] using this

/-- **A raw odd shape reading `0` has a slot at `y = -1`.** -/
theorem odd_ym1 (bp : Bool) : ∃ x ∈ BF0o.data.slots false bp, x.1 1 = -1 := by
  have h := odd_ym1_point bp
  rw [← odd_elbow_points] at h
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h
  obtain ⟨q, hq, hy⟩ := elbow_y _ p hp
  refine ⟨q, hq, ?_⟩
  have := congrArg (fun r : Segments.Pt => r.2.1) hpe
  simp only [toPt] at this
  omega

/-! ## 5. The west column and two absent cells of the even shapes -/

/-- Every segment box of an even station either is the launch corner `(-1, 1, 1)` alone or
lies at `x ≥ 0`. -/
theorem even_west_boxes (b bp : Bool) :
    ∀ bx ∈ pieceBoxes (stationCorners false b bp),
      bx = (((-1 : ℤ), (1 : ℤ), (1 : ℤ)), ((-1 : ℤ), (1 : ℤ), (1 : ℤ))) ∨
        0 ≤ min bx.1.1 bx.2.1 := by
  cases b <;> cases bp <;> decide +kernel

theorem even_off_boxes (b bp : Bool) :
    PointOff (31, 1, 1) (pieceBoxes (stationCorners false b bp)) ∧
      PointOff (31, 2, 0) (pieceBoxes (stationCorners false b bp)) := by
  cases b <;> cases bp <;> decide +kernel

/-- **The only even slot at `x = -1` is the launch slot `(-1, 1, 1)`.** -/
theorem even_west (b bp : Bool) (x : Slot) (hx : x ∈ BF.data.slots b bp) :
    x.1 0 ≠ -1 ∨ x.1 = pos (-1) 1 1 := by
  obtain ⟨bx, hbx, hin⟩ := covers_polyline _ _ (mem_points (even_points b bp) hx)
  rcases even_west_boxes b bp bx hbx with rfl | hmin
  · right
    apply toPt_inj
    rw [toPt_pos]
    unfold Segments.InBox at hin
    simp only [min_self, max_self, toPt] at hin
    simp only [toPt, Prod.mk.injEq]
    omega
  · left
    unfold Segments.InBox at hin
    have h1 := hin.1
    simp only [toPt] at h1
    omega

/-- **No even slot is at `(31, 1, 1)` or `(31, 2, 0)`.** -/
theorem even_off (b bp : Bool) (x : Slot) (hx : x ∈ BF.data.slots b bp) :
    x.1 ≠ pos 31 1 1 ∧ x.1 ≠ pos 31 2 0 := by
  have hm := mem_points (even_points b bp) hx
  obtain ⟨h1, h2⟩ := even_off_boxes b bp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, toPt_pos] at hm
    exact Segments.notMem_of_covers (covers_polyline _) h1 hm
  · rw [h, toPt_pos] at hm
    exact Segments.notMem_of_covers (covers_polyline _) h2 hm

/-! ## 6. Distinct positions and the number of slots -/

/-- **The even slot positions are distinct** (`Tile.Construction.Passes.Cbp.Level.Boxes.nodup_S`). -/
theorem even_pos_nodup (b bp : Bool) : ((BF.data.slots b bp).map Prod.fst).Nodup := by
  have h : ((BF.data.slots b bp).map (fun s => toPt s.1)).Nodup := nodup_S false (b, bp, 0)
  have h' : (((BF.data.slots b bp).map Prod.fst).map toPt).Nodup := by
    rw [List.map_map]
    exact h
  exact h'.of_map toPt

theorem even_station_length (b bp : Bool) :
    (polyline (stationCorners false b bp)).length = if b then 124 else 128 := by
  cases b <;> cases bp <;> decide +kernel

/-- **An even shape has `128` slots reading `0`, `124` reading `1`.** -/
theorem even_length (b bp : Bool) : (BF.data.slots b bp).length = if b then 124 else 128 := by
  have h := congrArg List.length (even_points b bp)
  rw [List.length_map] at h
  rw [h]
  exact even_station_length b bp

end Tile.Construction.Select.SlotGeometry
