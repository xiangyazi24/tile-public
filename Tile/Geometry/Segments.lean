/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Tactic

@[expose] public section

/-!
# Half-open axis segments of integer lattice paths

A source path through waypoints is interpolated one half-open axis segment at a time:
`axisSegment a b` moves from `a` toward `b` along the first coordinate where they differ,
excluding `a` and including `b`.  This module holds the generic facts used to reason about such
paths through their waypoints instead of their cells:

* `axisSegment_nodup`: a segment repeats no cell;
* `axisSegment_inBox`, `axisSegment_inHalfBox`: its cells lie in the closed box of its endpoints,
  and in the box from its first step (`firstStep`) to its end;
* `axisSegment_ne_start`: it never contains its start;
* `axisSegment_disjoint`, `pairSegments_nodup`: segments whose half-open boxes are separated
  (`SegmentApart`) share no cell, and a pairwise separated list of segments has no repeated cell;
* `polyline` through a corner list and its segment boxes `pieceBoxes` (`covers_polyline`: every
  cell lies in one, read off the corners); from boxes: regions (`region_of_covers`), absent
  points (`notMem_of_covers`), shifted separation (`apart_of_covers`) and no repetition
  (`nodup_polyline`), each a finite test on the corners, with no cell of the polyline computed.

These were proved in `Tile.Construction.Prefix.PathGeometry` for the Q6SER paths; they are generic
and live here so that every path family (Q6SER, the TDN templates, …) uses the same statements.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Geometry.Segments

/-- An integer lattice point. -/
abbrev Pt := Int × Int × Int

/-- The half-open axis segment from `a` to `b`: the cells after `a` up to and including `b`,
along the first coordinate where they differ. -/
def axisSegment (a b : Pt) : List Pt :=
  let dx := b.1 - a.1
  let dy := b.2.1 - a.2.1
  let dz := b.2.2 - a.2.2
  if dx != 0 then
    (List.range dx.natAbs).map fun i =>
      (a.1 + (if 0 < dx then 1 else -1) * ((i + 1 : Nat) : Int), a.2.1, a.2.2)
  else if dy != 0 then
    (List.range dy.natAbs).map fun i =>
      (a.1, a.2.1 + (if 0 < dy then 1 else -1) * ((i + 1 : Nat) : Int), a.2.2)
  else
    (List.range dz.natAbs).map fun i =>
      (a.1, a.2.1, a.2.2 + (if 0 < dz then 1 else -1) * ((i + 1 : Nat) : Int))

private theorem signedStep_injective (a d : Int) :
    Function.Injective
      (fun i : Nat => a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int)) := by
  intro i j h
  by_cases hd : 0 < d <;> simp [hd] at h
  all_goals omega

/-- A unit interpolation step lies between the source coordinate and its target.
The strict lower index bound also rules out the starting coordinate. -/
private theorem signedStep_bounds (a d : Int) (i : Nat) (hi : i < d.natAbs) :
    min a (a + d) ≤ a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int) ∧
    a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int) ≤ max a (a + d) ∧
    a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int) ≠ a := by
  cases d with
  | ofNat n =>
      change i < n at hi
      have he : Int.ofNat n = (n : Int) := rfl
      rw [he]
      have hd : 0 < (n : Int) := by omega
      simp only [hd, ite_true, one_mul]
      constructor
      · exact le_trans (min_le_left _ _) (by omega)
      constructor
      · exact le_trans (by omega) (le_max_right _ _)
      · omega
  | negSucc n =>
      change i < n + 1 at hi
      have he : Int.negSucc n = -((n : Int) + 1) := rfl
      rw [he]
      have hd : ¬ 0 < -((n : Int) + 1) := by omega
      simp only [hd, ite_false, neg_one_mul]
      constructor
      · exact le_trans (min_le_right _ _) (by omega)
      constructor
      · exact le_trans (by omega) (le_max_left _ _)
      · omega

private theorem signedStep_halfBounds (a d : Int) (i : Nat) (hi : i < d.natAbs) :
    min (a + (if 0 < d then 1 else -1)) (a + d) ≤
      a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int) ∧
    a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int) ≤
      max (a + (if 0 < d then 1 else -1)) (a + d) ∧
    a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int) ≠ a := by
  cases d with
  | ofNat n =>
      change i < n at hi
      have he : Int.ofNat n = (n : Int) := rfl
      rw [he]
      have hd : 0 < (n : Int) := by omega
      simp only [hd, ite_true, one_mul]
      constructor
      · exact le_trans (min_le_left _ _) (by omega)
      constructor
      · exact le_trans (by omega) (le_max_right _ _)
      · omega
  | negSucc n =>
      change i < n + 1 at hi
      have he : Int.negSucc n = -((n : Int) + 1) := rfl
      rw [he]
      have hd : ¬ 0 < -((n : Int) + 1) := by omega
      simp only [hd, ite_false, neg_one_mul]
      constructor
      · exact le_trans (min_le_right _ _) (by omega)
      constructor
      · exact le_trans (by omega) (le_max_left _ _)
      · omega

/-- Every half-open source segment is injective as a list of cells. This is an
affine-coordinate argument and does not enumerate either endpoints or cells. -/
theorem axisSegment_nodup (a b : Pt) : (axisSegment a b).Nodup := by
  dsimp only [axisSegment]
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false]
    refine List.Nodup.map ?_ List.nodup_range
    intro i j h
    exact signedStep_injective a.1 (b.1 - a.1) (congrArg Prod.fst h)
  · simp only [hx, ite_false]
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective a.2.1 (b.2.1 - a.2.1)
        (congrArg (fun q : Pt => q.2.1) h)
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective a.2.2 (b.2.2 - a.2.2)
        (congrArg (fun q : Pt => q.2.2) h)

/-- The closed coordinate box spanned by two source waypoints. Source segments
use a half-open subset of this box; `axisSegment_ne_start` records that cut. -/
def InBox (a b q : Pt) : Prop :=
  min a.1 b.1 ≤ q.1 ∧ q.1 ≤ max a.1 b.1 ∧
  min a.2.1 b.2.1 ≤ q.2.1 ∧ q.2.1 ≤ max a.2.1 b.2.1 ∧
  min a.2.2 b.2.2 ≤ q.2.2 ∧ q.2.2 ≤ max a.2.2 b.2.2

instance (a b q : Pt) : Decidable (InBox a b q) := by
  unfold InBox
  infer_instance

/-- Source interpolation stays in the endpoint box, even before imposing the
axis-alignment invariant on the source waypoints. -/
theorem axisSegment_inBox (a b q : Pt) (hq : q ∈ axisSegment a b) : InBox a b q := by
  dsimp only [axisSegment] at hq
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    have h := signedStep_bounds a.1 (b.1 - a.1) i hi
    have hab : a.1 + (b.1 - a.1) = b.1 := by omega
    rw [hab] at h
    change InBox a b _
    exact ⟨h.1, h.2.1, min_le_left _ _, le_max_left _ _,
      min_le_left _ _, le_max_left _ _⟩
  · simp only [hx, ite_false] at hq
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.1 (b.2.1 - a.2.1) i hi
      have hab : a.2.1 + (b.2.1 - a.2.1) = b.2.1 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, h.1, h.2.1,
        min_le_left _ _, le_max_left _ _⟩
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.2 (b.2.2 - a.2.2) i hi
      have hab : a.2.2 + (b.2.2 - a.2.2) = b.2.2 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _,
        le_max_left _ _, h.1, h.2.1⟩

/-- The first integer step selected by the source interpolator. On nonempty
segments this is their first cell; it is used only to specify a tight range. -/
def firstStep (a b : Pt) : Pt :=
  if b.1 - a.1 != 0 then
    (a.1 + (if 0 < b.1 - a.1 then 1 else -1), a.2.1, a.2.2)
  else if b.2.1 - a.2.1 != 0 then
    (a.1, a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1), a.2.2)
  else
    (a.1, a.2.1, a.2.2 + (if 0 < b.2.2 - a.2.2 then 1 else -1))

/-- Every interpolated cell lies in the box from the first unit step to the
endpoint. These tighter boxes separate adjacent segments without cell expansion. -/
theorem axisSegment_inHalfBox (a b q : Pt) (hq : q ∈ axisSegment a b) :
    InBox (firstStep a b) b q := by
  dsimp only [axisSegment] at hq
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    have h := signedStep_halfBounds a.1 (b.1 - a.1) i hi
    have hab : a.1 + (b.1 - a.1) = b.1 := by omega
    rw [hab] at h
    dsimp only [firstStep]
    simp only [hx, ite_true, ite_false]
    exact ⟨h.1, h.2.1, min_le_left _ _, le_max_left _ _,
      min_le_left _ _, le_max_left _ _⟩
  · simp only [hx, ite_false] at hq
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_halfBounds a.2.1 (b.2.1 - a.2.1) i hi
      have hab : a.2.1 + (b.2.1 - a.2.1) = b.2.1 := by omega
      rw [hab] at h
      dsimp only [firstStep]
      simp only [hx, hy, ite_true, ite_false]
      exact ⟨min_le_left _ _, le_max_left _ _, h.1, h.2.1,
        min_le_left _ _, le_max_left _ _⟩
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_halfBounds a.2.2 (b.2.2 - a.2.2) i hi
      have hab : a.2.2 + (b.2.2 - a.2.2) = b.2.2 := by omega
      rw [hab] at h
      dsimp only [firstStep]
      simp only [hx, hy, ite_true, ite_false]
      exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _,
        le_max_left _ _, h.1, h.2.1⟩

/-- A half-open source segment never repeats its starting waypoint. This is
needed at adjacent segment cuts, where closed endpoint boxes can intersect. -/
theorem axisSegment_ne_start (a b q : Pt) (hq : q ∈ axisSegment a b) : q ≠ a := by
  dsimp only [axisSegment] at hq
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    intro heq
    exact (signedStep_bounds a.1 (b.1 - a.1) i hi).2.2 (congrArg Prod.fst heq)
  · simp only [hx, ite_false] at hq
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      intro heq
      exact (signedStep_bounds a.2.1 (b.2.1 - a.2.1) i hi).2.2
        (congrArg (fun q : Pt => q.2.1) heq)
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      intro heq
      exact (signedStep_bounds a.2.2 (b.2.2 - a.2.2) i hi).2.2
        (congrArg (fun q : Pt => q.2.2) heq)

/-! ## Segment separation -/

/-- Two closed integer boxes are separated along at least one coordinate.
This finite source-waypoint condition implies disjointness of all interpolated
cells, regardless of segment lengths. -/
def BoxesApart (a b c d : Pt) : Prop :=
  max a.1 b.1 < min c.1 d.1 ∨ max c.1 d.1 < min a.1 b.1 ∨
  max a.2.1 b.2.1 < min c.2.1 d.2.1 ∨ max c.2.1 d.2.1 < min a.2.1 b.2.1 ∨
  max a.2.2 b.2.2 < min c.2.2 d.2.2 ∨ max c.2.2 d.2.2 < min a.2.2 b.2.2

instance (a b c d : Pt) : Decidable (BoxesApart a b c d) := by
  unfold BoxesApart
  infer_instance

/-- The tight half-open cell boxes of two source segments are disjoint. -/
def SegmentApart (ab cd : Pt × Pt) : Prop :=
  BoxesApart (firstStep ab.1 ab.2) ab.2 (firstStep cd.1 cd.2) cd.2

instance (ab cd : Pt × Pt) : Decidable (SegmentApart ab cd) := by
  unfold SegmentApart
  infer_instance

/-- A separation of segment boxes excludes every shared source cell. -/
theorem axisSegment_disjoint (ab cd : Pt × Pt) (h : SegmentApart ab cd) :
    List.Disjoint (axisSegment ab.1 ab.2) (axisSegment cd.1 cd.2) := by
  apply List.disjoint_left.mpr
  intro q hq hr
  have hq := axisSegment_inHalfBox ab.1 ab.2 q hq
  have hr := axisSegment_inHalfBox cd.1 cd.2 q hr
  unfold InBox at hq hr
  unfold SegmentApart BoxesApart at h
  rcases h with h | h | h | h | h | h <;> omega

/-- Pairwise source-segment separation plus each segment's affine injectivity
proves that the full interpolated path has no repeated cell. -/
theorem pairSegments_nodup (segments : List (Pt × Pt))
    (h : segments.Pairwise SegmentApart) :
    (segments.flatMap (fun ab => axisSegment ab.1 ab.2)).Nodup := by
  rw [List.nodup_flatMap]
  exact ⟨fun ab _ => axisSegment_nodup ab.1 ab.2,
    h.imp (fun {ab cd} hab => axisSegment_disjoint ab cd hab)⟩

/-! ## Polylines through corner lists -/

/-- The cells after `a` of the polyline continuing through the corners `cs`: one half-open
segment per corner. -/
def polyFrom : Pt → List Pt → List Pt
  | _, [] => []
  | a, c :: rest => axisSegment a c ++ polyFrom c rest

/-- The polyline through a corner list: its first corner, then the half-open segments. -/
def polyline : List Pt → List Pt
  | [] => []
  | a :: rest => a :: polyFrom a rest

/-- The polyline through `a, b, …`: `a`, the segment to `b`, then the polyline from `b` without
its first cell (the recursive form of the source geometries' `polyline`). -/
theorem polyline_cons_cons (a b : Pt) (rest : List Pt) :
    polyline (a :: b :: rest) = a :: axisSegment a b ++ (polyline (b :: rest)).drop 1 := rfl

/-- The consecutive corner pairs after `a`. -/
def segPairs : Pt → List Pt → List (Pt × Pt)
  | _, [] => []
  | a, c :: rest => (a, c) :: segPairs c rest

theorem polyFrom_eq_flatMap : ∀ (a : Pt) (cs : List Pt),
    polyFrom a cs = (segPairs a cs).flatMap (fun ab => axisSegment ab.1 ab.2)
  | _, [] => rfl
  | a, c :: rest => by
    simp only [polyFrom, segPairs, List.flatMap_cons, polyFrom_eq_flatMap c rest]

/-- The half-open box of each segment, and the first corner as a point box. -/
def pieceBoxes : List Pt → List (Pt × Pt)
  | [] => []
  | a :: rest => (a, a) :: (segPairs a rest).map (fun ab => (firstStep ab.1 ab.2, ab.2))

/-- Every cell of `L` lies in one of the boxes `bs` (a box is a pair of opposite corners). -/
def Covers (L : List Pt) (bs : List (Pt × Pt)) : Prop :=
  ∀ q ∈ L, ∃ bx ∈ bs, InBox bx.1 bx.2 q

theorem covers_polyFrom (a : Pt) (cs : List Pt) :
    Covers (polyFrom a cs) ((segPairs a cs).map (fun ab => (firstStep ab.1 ab.2, ab.2))) := by
  intro q hq
  rw [polyFrom_eq_flatMap, List.mem_flatMap] at hq
  obtain ⟨ab, hab, hq⟩ := hq
  exact ⟨(firstStep ab.1 ab.2, ab.2), List.mem_map.mpr ⟨ab, hab, rfl⟩,
    axisSegment_inHalfBox _ _ q hq⟩

theorem inBox_self (a : Pt) : InBox a a a :=
  ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _, le_max_left _ _,
    min_le_left _ _, le_max_left _ _⟩

/-- **A polyline lies in its segment boxes**: read off the corners, no cell computed. -/
theorem covers_polyline : ∀ xs : List Pt, Covers (polyline xs) (pieceBoxes xs)
  | [] => fun q hq => by simp [polyline] at hq
  | a :: rest => fun q hq => by
    simp only [polyline, List.mem_cons] at hq
    rcases hq with hq | hq
    · refine ⟨(a, a), by simp [pieceBoxes], ?_⟩
      rw [hq]
      exact inBox_self a
    · obtain ⟨bx, hbx, h⟩ := covers_polyFrom a rest q hq
      exact ⟨bx, by simp only [pieceBoxes, List.mem_cons]; exact Or.inr hbx, h⟩

theorem Covers.append {L M : List Pt} {S T : List (Pt × Pt)} (hL : Covers L S)
    (hM : Covers M T) : Covers (L ++ M) (S ++ T) := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨bx, hbx, h⟩ := hL q hq
    exact ⟨bx, List.mem_append_left _ hbx, h⟩
  · obtain ⟨bx, hbx, h⟩ := hM q hq
    exact ⟨bx, List.mem_append_right _ hbx, h⟩

theorem covers_single (e : Pt) : Covers [e] [(e, e)] := by
  intro q hq
  rw [List.mem_singleton] at hq
  rw [hq]
  exact ⟨(e, e), List.mem_singleton_self _, inBox_self e⟩

/-! ## Facts from covers -/

/-- `q` lies in the region `[x0, x1] × [y0, y1] × [z0, z1]`. -/
def InReg (x0 x1 y0 y1 z0 z1 : Int) (q : Pt) : Prop :=
  x0 ≤ q.1 ∧ q.1 ≤ x1 ∧ y0 ≤ q.2.1 ∧ q.2.1 ≤ y1 ∧ z0 ≤ q.2.2 ∧ q.2.2 ≤ z1

/-- The box with corners `u`, `v` lies in the region. -/
def BoxIn (x0 x1 y0 y1 z0 z1 : Int) (bx : Pt × Pt) : Prop :=
  x0 ≤ min bx.1.1 bx.2.1 ∧ max bx.1.1 bx.2.1 ≤ x1 ∧
    y0 ≤ min bx.1.2.1 bx.2.2.1 ∧ max bx.1.2.1 bx.2.2.1 ≤ y1 ∧
    z0 ≤ min bx.1.2.2 bx.2.2.2 ∧ max bx.1.2.2 bx.2.2.2 ≤ z1

instance (x0 x1 y0 y1 z0 z1 : Int) (bx : Pt × Pt) : Decidable (BoxIn x0 x1 y0 y1 z0 z1 bx) := by
  unfold BoxIn
  infer_instance

/-- **Region from covers**: if every box lies in the region, every cell does. -/
theorem region_of_covers {L : List Pt} {bs : List (Pt × Pt)} (hc : Covers L bs)
    {x0 x1 y0 y1 z0 z1 : Int} (h : ∀ bx ∈ bs, BoxIn x0 x1 y0 y1 z0 z1 bx) :
    ∀ q ∈ L, InReg x0 x1 y0 y1 z0 z1 q := by
  intro q hq
  obtain ⟨bx, hbx, hin⟩ := hc q hq
  have hb := h bx hbx
  unfold InBox at hin
  unfold BoxIn at hb
  unfold InReg
  omega

/-- No box contains `e`. -/
def PointOff (e : Pt) (bs : List (Pt × Pt)) : Prop := ∀ bx ∈ bs, ¬ InBox bx.1 bx.2 e

instance (e : Pt) (bs : List (Pt × Pt)) : Decidable (PointOff e bs) := by
  unfold PointOff
  infer_instance

theorem notMem_of_covers {L : List Pt} {bs : List (Pt × Pt)} (hc : Covers L bs) {e : Pt}
    (h : PointOff e bs) : e ∉ L := by
  intro he
  obtain ⟨bx, hbx, hin⟩ := hc e he
  exact h bx hbx hin

/-- The cell `q` shifted by `(vx, vy, vz)`. -/
def shiftPt (vx vy vz : Int) (q : Pt) : Pt := (q.1 + vx, q.2.1 + vy, q.2.2 + vz)

/-- Every box of `S` is apart from every box of `T` shifted by `(vx, vy, vz)`. -/
def BoxesShiftApart (S T : List (Pt × Pt)) (vx vy vz : Int) : Prop :=
  ∀ s ∈ S, ∀ t ∈ T, BoxesApart s.1 s.2 (shiftPt vx vy vz t.1) (shiftPt vx vy vz t.2)

instance (S T : List (Pt × Pt)) (vx vy vz : Int) : Decidable (BoxesShiftApart S T vx vy vz) := by
  unfold BoxesShiftApart
  infer_instance

/-- **No shifted hit from covers.** -/
theorem apart_of_covers {A B : List Pt} {S T : List (Pt × Pt)} (hA : Covers A S)
    (hB : Covers B T) {vx vy vz : Int} (h : BoxesShiftApart S T vx vy vz) :
    ∀ c ∈ A, ∀ c' ∈ B,
      ¬(c.1 = c'.1 + vx ∧ c.2.1 = c'.2.1 + vy ∧ c.2.2 = c'.2.2 + vz) := by
  intro c hc c' hc' heq
  obtain ⟨s, hs, h1⟩ := hA c hc
  obtain ⟨t, ht, h2⟩ := hB c' hc'
  have h3 := h s hs t ht
  unfold InBox at h1 h2
  simp only [BoxesApart, shiftPt] at h3
  omega

/-! ## No repeated cell -/

theorem nodup_append_single {L : List Pt} {e : Pt} (hL : L.Nodup) (he : e ∉ L) :
    (L ++ [e]).Nodup := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, List.nodup_cons] at hL ⊢
    simp only [List.mem_cons, not_or] at he
    refine ⟨?_, ih hL.2 he.2⟩
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hL.1, fun h => he.1 h.symm⟩

/-- **A polyline has no repeated cell** if its segment boxes are pairwise apart and its first
corner lies in none of them. -/
theorem nodup_polyline {a : Pt} {rest : List Pt} (h : (segPairs a rest).Pairwise SegmentApart)
    (ha : PointOff a ((segPairs a rest).map (fun ab => (firstStep ab.1 ab.2, ab.2)))) :
    (polyline (a :: rest)).Nodup := by
  simp only [polyline]
  refine List.nodup_cons.mpr ⟨notMem_of_covers (covers_polyFrom a rest) ha, ?_⟩
  rw [polyFrom_eq_flatMap]
  exact pairSegments_nodup _ h

/-! ## Separation near the contact: hulls and clipping

Two box lists are compared through their hulls first: a box of one side that is apart from the
hull of the other side cannot meet it.  Only the boxes that meet the other hull (`meets`) are
compared pairwise, so the pair test runs over the few boxes near the contact. -/

/-- The smallest box containing the boxes `a` and `b` (corners in any order). -/
def joinBox (a b : Pt × Pt) : Pt × Pt :=
  ((min (min a.1.1 a.2.1) (min b.1.1 b.2.1), min (min a.1.2.1 a.2.2.1) (min b.1.2.1 b.2.2.1),
      min (min a.1.2.2 a.2.2.2) (min b.1.2.2 b.2.2.2)),
    (max (max a.1.1 a.2.1) (max b.1.1 b.2.1), max (max a.1.2.1 a.2.2.1) (max b.1.2.1 b.2.2.1),
      max (max a.1.2.2 a.2.2.2) (max b.1.2.2 b.2.2.2)))

/-- The hull of a list of boxes (any box for the empty list, which covers nothing). -/
def hull : List (Pt × Pt) → Pt × Pt
  | [] => ((0, 0, 0), (0, 0, 0))
  | [b] => b
  | b :: c :: rest => joinBox b (hull (c :: rest))

theorem inBox_joinBox_left {a b : Pt × Pt} {q : Pt} (h : InBox a.1 a.2 q) :
    InBox (joinBox a b).1 (joinBox a b).2 q := by
  unfold InBox at h ⊢
  simp only [joinBox]
  omega

theorem inBox_joinBox_right {a b : Pt × Pt} {q : Pt} (h : InBox b.1 b.2 q) :
    InBox (joinBox a b).1 (joinBox a b).2 q := by
  unfold InBox at h ⊢
  simp only [joinBox]
  omega

theorem inBox_hull : ∀ (bs : List (Pt × Pt)) (b : Pt × Pt), b ∈ bs → ∀ q : Pt,
    InBox b.1 b.2 q → InBox (hull bs).1 (hull bs).2 q
  | [], _, hb, _, _ => by simp at hb
  | [c], b, hb, q, h => by
    rw [List.mem_singleton] at hb
    rw [hb] at h
    exact h
  | c :: d :: rest, b, hb, q, h => by
    rcases List.mem_cons.mp hb with hb | hb
    · rw [hb] at h
      exact inBox_joinBox_left h
    · exact inBox_joinBox_right (inBox_hull (d :: rest) b hb q h)

/-- The box `b` shifted by `(vx, vy, vz)`. -/
def shiftBox (vx vy vz : Int) (b : Pt × Pt) : Pt × Pt :=
  (shiftPt vx vy vz b.1, shiftPt vx vy vz b.2)

theorem inBox_shift {b : Pt × Pt} {q : Pt} (vx vy vz : Int) (h : InBox b.1 b.2 q) :
    InBox (shiftBox vx vy vz b).1 (shiftBox vx vy vz b).2 (shiftPt vx vy vz q) := by
  unfold InBox at h ⊢
  simp only [shiftBox, shiftPt]
  omega

theorem false_of_apart {s t : Pt × Pt} {q : Pt} (h : BoxesApart s.1 s.2 t.1 t.2)
    (h1 : InBox s.1 s.2 q) (h2 : InBox t.1 t.2 q) : False := by
  unfold BoxesApart at h
  unfold InBox at h1 h2
  omega

/-- The boxes of `S` that are not apart from the box `H`. -/
def meets (H : Pt × Pt) (S : List (Pt × Pt)) : List (Pt × Pt) :=
  S.filter fun s => !decide (BoxesApart s.1 s.2 H.1 H.2)

/-- Every box of `S` near the shifted hull of `T` is apart from every shifted box of `T` near
the hull of `S`. -/
def ClipApart (S T : List (Pt × Pt)) (vx vy vz : Int) : Prop :=
  ∀ s ∈ meets (shiftBox vx vy vz (hull T)) S,
    ∀ t ∈ meets (hull S) (T.map (shiftBox vx vy vz)), BoxesApart s.1 s.2 t.1 t.2

instance (S T : List (Pt × Pt)) (vx vy vz : Int) : Decidable (ClipApart S T vx vy vz) := by
  unfold ClipApart
  infer_instance

/-- **No shifted hit from clipped boxes.** -/
theorem apart_of_clip {A B : List Pt} {S T : List (Pt × Pt)} (hA : Covers A S)
    (hB : Covers B T) {vx vy vz : Int} (h : ClipApart S T vx vy vz) :
    ∀ c ∈ A, ∀ c' ∈ B,
      ¬(c.1 = c'.1 + vx ∧ c.2.1 = c'.2.1 + vy ∧ c.2.2 = c'.2.2 + vz) := by
  intro c hc c' hc' heq
  obtain ⟨s, hs, h1⟩ := hA c hc
  obtain ⟨t, ht, h2⟩ := hB c' hc'
  obtain ⟨e1, e2, e3⟩ := heq
  have hcq : shiftPt vx vy vz c' = c :=
    Prod.ext (by simp only [shiftPt]; omega)
      (Prod.ext (by simp only [shiftPt]; omega) (by simp only [shiftPt]; omega))
  have h2' : InBox (shiftBox vx vy vz t).1 (shiftBox vx vy vz t).2 c :=
    hcq ▸ inBox_shift vx vy vz h2
  have hT : InBox (shiftBox vx vy vz (hull T)).1 (shiftBox vx vy vz (hull T)).2 c :=
    hcq ▸ inBox_shift vx vy vz (inBox_hull T t ht c' h2)
  have hS : InBox (hull S).1 (hull S).2 c := inBox_hull S s hs c h1
  by_cases hsa : BoxesApart s.1 s.2 (shiftBox vx vy vz (hull T)).1 (shiftBox vx vy vz (hull T)).2
  · exact false_of_apart hsa h1 hT
  by_cases hta : BoxesApart (shiftBox vx vy vz t).1 (shiftBox vx vy vz t).2 (hull S).1 (hull S).2
  · exact false_of_apart hta h2' hS
  have hs' : s ∈ meets (shiftBox vx vy vz (hull T)) S := by
    simp [meets, hs, hsa]
  have ht' : shiftBox vx vy vz t ∈ meets (hull S) (T.map (shiftBox vx vy vz)) := by
    simp only [meets, List.mem_filter, List.mem_map]
    exact ⟨⟨t, ht, rfl⟩, by simp [hta]⟩
  exact false_of_apart (h s hs' _ ht') h1 h2'

/-! ## The last cell -/

theorem polyFrom_append_pair : ∀ (a : Pt) (cs : List Pt) (c d : Pt),
    polyFrom a (cs ++ [c, d]) = polyFrom a (cs ++ [c]) ++ axisSegment c d
  | a, [], c, d => by simp [polyFrom]
  | a, x :: cs, c, d => by
    simp only [List.cons_append, polyFrom, polyFrom_append_pair x cs c d, List.append_assoc]

end Tile.Geometry.Segments
