/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.PathGeometry

@[expose] public section


/-! Reusable indexed adjacency for the source waypoint polylines. -/

set_option autoImplicit false

namespace Tile.Construction.Prefix.PolylineAdjacency

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Construction.Prefix.NativeReturn (Pt toward)
open Tile.Construction.Prefix.Guide (axisSegment)

def ptPos (q : Pt) : Position 3 := pos q.1 q.2.1 q.2.2

/-- A unit grid step reverses its `toward` face at the receiver. -/
theorem toward_reverse_of_nbr (a b : Pt) (e : Direction 3)
    (h : nbr (ptPos a) e = ptPos b) : toward b a = e.opposite := by
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  rcases e with ⟨axis,sign⟩
  fin_cases axis <;> cases sign <;>
    simp [nbr,ptPos,pos,toward,Direction.opposite,Direction.step,
      Position.translate,AxisSign.coefficient,xp,xm,yp,ym,zp,zm] at hx hy hz ⊢ <;>
    split_ifs <;> simp_all [Direction.opposite,AxisSign.opposite] <;> omega

theorem toward_of_nbr (a b : Pt) (e : Direction 3)
    (h : nbr (ptPos a) e = ptPos b) : toward a b = e := by
  have hrev : nbr (ptPos b) e.opposite = ptPos a := by
    rw [← h]
    exact nbr_nbr_opposite _ _
  have hr := toward_reverse_of_nbr b a e.opposite hrev
  simpa only [Direction.opposite_opposite] using hr

/-- Consecutive interpolated cells in an x-directed source segment form one
grid edge, independent of its length. -/
theorem axisSegment_x_step (a b : Pt) (hx : b.1 ≠ a.1)
    (j : Nat) (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.1 - a.1 then xp else xm) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hdx : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hx
  have hplus : Matrix.vecHead (Pi.single (0 : Fin 3) (1 : Int)) =
      (1 : Int) := by decide
  have hminus : Matrix.vecHead (Pi.single (0 : Fin 3) (-1 : Int)) =
      (-1 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (0 : Fin 3) (1 : Int))) = (0 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (0 : Fin 3) (-1 : Int))) = (0 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (0 : Fin 3) (1 : Int)))) = (0 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (0 : Fin 3) (-1 : Int)))) = (0 : Int) := by decide
  simp [axisSegment,hdx,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,xp,xm] at hj ⊢
  split_ifs <;> simp_all [hplus,hminus,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- The analogous uniform step for a y-directed source segment. -/
theorem axisSegment_y_step (a b : Pt) (hx : b.1 = a.1)
    (hy : b.2.1 ≠ a.2.1) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.2.1 - a.2.1 then yp else ym) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hdy : b.2.1 - a.2.1 ≠ 0 := sub_ne_zero.mpr hy
  have hplusX : Matrix.vecHead (Pi.single (1 : Fin 3) (1 : Int)) =
      (0 : Int) := by decide
  have hminusX : Matrix.vecHead (Pi.single (1 : Fin 3) (-1 : Int)) =
      (0 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (1 : Fin 3) (1 : Int))) = (1 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (1 : Fin 3) (-1 : Int))) = (-1 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (1 : Fin 3) (1 : Int)))) = (0 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (1 : Fin 3) (-1 : Int)))) = (0 : Int) := by decide
  simp [axisSegment,hx,hdy,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,yp,ym] at hj ⊢
  split_ifs <;>
    simp_all [hplusX,hminusX,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- The final interpolation branch moves along z, including a zero-length
segment where the successor bound makes this statement vacuous. -/
theorem axisSegment_z_step (a b : Pt) (hx : b.1 = a.1)
    (hy : b.2.1 = a.2.1) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.2.2 - a.2.2 then zp else zm) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hplusX : Matrix.vecHead (Pi.single (2 : Fin 3) (1 : Int)) =
      (0 : Int) := by decide
  have hminusX : Matrix.vecHead (Pi.single (2 : Fin 3) (-1 : Int)) =
      (0 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (2 : Fin 3) (1 : Int))) = (0 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (2 : Fin 3) (-1 : Int))) = (0 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (2 : Fin 3) (1 : Int)))) = (1 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (2 : Fin 3) (-1 : Int)))) = (-1 : Int) := by decide
  simp [axisSegment,hx,hy,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,zp,zm] at hj ⊢
  split_ifs <;>
    simp_all [hplusX,hminusX,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- Every consecutive pair inside a source interpolated segment is a lattice
edge, and the receiving `toward` face is its reverse. -/
theorem axisSegment_indexed_step (a b : Pt) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    let q := (axisSegment a b)[j]'(by omega)
    let r := (axisSegment a b)[j+1]'hj
    nbr (ptPos q) (toward q r) = ptPos r ∧
      toward r q = (toward q r).opposite := by
  dsimp
  have hstep : ∃ e : Direction 3,
      nbr (ptPos ((axisSegment a b)[j]'(by omega))) e =
        ptPos ((axisSegment a b)[j+1]'hj) := by
    by_cases hx : b.1 = a.1
    · by_cases hy : b.2.1 = a.2.1
      · exact ⟨if 0 < b.2.2 - a.2.2 then zp else zm,
          axisSegment_z_step a b hx hy j hj⟩
      · exact ⟨if 0 < b.2.1 - a.2.1 then yp else ym,
          axisSegment_y_step a b hx hy j hj⟩
    · exact ⟨if 0 < b.1 - a.1 then xp else xm,
        axisSegment_x_step a b hx j hj⟩
  obtain ⟨e,he⟩ := hstep
  rw [toward_of_nbr _ _ e he]
  exact ⟨he,toward_reverse_of_nbr _ _ e he⟩

def Link (q r : Pt) : Prop :=
  nbr (ptPos q) (toward q r) 0 = (ptPos r) 0 ∧
    nbr (ptPos q) (toward q r) 1 = (ptPos r) 1 ∧
    nbr (ptPos q) (toward q r) 2 = (ptPos r) 2 ∧
    toward r q = (toward q r).opposite

instance linkDecidable (q r : Pt) : Decidable (Link q r) := by
  unfold Link
  infer_instance

theorem Link.geometry {q r : Pt} (h : Link q r) :
    nbr (ptPos q) (toward q r) = ptPos r := by
  funext k
  fin_cases k
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1

def Chain : List Pt → Prop
  | [] => True
  | [_] => True
  | q :: r :: rest => Link q r ∧ Chain (r :: rest)

/-- An indexed edge equation gives the source list's recursive chain proof. -/
theorem chain_of_indexed (xs : List Pt)
    (h : ∀ j (hj : j + 1 < xs.length),
      Link (xs[j]'(by omega)) (xs[j+1]'hj)) : Chain xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b rest =>
      constructor
      · simpa [Link] using h 0 (by simp)
      · apply ih
        intro j hj
        have hh := h (j+1) (by simp at hj ⊢; omega)
        simpa using hh

theorem chain_indexed (xs : List Pt) (h : Chain xs)
    (j : Nat) (hj : j + 1 < xs.length) :
    Link (xs[j]'(by omega)) (xs[j+1]'hj) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    cases xs with
    | nil => simp at hj
    | cons b rest =>
      cases j with
      | zero => simpa using h.1
      | succ k =>
        have hk : k + 1 < (b :: rest).length := by
          simp only [List.length_cons] at hj ⊢
          omega
        simpa using ih h.2 k hk

theorem axisSegment_chain (a b : Pt) : Chain (axisSegment a b) := by
  apply chain_of_indexed
  intro j hj
  obtain ⟨hg,hf⟩ := axisSegment_indexed_step a b j hj
  exact ⟨congrFun hg 0,congrFun hg 1,congrFun hg 2,hf⟩

/-- Concatenating adjacent source chains preserves every internal edge. -/
theorem chain_append (xs ys : List Pt) (hx : Chain xs) (hy : Chain ys)
    (hb : ∀ q r, xs.getLast? = some q → ys.head? = some r → Link q r) :
    Chain (xs ++ ys) := by
  induction xs with
  | nil => simpa using hy
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => trivial
      | cons b rest =>
        exact ⟨hb a b rfl rfl,hy⟩
    | cons b rest =>
      have hab : Link a b := hx.1
      have htail : Chain (b :: rest) := hx.2
      have hb' : ∀ q r, (b :: rest).getLast? = some q →
          ys.head? = some r → Link q r := by
        intro q r hq hr
        exact hb q r hq hr
      exact ⟨hab, ih htail hb'⟩

open Tile.Construction.Prefix.PathGeometry (firstStep)

def GoodSegment (ab : Pt × Pt) : Prop :=
  (axisSegment ab.1 ab.2).head? = some (firstStep ab.1 ab.2) ∧
  Link ab.1 (firstStep ab.1 ab.2) ∧
  (axisSegment ab.1 ab.2).getLast? = some ab.2

instance goodSegmentDecidable (ab : Pt × Pt) : Decidable (GoodSegment ab) := by
  unfold GoodSegment
  infer_instance

def GoodSegments : List (Pt × Pt) → Prop
  | [] => True
  | [ab] => GoodSegment ab
  | ab :: cd :: rest =>
      GoodSegment ab ∧ ab.2 = cd.1 ∧ GoodSegments (cd :: rest)

instance goodSegmentsDecidable (segs : List (Pt × Pt)) : Decidable (GoodSegments segs) := by
  induction segs with
  | nil => exact isTrue trivial
  | cons ab tail ih =>
    cases tail with
    | nil =>
      change Decidable (GoodSegment ab)
      infer_instance
    | cons cd rest =>
      change Decidable (GoodSegment ab ∧ ab.2 = cd.1 ∧ GoodSegments (cd :: rest))
      letI := ih
      infer_instance

private theorem goodSegments_head {ab : Pt × Pt} {tail : List (Pt × Pt)}
    (h : GoodSegments (ab :: tail)) : GoodSegment ab := by
  cases tail with
  | nil => exact h
  | cons _ _ => exact h.1

theorem goodSegments_append (xs ys : List (Pt × Pt))
    (hx : GoodSegments xs) (hy : GoodSegments ys)
    (hb : ∀ ab cd, xs.getLast? = some ab → ys.head? = some cd →
      ab.2 = cd.1) : GoodSegments (xs ++ ys) := by
  induction xs with
  | nil => simpa using hy
  | cons ab xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact hx
      | cons cd rest =>
        exact ⟨hx,hb ab cd rfl rfl,hy⟩
    | cons cd rest =>
      have hg : GoodSegment ab := hx.1
      have hj : ab.2 = cd.1 := hx.2.1
      have ht : GoodSegments (cd :: rest) := hx.2.2
      have hb' : ∀ uv wx, (cd :: rest).getLast? = some uv →
          ys.head? = some wx → uv.2 = wx.1 := by
        intro uv wx hu hw
        exact hb uv wx hu hw
      exact ⟨hg,hj,ih ht hb'⟩

private theorem goodSegments_take_drop (xs : List (Pt × Pt)) (n : Nat)
    (hfirst : GoodSegments (xs.take n))
    (hrest : GoodSegments (xs.drop n))
    (hjoin : (xs.take n).getLast?.map Prod.snd =
      (xs.drop n).head?.map Prod.fst) :
    GoodSegments xs := by
  simpa only [List.take_append_drop] using
    goodSegments_append (xs.take n) (xs.drop n) hfirst hrest
      (by
        intro ab cd hab hcd
        rw [hab,hcd] at hjoin
        exact Option.some.inj hjoin)

/-- A waypoint list whose consecutive source segments meet at their corners
expands to a chain. This theorem is independent of the concrete Q6 paths. -/
theorem flatMap_axisSegment_chain (segs : List (Pt × Pt))
    (h : GoodSegments segs) :
    Chain (segs.flatMap (fun ab => axisSegment ab.1 ab.2)) := by
  induction segs with
  | nil => trivial
  | cons ab tail ih =>
    cases tail with
    | nil => simpa using axisSegment_chain ab.1 ab.2
    | cons cd rest =>
      have hab : GoodSegment ab := h.1
      have hjoin : ab.2 = cd.1 := h.2.1
      have htail : GoodSegments (cd :: rest) := h.2.2
      have hcd : GoodSegment cd := goodSegments_head htail
      change Chain (axisSegment ab.1 ab.2 ++
        (cd :: rest).flatMap (fun x => axisSegment x.1 x.2))
      apply chain_append _ _ (axisSegment_chain _ _) (ih htail)
      intro q r hq hr
      have hq' : q = ab.2 := by
        rw [hab.2.2] at hq
        cases hq
        rfl
      have hr' : r = firstStep cd.1 cd.2 := by
        simp only [List.flatMap_cons] at hr
        simp [hcd.1] at hr
        cases hr
        rfl
      subst q
      subst r
      rw [hjoin]
      exact hcd.2.1

/-- Finite checks are over the nine source waypoint pairs, never stock rows. -/
theorem marker_goodSegments :
    GoodSegments (Tile.Construction.Prefix.PathGeometry.markerCorners.zip
      Tile.Construction.Prefix.PathGeometry.markerCorners.tail) := by decide

theorem markerPoints_chain : Chain Tile.Construction.Prefix.Tail.markerPoints := by
  have hc := flatMap_axisSegment_chain _ marker_goodSegments
  have he : Tile.Construction.Prefix.Tail.markerPoints =
      (Tile.Construction.Prefix.PathGeometry.markerCorners.zip
        Tile.Construction.Prefix.PathGeometry.markerCorners.tail).flatMap
          (fun ab => axisSegment ab.1 ab.2) := by
    rw [← Tile.Construction.Prefix.PathGeometry.polyline_drop_one_eq_pairSegments]
    rfl
  rw [he]
  exact hc

theorem marker_indexed_geometry (j : Nat) (hj : j + 1 < 90) :
    let q := Tile.Construction.Prefix.Tail.markerPoint ⟨j,by omega⟩
    let r := Tile.Construction.Prefix.Tail.markerPoint ⟨j+1,hj⟩
    nbr (ptPos q) (toward q r) = ptPos r ∧
      toward r q = (toward q r).opposite := by
  dsimp
  have hl := chain_indexed Tile.Construction.Prefix.Tail.markerPoints markerPoints_chain j
    (by simpa [Tile.Construction.Prefix.Tail.marker_length] using hj)
  exact ⟨Link.geometry hl,hl.2.2.2⟩

/-- The trigger check similarly ranges over its 78 source waypoint pairs. -/
theorem backwrite_goodSegments :
    GoodSegments (Tile.Construction.Prefix.Backwrite.waypoints.zip
      Tile.Construction.Prefix.Backwrite.waypoints.tail) := by
  apply goodSegments_take_drop _ 10
  · decide

  · apply goodSegments_take_drop _ 10
    · decide
    · apply goodSegments_take_drop _ 10
      · decide
      · apply goodSegments_take_drop _ 10
        · decide
        · apply goodSegments_take_drop _ 10
          · decide
          · apply goodSegments_take_drop _ 10
            · decide
            · apply goodSegments_take_drop _ 10
              · decide
              · decide
              · decide
            · decide
          · decide
        · decide
      · decide
    · decide
  · decide

theorem backwritePoints_chain : Chain Tile.Construction.Prefix.Backwrite.backwritePoints := by
  have hc := flatMap_axisSegment_chain _ backwrite_goodSegments
  have he : Tile.Construction.Prefix.Backwrite.backwritePoints =
      (Tile.Construction.Prefix.Backwrite.waypoints.zip
          Tile.Construction.Prefix.Backwrite.waypoints.tail).flatMap
        (fun ab => axisSegment ab.1 ab.2) := by
    unfold Tile.Construction.Prefix.Backwrite.backwritePoints
    simp only [Tile.Construction.Prefix.Backwrite.part0, Tile.Construction.Prefix.Backwrite.part1,
      Tile.Construction.Prefix.Backwrite.part2, Tile.Construction.Prefix.Backwrite.part3,
      Tile.Construction.Prefix.Backwrite.part4, Tile.Construction.Prefix.Backwrite.part5,
      Tile.Construction.Prefix.Backwrite.part6, Tile.Construction.Prefix.Backwrite.part7,
      Tile.Construction.Prefix.Backwrite.part,
      Tile.Construction.Prefix.PathGeometry.polyline_drop_one_eq_pairSegments]
    simp only [← List.flatMap_append]
    congr 1
  rw [he]
  exact hc

theorem backwrite_indexed_geometry (j : Nat) (hj : j + 1 < 534) :
    let q := Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j,by omega⟩
    let r := Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j+1,hj⟩
    nbr (ptPos q) (toward q r) = ptPos r ∧
      toward r q = (toward q r).opposite := by
  dsimp
  have hl := chain_indexed Tile.Construction.Prefix.Backwrite.backwritePoints
    backwritePoints_chain j
    (by simpa [Tile.Construction.Prefix.Backwrite.backwrite_length] using hj)
  exact ⟨Link.geometry hl,hl.2.2.2⟩

#print axioms toward_reverse_of_nbr
#print axioms axisSegment_x_step
#print axioms axisSegment_y_step
#print axioms axisSegment_z_step
#print axioms axisSegment_indexed_step
#print axioms axisSegment_chain
#print axioms chain_append
#print axioms flatMap_axisSegment_chain
#print axioms marker_goodSegments
#print axioms markerPoints_chain
#print axioms backwrite_goodSegments
#print axioms backwritePoints_chain
#print axioms marker_indexed_geometry
#print axioms backwrite_indexed_geometry

end Tile.Construction.Prefix.PolylineAdjacency
