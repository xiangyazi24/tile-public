/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.GeometrySegments
import all Tile.Construction.Prefix.ReaderTemplates

@[expose] public section


/-!
# PROBE6 station geometry without the station route certificate

The numeric template zips a geometry with row ordinals. Its length is fixed by
its constructor clauses, and the fork belongs to the final singleton of the
source geometry. These proofs inspect neither physical rows nor receiver buckets.
The existing eight-shape correspondence is reused rather than checked again.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock

/-- The Boolean parity used by the source geometry. -/
def probeParity : Parity → Bool
  | .even => false
  | .odd => true

/-- The numeric selector depends only on parity, read bit and written bit. -/
theorem pgeoOf_shape (p : Parity) (s : PState) (b : Bool) :
    pgeoOf p s b = Tile.Construction.Passes.Lift.ProbeGeometry.shape (probeParity p) b
        (pdelta s b).1 := by
  cases p <;> cases s <;> cases b <;> rfl

/-- Every emitted ordinal list has the length of its selected geometry.
This is reduction of the constructor clauses, with no stock lookup. -/
theorem plen_ok (p : Parity) (s : PState) (b : Bool) :
    (pgeom (pgeoOf p s b)).length = (pidx p s b).length := by
  cases p <;> cases s <;> cases b <;> rfl

/-- The numeric template retains all positions of its selected geometry. -/
theorem ptemplate_fst (p : Parity) (s : PState) (b : Bool) :
    (ptemplate p s b).map Prod.fst = pgeom (pgeoOf p s b) :=
  List.map_fst_zip (Nat.le_of_eq (plen_ok p s b))

/-- The fork is the final singleton of the source station constructor. -/
theorem pfork_mem (p : Parity) (s : PState) (b : Bool) :
    pos 31 1 0 ∈ (ptemplate p s b).map Prod.fst := by
  rw [ptemplate_fst, pgeoOf_shape, ← Tile.Construction.Passes.Lift.ProbeGeometry.source_geometry]
  exact List.mem_append_right _ (List.mem_cons_self)

/-- The store's final tile is retained by the northward-shift constructor. -/
private theorem source_store_write (p b w : Bool) :
    nextReadGuard w ∈ Tile.Construction.Passes.Lift.ProbeGeometry.store p b w := by
  have hraw : pos 2 (Tile.Construction.Prefix.ProbeStore.sourceStoreY w) 0 ∈
      Tile.Construction.Passes.Lift.ProbeGeometry.rawStore p b w := by
    unfold Tile.Construction.Passes.Lift.ProbeGeometry.rawStore
    apply List.mem_append_right
    cases p <;> simp
  have hne : pos 2 (Tile.Construction.Prefix.ProbeStore.sourceStoreY w) 0 ≠
      pos (Tile.Construction.Prefix.ProbeStore.storeX p)
          (Tile.Construction.Prefix.ProbeStore.sourceStoreY w) 2 := by
    intro heq
    have h : (0 : ℤ) = 2 := congrFun heq (2 : Fin 3)
    omega
  unfold Tile.Construction.Passes.Lift.ProbeGeometry.store
  apply List.mem_flatMap.mpr
  refine ⟨pos 2 (Tile.Construction.Prefix.ProbeStore.sourceStoreY w) 0, hraw, ?_⟩
  rw [if_neg hne]
  simp only [List.mem_singleton]
  cases w <;> rfl

/-- The selected geometry contains the tile written by its store constructor. -/
theorem pwrite_mem (p : Parity) (s : PState) (b : Bool) :
    nextReadGuard (pdelta s b).1 ∈ (ptemplate p s b).map Prod.fst := by
  rw [ptemplate_fst, pgeoOf_shape, ← Tile.Construction.Passes.Lift.ProbeGeometry.source_geometry]
  unfold Tile.Construction.Passes.Lift.ProbeGeometry.positions
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact source_store_write _ _ _

/-! ## Source line segments

The source waypoints `probeCorners` (in `Tile.Construction.Prefix.GeometrySegments`) describe each
station before interpolation. The largest constructor has thirty primitive segments; segment
injectivity and box separation prove distinctness of all cells, independently of segment length.
-/

open Tile.Construction.Prefix.PathGeometry
open Tile.Construction.Prefix.Guide (axisSegment)

/-- Primitive source interval boxes are pairwise apart. These eight checks
compare 27–30 segment boxes, not interpolated cells or inventory rows. -/
private theorem probe_segments_apart (p b w : Bool) :
    (probeSegments p b w).Pairwise SegmentApart := by
  cases p <;> cases b <;> cases w <;> decide +kernel

/-- Distinctness follows from affine injectivity on every primitive segment. -/
theorem pgeom_nodup (p : Parity) (s : PState) (b : Bool) :
    (pgeom (pgeoOf p s b)).Nodup := by
  rw [pgeoOf_shape, pgeom_shape_segments]
  exact (pairSegments_nodup _ (probe_segments_apart _ _ _)).map
    probePosition_injective

/-- A primitive interval stays in the station slab and meets each boundary
only in the geometric forms allowed by the pass driver. -/
private def ProbeBox (a b : ProbePoint) : Prop :=
  -1 ≤ min a.1 b.1 ∧ max a.1 b.1 ≤ 31 ∧
  (min a.1 b.1 ≤ -1 → max a.2.2 b.2.2 ≤ 2 ∧
    (max a.2.1 b.2.1 < 1 ∨ 1 < min a.2.1 b.2.1 ∨
      max a.2.2 b.2.2 < 0 ∨ 0 < min a.2.2 b.2.2)) ∧
  (31 ≤ max a.1 b.1 → 6 ≤ min a.2.2 b.2.2 ∨
    (a.2.1 = 1 ∧ b.2.1 = 1 ∧ a.2.2 = 0 ∧ b.2.2 = 0))

private instance (a b : ProbePoint) : Decidable (ProbeBox a b) := by
  unfold ProbeBox
  infer_instance

/-- Only source interval endpoints are checked for the station region. -/
private theorem probe_segment_boxes (p b w : Bool) :
    ∀ ab ∈ probeSegments p b w, ProbeBox (firstStep ab.1 ab.2) ab.2 := by
  cases p <;> cases b <;> cases w <;> decide +kernel

private theorem probe_box_cell {a b q : ProbePoint}
    (hb : ProbeBox a b) (hq : InBox a b q) : pcellOK (probePosition q) = true := by
  rcases q with ⟨x,y,z⟩
  rcases hb with ⟨hlo,hhi,hleft,hright⟩
  rcases hq with ⟨hx,hx',hy,hy',hz,hz'⟩
  dsimp only at hx hx' hy hy' hz hz'
  simp only [pcellOK, decide_eq_true_eq]
  change -1 ≤ x ∧ x ≤ 31 ∧
    (x = -1 → z ≤ 2 ∧ pos x y z ≠ pos (-1) 1 0) ∧
    (x = 31 → pos x y z = pos 31 1 0 ∨ 6 ≤ z)
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro hx0
    obtain ⟨hzh, hav⟩ := hleft (by omega)
    refine ⟨by omega, ?_⟩
    intro heq
    have ey : y = 1 := congrFun heq (1 : Fin 3)
    have ez : z = 0 := congrFun heq (2 : Fin 3)
    rcases hav with hav | hav | hav | hav <;> omega
  · intro hx0
    rcases hright (by omega) with hzh | ⟨hay,hby,haz,hbz⟩
    · exact Or.inr (by omega)
    · left
      have ey : y = 1 := by omega
      have ez : z = 0 := by omega
      rw [hx0,ey,ez]

/-- Every station cell lies in its region, by the primitive source interval box. -/
theorem pcell_ok (p : Parity) (s : PState) (b : Bool)
    (q : Position 3) (hq : q ∈ pgeom (pgeoOf p s b)) : pcellOK q = true := by
  rw [pgeoOf_shape, pgeom_shape_segments] at hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨ab,hab,hr⟩ := List.mem_flatMap.mp hr
  exact probe_box_cell (probe_segment_boxes _ _ _ ab hab)
    (axisSegment_inHalfBox _ _ _ hr)

end Tile.Construction.Prefix.Q6serGen

#print axioms Tile.Construction.Prefix.Q6serGen.plen_ok
#print axioms Tile.Construction.Prefix.Q6serGen.pfork_mem

#print axioms Tile.Construction.Prefix.Q6serGen.pwrite_mem

#print axioms Tile.Construction.Prefix.Q6serGen.pgeom_nodup
#print axioms Tile.Construction.Prefix.Q6serGen.pcell_ok
