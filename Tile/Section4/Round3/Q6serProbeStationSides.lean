/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.G1P5ProbeGeometry
public import Tile.Section4.Round3.Q6StructuralPathGeometry
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT007
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT000
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT001
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT002
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT003
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT004
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT005
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT006
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT007
import all Tile.Section4.Round3.Q6serGen.Templates

@[expose] public section


/-!
# PROBE6 station geometry without the station route certificate

The numeric template zips a geometry with row ordinals. Its length is fixed by
its constructor clauses, and the fork belongs to the final singleton of the
source geometry. These proofs inspect neither physical rows nor receiver buckets.
The existing eight-shape correspondence is reused rather than checked again.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock

/-- The Boolean parity used by the source geometry. -/
def probeParity : Parity → Bool
  | .even => false
  | .odd => true

/-- The numeric selector depends only on parity, read bit and written bit. -/
theorem pgeoOf_shape (p : Parity) (s : PState) (b : Bool) :
    pgeoOf p s b = G1P5ProbeGeometry.shape (probeParity p) b (pdelta s b).1 := by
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
  rw [ptemplate_fst, pgeoOf_shape, ← G1P5ProbeGeometry.source_geometry]
  exact List.mem_append_right _ (List.mem_cons_self)

/-- The store's final tile is retained by the northward-shift constructor. -/
private theorem source_store_write (p b w : Bool) :
    nextReadGuard w ∈ G1P5ProbeGeometry.store p b w := by
  have hraw : pos 2 (Q6StructuralProbeStore.sourceStoreY w) 0 ∈
      G1P5ProbeGeometry.rawStore p b w := by
    unfold G1P5ProbeGeometry.rawStore
    apply List.mem_append_right
    cases p <;> simp
  have hne : pos 2 (Q6StructuralProbeStore.sourceStoreY w) 0 ≠
      pos (Q6StructuralProbeStore.storeX p) (Q6StructuralProbeStore.sourceStoreY w) 2 := by
    intro heq
    have h : (0 : ℤ) = 2 := congrFun heq (2 : Fin 3)
    omega
  unfold G1P5ProbeGeometry.store
  apply List.mem_flatMap.mpr
  refine ⟨pos 2 (Q6StructuralProbeStore.sourceStoreY w) 0, hraw, ?_⟩
  rw [if_neg hne]
  simp only [List.mem_singleton]
  cases w <;> rfl

/-- The selected geometry contains the tile written by its store constructor. -/
theorem pwrite_mem (p : Parity) (s : PState) (b : Bool) :
    nextReadGuard (pdelta s b).1 ∈ (ptemplate p s b).map Prod.fst := by
  rw [ptemplate_fst, pgeoOf_shape, ← G1P5ProbeGeometry.source_geometry]
  unfold G1P5ProbeGeometry.positions
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact source_store_write _ _ _

/-! ## Source line segments

Each Boolean constructor below describes source waypoints, before interpolation.
The first waypoint is the incoming parent and is excluded from the station.
The largest constructor has thirty primitive segments; segment injectivity and
box separation prove distinctness of all cells, independently of segment length.
-/

open Q6StructuralPathGeometry
open Q6StructuralGuide (axisSegment)

private abbrev ProbePoint := ℤ × ℤ × ℤ

/-- Reader corners, native store/return corners, then the common guide corners. -/
private def probeCorners (p b w : Bool) : List ProbePoint :=
  let branchY := if b then 2 else 0
  let ys := Q6StructuralProbeStore.sourceStartY b
  let x := Q6StructuralProbeStore.storeX p
  let y := Q6StructuralProbeStore.sourceStoreY w + 1
  [(-1,1,0), (-1,1,1), (1,1,1), (1,1,0), (2,1,0),
    (2,branchY,0), (1,branchY,0), (1,ys,0), (x,ys,0), (x,ys,2), (x,y,2)] ++
  (if p then
    [(x,y,1), (2,y,1), (2,y,0), (4,y,0), (4,y,3),
      (4,20,3), (5,20,3), (5,1,3), (5,1,0)]
   else
    [(2,y,2), (2,y,0), (3,y,0)] ++
      (if w then [(3,19,0)] else []) ++ [(3,19,3), (3,1,3), (3,1,0)]) ++
  [(12,1,0), (12,6,0), (12,6,7), (31,6,7), (31,9,7), (31,9,6),
    (31,7,6), (26,7,6), (26,7,0), (26,1,0), (31,1,0)]

private def probeSegments (p b w : Bool) : List (ProbePoint × ProbePoint) :=
  (probeCorners p b w).zip (probeCorners p b w).tail

private def probePosition (q : ProbePoint) : Position 3 := pos q.1 q.2.1 q.2.2

private theorem probePosition_injective : Function.Injective probePosition := by
  intro ⟨x,y,z⟩ ⟨x',y',z'⟩ heq
  have hx : x = x' := congrFun heq (0 : Fin 3)
  have hy : y = y' := congrFun heq (1 : Fin 3)
  have hz : z = z' := congrFun heq (2 : Fin 3)
  exact Prod.ext hx (Prod.ext hy hz)

/-- Exact data bridge: source segments interpolate to the unchanged eight lists. -/
private theorem pgeom_shape_segments (p b w : Bool) :
    pgeom (G1P5ProbeGeometry.shape p b w) =
      ((probeSegments p b w).flatMap fun ab => axisSegment ab.1 ab.2).map
        probePosition := by
  unfold probeSegments
  rw [← polyline_drop_one_eq_pairSegments]
  cases p <;> cases b <;> cases w <;> rfl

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

end Tile.Section4.Round3.Q6serGen

#print axioms Tile.Section4.Round3.Q6serGen.plen_ok
#print axioms Tile.Section4.Round3.Q6serGen.pfork_mem

#print axioms Tile.Section4.Round3.Q6serGen.pwrite_mem

#print axioms Tile.Section4.Round3.Q6serGen.pgeom_nodup
#print axioms Tile.Section4.Round3.Q6serGen.pcell_ok
