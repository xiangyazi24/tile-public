/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.Lift1RouteShear
public import Tile.Construction.Passes.Lift.Lift1StationShear

@[expose] public section

/-!
# The cells of the FUP pieces lie in fixed slabs, read off their shear boxes

The FUP pass tables are placements of the LIFT_1 pieces: the route blocks
`Tile.Construction.Passes.Lift.Lift1RouteJBase.TR`, `LoR`, `WR`, `HR` and the stations
`Tile.Construction.Passes.Lift.Lift1JBase.stationL p b b`. Their cells are shears of corner
polylines, covered by the sheared segment boxes of those corners
(`Tile.Construction.Passes.Lift.Lift1RouteJ.coverT`, `coverLo`, `coverH`, `coverW`,
`Tile.Construction.Passes.Lift.Lift1StationShear.ents_cover`).  A bound on every cell is therefore a
bound on the corners of finitely many boxes:

* a list covered by boxes that all lie in a region lies in it (`Segments.region_of_covers`);
* `TR_slab`, `seg_slab`, `HR_slab`, `station_slab`: the slabs of the pieces, each checked on the
  pieces' boxes (a few corners per piece), with no cell of a piece computed.

These are the extents the FUP pass tables state for their cells (`x` per piece; `y ∈ [-1, 25]`,
`z ∈ [-1, 18]` for all pieces).

The other cell facts of the route tables are read off the pieces the same way: last cells and
guard cells are last cells and corners of the sheared polylines (`getLast?_shear`,
`shP_corner_mem`); no repeated cell and the exclusions between pieces are the bounded block facts
`Tile.Construction.Passes.Lift.Lift1RouteJ.geo` (`cT_eq`, `cS_eq`, `cH_eq` identify the blocks with
the pieces); the segment and the reset tail are apart by their boxes (`seg_TR_apart`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Cells

open Tile.Construction.Passes.Lift.Lift1J (Pt P3)
open Tile.Geometry.Segments (Covers InReg BoxIn InBox region_of_covers)

/-! ## The route blocks -/

open Tile.Construction.Passes.Lift.Lift1RouteJ (MoveR cellR annotateR_cells TR LoR WR HR eT eLo eW
    eH
  boxT boxLo boxW boxH coverT coverLo coverW coverH)

/-- The cells of the reset tail and its fork are covered by `boxT`. -/
theorem coverTR : Covers (TR.map cellR) boxT := by
  rw [← annotateR_cells (31, 1, 0) TR]
  exact coverT

/-- The cells of a segment (lower path and west chain) are covered by its boxes. -/
theorem coverSeg (east : Bool) : Covers ((LoR east ++ WR).map cellR) (boxLo east ++ boxW) := by
  rw [List.map_append, ← annotateR_cells (31, 8, 5) (LoR east), ← annotateR_cells (30, 8, 5) WR]
  exact (coverLo east).append coverW

/-- The cells of the head are covered by `boxH`. -/
theorem coverHR : Covers (HR.map cellR) boxH := by
  rw [← annotateR_cells (-1, 8, 5) HR]
  exact coverH

/-- **The reset tail and its fork** lie in `x ∈ [31, 32]`. -/
theorem TR_slab : ∀ q ∈ TR.map cellR, InReg 31 32 (-1) 25 (-1) 18 q :=
  region_of_covers coverTR (by decide +kernel)

/-- **A segment (lower path and west chain)** lies in `x ∈ [-1, 32]`. -/
theorem seg_slab (east : Bool) :
    ∀ q ∈ (LoR east ++ WR).map cellR, InReg (-1) 32 (-1) 25 (-1) 18 q :=
  region_of_covers (coverSeg east) (by cases east <;> decide +kernel)

/-- **The head** lies in `x ∈ [-3, 1]`. -/
theorem HR_slab : ∀ q ∈ HR.map cellR, InReg (-3) 1 (-1) 25 (-1) 18 q :=
  region_of_covers coverHR (by decide +kernel)

/-! ## Last cells and corners of the sheared route pieces

The shear moves every cell by `shP` and inserts bridges between cells, never after the last
one, so a sheared path ends at its shifted last cell (`getLast?_shear`); and every corner of an
aligned polyline is one of its cells (`corner_mem_polyline`), so a shifted corner is a cell of
the sheared piece (`shP_corner_mem`).  The forks, the head's last cell and the guard cells the
FUP pass tables need are such last cells and corners: one corner each, no cell list computed. -/

open Tile.Geometry.Shear (shP shear shearGo mem_shear sp_mem_shearGo getLast?_append_some)
open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned axisSegment_last polyline_last)
open Tile.Construction.Passes.Lift.PolylineShear (isChain_of_alignedB)
open Tile.Construction.Passes.Delay.StructuralRouteGeometry (headCorners lowerCorners)

/-- The last element of an append with a nonempty right part is the right part's last. -/
theorem getLast?_append_right {α : Type} (l₁ : List α) {l₂ : List α} (h : l₂ ≠ []) :
    (l₁ ++ l₂).getLast? = l₂.getLast? :=
  (getLast?_append_some (List.getLast?_eq_some_getLast h)).trans
    (List.getLast?_eq_some_getLast h).symm

/-- The shear after `prev` ends at the shifted last cell of `prev :: rest`. -/
theorem getLast?_shearGo : ∀ (rest : List Pt) (prev : Pt),
    (shearGo prev (shP prev) rest).getLast? = (prev :: rest).getLast?.map shP
  | [], _ => rfl
  | cur :: rest, prev => by
    have hne : shearGo cur (shP cur) rest ≠ [] :=
      List.ne_nil_of_mem (sp_mem_shearGo rest cur (shP cur))
    rw [List.getLast?_cons_cons, ← getLast?_shearGo rest cur]
    simp only [shearGo]
    split_ifs
    · exact getLast?_append_right
        (shP prev :: Tile.Geometry.Shear.bridge (shP prev) (shP cur) true) hne
    · exact getLast?_append_right
        (shP prev :: Tile.Geometry.Shear.bridge (shP prev) (shP cur) false) hne
    · exact getLast?_append_right [shP prev] hne

/-- **A sheared path ends at its shifted last cell.** -/
theorem getLast?_shear : ∀ L : List Pt, (shear L).getLast? = L.getLast?.map shP
  | [] => rfl
  | a :: rest => getLast?_shearGo rest a

/-- **Every corner of an aligned polyline is one of its cells.** -/
theorem corner_mem_polyline : ∀ xs : List Pt, List.IsChain Aligned xs → ∀ c ∈ xs,
    c ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline xs
  | [], _, c, hc => by simp at hc
  | [a], _, c, hc => by
    change c ∈ [a]
    exact hc
  | a :: b :: rest, h, c, hc => by
    obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp h
    have hb : b ∈ a :: Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b :=
      List.mem_of_getLast? (axisSegment_last a b hab)
    have hpl : Tile.Construction.Passes.Fan.StructuralGuide.polyline (b :: rest) =
        b :: (Tile.Construction.Passes.Fan.StructuralGuide.polyline (b :: rest)).drop 1 := by
      cases rest <;> rfl
    change c ∈ (a :: Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b) ++
      (Tile.Construction.Passes.Fan.StructuralGuide.polyline (b :: rest)).drop 1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact List.mem_append_left _ (List.mem_cons.mpr (Or.inl rfl))
    · have ih := corner_mem_polyline (b :: rest) hr c hc
      rw [hpl] at ih
      rcases List.mem_cons.mp ih with rfl | ih
      · exact List.mem_append_left _ hb
      · exact List.mem_append_right _ ih

/-- A corner of an aligned polyline, shifted, is a cell of the sheared polyline. -/
theorem shP_corner_mem {xs : List Pt} (h : List.IsChain Aligned xs) {c : Pt} (hc : c ∈ xs) :
    shP c ∈ shear (Tile.Construction.Passes.Fan.StructuralGuide.polyline xs) :=
  mem_shear (corner_mem_polyline xs h c hc)

/-- The cells of the reset tail and its fork: the sheared tail polyline and the fork. -/
theorem TR_cells : TR.map cellR =
    shear (Tile.Construction.Passes.Fan.StructuralGuide.polyline
        Tile.Construction.Passes.Lift.Lift1RouteJ.tailCR ++ [(31, 8, 5)]) := by
  rw [← annotateR_cells (31, 1, 0) TR]
  exact Tile.Construction.Passes.Lift.Lift1RouteJ.eT_cells

/-- The cells of the lower path: its sheared polyline. -/
theorem LoR_cells (first : Bool) :
    (LoR first).map cellR =
      shear (Tile.Construction.Passes.Fan.StructuralGuide.polyline (lowerCorners 31 0 first)) := by
  rw [← annotateR_cells (31, 8, 5) (LoR first)]
  exact Tile.Construction.Passes.Lift.Lift1RouteJ.eLo_cells first

/-- The cells of the head: its sheared polyline. -/
theorem HR_cells :
    HR.map cellR = shear (Tile.Construction.Passes.Fan.StructuralGuide.polyline
        (headCorners (-1) 0)) := by
  rw [← annotateR_cells (-1, 8, 5) HR]
  exact Tile.Construction.Passes.Lift.Lift1RouteJ.eH_cells

/-- **The reset tail ends at its fork `(31,8,5)`.** -/
theorem TR_last : (TR.map cellR).getLast? = some (31, 8, 5) := by
  rw [TR_cells, getLast?_shear,
    getLast?_append_some (l₂ := [((31 : ℤ), (8 : ℤ), (5 : ℤ))]) rfl]
  decide

/-- **A segment ends at its middle fork `(-1,8,5)`** (the last cell of the west chain). -/
theorem seg_last (east : Bool) : ((LoR east ++ WR).map cellR).getLast? = some (-1, 8, 5) := by
  rw [List.map_append, WR, List.map_append]
  exact getLast?_append_some (getLast?_append_some (by rfl))

/-- **The head ends at `(-1,18,7)`**: its last corner `(-1,18,0)`, shifted. -/
theorem HR_last : (HR.map cellR).getLast? = some (-1, 18, 7) := by
  rw [HR_cells, getLast?_shear,
    polyline_last _ (isChain_of_alignedB (headCorners (-1) 0) (by decide))]
  decide

/-- A corner of the head, shifted, is a head cell. -/
theorem HR_corner {c : Pt} (hc : c ∈ headCorners (-1) 0) : shP c ∈ HR.map cellR := by
  rw [HR_cells]
  exact shP_corner_mem (isChain_of_alignedB (headCorners (-1) 0) (by decide)) hc

/-- A corner of the lower path, shifted, is a cell of the lower path. -/
theorem LoR_corner (first : Bool) {c : Pt} (hc : c ∈ lowerCorners 31 0 first) :
    shP c ∈ (LoR first).map cellR := by
  rw [LoR_cells]
  exact shP_corner_mem (isChain_of_alignedB (lowerCorners 31 0 first) (by cases first <;> decide))
    hc

/-- The head's corner `(-1,25,4)`, shifted to `(-1,25,11)`, is a head cell. -/
theorem HR_guard : ((-1 : ℤ), (25 : ℤ), (11 : ℤ)) ∈ HR.map cellR := by
  have h := HR_corner (c := ((-1 : ℤ), (25 : ℤ), (4 : ℤ))) (by decide)
  have e : shP ((-1 : ℤ), (25 : ℤ), (4 : ℤ)) = ((-1 : ℤ), (25 : ℤ), (11 : ℤ)) := by decide
  rwa [e] at h

/-- The first lower path starts at its first corner `(31,8,4)` (below the cut). -/
theorem LoR_start : ((31 : ℤ), (8 : ℤ), (4 : ℤ)) ∈ (LoR true).map cellR := by
  have h := LoR_corner true (c := ((31 : ℤ), (8 : ℤ), (4 : ℤ))) (by decide)
  have e : shP ((31 : ℤ), (8 : ℤ), (4 : ℤ)) = ((31 : ℤ), (8 : ℤ), (4 : ℤ)) := by decide
  rwa [e] at h

/-- The lower path's marker corner `(31, y, z)` (`y, z = 18, 1` for the first segment, else
`19, 0`), shifted, is a cell of the lower path. -/
theorem LoR_marker (first : Bool) :
    shP (31, (if first then 18 else 19 : ℤ), (if first then 1 else 0 : ℤ)) ∈
      (LoR first).map cellR :=
  LoR_corner first (by cases first <;> decide)

/-! ## No repeated cell, and the pieces apart

The block cells `Tile.Construction.Passes.Lift.Lift1RouteJ.cT`, `cS f`, `cH` are the cells of `TR`,
`LoR f ++ WR` and `HR` with the LU cell `(-1,18,8)` (`cT_eq`, `cS_eq`, `cH_eq`), so their bounded
facts `Tile.Construction.Passes.Lift.Lift1RouteJ.geo` (no repeated cell; segment cells west of `x =
0` on the row `(8,5)`, east of `x = 31` off it; head cells off the segments) are facts of the FUP
pieces.  The segment and the reset tail are apart by their boxes (`seg_TR_apart`, one box check). -/

open Tile.Geometry.Segments (nodup_append_single apart_of_covers covers_single)

theorem cT_eq : Tile.Construction.Passes.Lift.Lift1RouteJ.cT = TR.map cellR :=
    annotateR_cells (31, 1, 0) TR

theorem cS_eq (f : Bool) : Tile.Construction.Passes.Lift.Lift1RouteJ.cS f =
    (LoR f ++ WR).map cellR := by
  show (Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (31, 8, 5) (LoR f) ++
      Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (30, 8, 5) WR).map
    Tile.Construction.Passes.Lift.Lift1RouteJ.EntR.c = _
  rw [List.map_append, annotateR_cells, annotateR_cells, List.map_append]

theorem cH_eq : Tile.Construction.Passes.Lift.Lift1RouteJ.cH = HR.map cellR ++
    [((-1 : ℤ), (18 : ℤ), (8 : ℤ))] := by
  show (Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (-1, 8, 5) HR ++
      [Tile.Construction.Passes.Lift.Lift1RouteJ.luE]).map
      Tile.Construction.Passes.Lift.Lift1RouteJ.EntR.c = _
  rw [List.map_append, annotateR_cells]
  rfl

/-- **The reset tail and the prefix exit `(31,8,4)` have no repeated cell.** -/
theorem TR_exit_nodup : (TR.map cellR ++ [((31 : ℤ), (8 : ℤ), (4 : ℤ))]).Nodup := by
  rw [← cT_eq]
  refine nodup_append_single Tile.Construction.Passes.Lift.Lift1RouteJ.geo.nT fun h => ?_
  refine (Tile.Construction.Passes.Lift.Lift1RouteJ.geo.T _ h).2.1 ?_
  rw [cS_eq, List.map_append]
  exact List.mem_append_left _ LoR_start

/-- **The head and the next LU cell `(-1,18,8)` have no repeated cell.** -/
theorem HR_lu_nodup : (HR.map cellR ++ [((-1 : ℤ), (18 : ℤ), (8 : ℤ))]).Nodup := by
  rw [← cH_eq]
  exact Tile.Construction.Passes.Lift.Lift1RouteJ.geo.nH

/-- **The head has no repeated cell.** -/
theorem HR_nodup : (HR.map cellR).Nodup :=
  (List.nodup_append.mp HR_lu_nodup).1

/-- **Segment cells are not reset-tail cells**: the segment boxes are apart from the tail boxes. -/
theorem seg_TR_apart (east : Bool) :
    ∀ c ∈ (LoR east ++ WR).map cellR, ∀ c' ∈ TR.map cellR, c ≠ c' := by
  intro c hc c' hc' he
  have h := apart_of_covers (coverSeg east) coverTR (vx := 0) (vy := 0) (vz := 0)
    (by cases east <;> decide +kernel) c hc c' hc'
  subst he
  exact h (by simp)

/-! ## The stations -/

open Tile.Construction.Passes.Lift.Lift1J (Parity MoveL ents stationL)
open Tile.Construction.Passes.Lift.Lift1StationShear (cellL annotate_cells ents_cover stBoxes)

/-- The cells of a station are covered by its sheared boxes. -/
theorem coverSt (p : Parity) (b w : Bool) :
    Covers ((stationL p b w).map cellL) (Tile.Geometry.Shear.shearBoxes (stBoxes p b w)) := by
  rw [← annotate_cells Tile.Construction.Passes.Lift.Lift1J.parentC (stationL p b w)]
  exact ents_cover p b w

/-- **A station** lies in `x ∈ [-1, 31]`. -/
theorem station_slab (p : Parity) (b w : Bool) :
    ∀ q ∈ (stationL p b w).map cellL, InReg (-1) 31 (-1) 25 (-1) 18 q :=
  region_of_covers (coverSt p b w) (by cases p <;> cases b <;> cases w <;> decide +kernel)

/-! ## Station facts

The station cells are the cells of the annotated station `Tile.Construction.Passes.Lift.Lift1J.ents
p b w`, so the kernel-checked station shapes `Tile.Construction.Passes.Lift.Lift1J.allShapes` (no
repeated cell, the exit and guard cells off the station, the `x = 31` face) are facts of the FUP
stations; the guide cell is `Tile.Construction.Passes.Lift.Lift1StationShear.ents_guide`; the
store's last cell is a corner of the store piece, lifted north and sheared; the stations are apart
from the reset tail and from the head by their boxes. -/

open Tile.Construction.Passes.Lift.Lift1StationShear (ents_guide ents_shear cells_eq rawStore_cells
  storeC termC)
open Tile.Geometry.Shear (nsP)

/-- A station cell is the cell of an annotated station entry. -/
theorem station_ent {p : Parity} {b w : Bool} {q : Pt} (hq : q ∈ (stationL p b w).map cellL) :
    ∃ en ∈ ents p b w, en.c = q := by
  rw [← annotate_cells Tile.Construction.Passes.Lift.Lift1J.parentC (stationL p b w)] at hq
  exact List.mem_map.mp hq

/-- **A station and its exit (`(31,1,1)` nonfinal, `(31,2,0)` final) have no repeated cell.** -/
theorem station_exit_nodup (p : Parity) (b w : Bool) {c : Pt}
    (hc : c = ((31 : ℤ), (1 : ℤ), (1 : ℤ)) ∨ c = ((31 : ℤ), (2 : ℤ), (0 : ℤ))) :
    ((stationL p b w).map cellL ++ [c]).Nodup := by
  have hF := Tile.Construction.Passes.Lift.Lift1J.allShapes p b w
  rw [← annotate_cells Tile.Construction.Passes.Lift.Lift1J.parentC (stationL p b w)]
  refine nodup_append_single hF.cells fun h => ?_
  obtain ⟨en, hen, he⟩ := List.mem_map.mp h
  obtain ⟨-, h1, h2, -⟩ := hF.off en hen
  rcases hc with rfl | rfl
  · exact h1 he
  · exact h2 he

/-- **The `x = 31` face of a station**: the fork `(31,1,0)`, or `z ≥ 6` and `y ≤ 9`. -/
theorem station_hi (p : Parity) (b w : Bool) {q : Pt} (hq : q ∈ (stationL p b w).map cellL)
    (hx : q.1 = 31) : q = (31, 1, 0) ∨ (6 ≤ q.2.2 ∧ q.2.1 ≤ 9) := by
  obtain ⟨en, hen, rfl⟩ := station_ent hq
  exact ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b w).slab en hen).2.2 hx

/-- **The guide cell `(31,8,6)` is a station cell.** -/
theorem station_guide (p : Parity) (b w : Bool) :
    ((31 : ℤ), (8 : ℤ), (6 : ℤ)) ∈ (stationL p b w).map cellL := by
  obtain ⟨en, hen, he⟩ := ents_guide p b w
  rw [← annotate_cells Tile.Construction.Passes.Lift.Lift1J.parentC (stationL p b w), ← he]
  exact List.mem_map_of_mem hen

/-- The station cells are the shear of the unsheared station cells. -/
theorem station_shear (p : Parity) (b w : Bool) :
    (stationL p b w).map cellL = shear ((Tile.Construction.Passes.Lift.Lift1J.stationPieceL p b
        w).map cellL) := by
  rw [← annotate_cells Tile.Construction.Passes.Lift.Lift1J.parentC (stationL p b w)]
  exact ents_shear p b w

/-- **The store's last cell** `(2, Y, 0)` (`Y` the store row), lifted north and sheared, is a
station cell. -/
theorem station_store_end (p : Parity) (b w : Bool) :
    shP (nsP (Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY w)
      (2, Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY w, 0)) ∈
          (stationL p b w).map cellL := by
  have h1 : ((2 : ℤ), Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY w, (0 : ℤ)) ∈
      (Tile.Construction.Passes.Lift.Lift1J.rawStorePieceL p b w).map cellL := by
    rw [rawStore_cells]
    apply List.mem_append_right
    cases p <;> simp [termC]
  obtain ⟨m, hm, hmc⟩ := List.mem_map.mp h1
  have h2 : nsP (Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY w)
      (2, Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY w, 0) ∈ storeC p b w := by
    unfold storeC
    refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
    rw [hmc]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have h3 : nsP (Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY w)
      (2, Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY w, 0) ∈
        (Tile.Construction.Passes.Lift.Lift1J.stationPieceL p b w).map cellL := by
    rw [cells_eq]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ h2)))
  rw [station_shear]
  exact mem_shear h3

/-! ## The `x = -1` face of a station

Below the cut a station cell on the face `x = -1` is an unsheared cell (`z ≤ 2`, read off the
station boxes) or a bridge cell; an upward bridge lies on row `13`, and a downward bridge sits
above the target of a downward step of the unsheared station, which never lands on the face
(`station_noLoDown`: the store only climbs, and every later piece lies at `x ≥ 3`). -/

open Tile.Geometry.Shear (crossDown crossUp Step bridge_up_cells bridge_down_cells isChain_step
  isChain_of_forall isChain_flatMap nsP_side map_finRange_val)
open Tile.Construction.Passes.Lift.Lift1StationShear (chain_cells cover_cells cover_ret cover_guide
  readerC loC guideC retC startC runC preS reader_below start_below term_above storeY_ge)

/-- A box off the face `x = -1`, above row `12`, or within `z ≤ 2`. -/
def LoBox (bx : Pt × Pt) : Prop :=
  max bx.1.1 bx.2.1 < -1 ∨ -1 < min bx.1.1 bx.2.1 ∨ 12 < min bx.1.2.1 bx.2.2.1 ∨
    max bx.1.2.2 bx.2.2.2 ≤ 2

instance (bx : Pt × Pt) : Decidable (LoBox bx) := by
  unfold LoBox
  infer_instance

end Tile.Construction.Passes.Fup.Cells
