/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Lift.CopyHandoffSeams
import Tile.Construction.Passes.Lift.CopyConsistent
import Tile.Construction.Dispatch.Cube
import Tile.Construction.Passes.Out.LiftSeam
import Tile.Construction.Passes.Out.Slots

/-! Actual scheduled OUT versus the whole next LIFT pass.
The source projection retains the installed odd elbow and the +7 LIFT shear.
Only equal columns synchronize the OUT written bit with the LIFT read bit.
OUT stations, its extra and the emitted BTERM body avoid both next LIFT parts.
the source analysis/91/92/93 supply bounded local geometry and symbolic length arguments.
All original full tiles, emitted lists, chosen exit and native frames are retained.
-/
set_option autoImplicit false

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Lift.CopyConsistent

/-- Original BF source-site projection, AFTER the real odd elbow.
Only kinds are forgotten; no emitted source tile is altered. -/
private def outSites (side : Fin 4) (odd b bp : Bool) :
    List Tile.Construction.Passes.Lift.Lift1J.Pt :=
  ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp).map fun sl =>
    (sl.1 0, sl.1 1, sl.1 2)

/-- Original sheared LIFT station position template at flipped parity.
The checked station_template theorem supplies its actual-source equality. -/
private def liftSites (odd b wb : Bool) : List Tile.Construction.Passes.Lift.Lift1J.Pt :=
  Tile.Construction.Chain.LiftOutBox.liftSt (!odd) b wb

/-- The LIFT station corners: those of `Tile.Construction.Chain.ShearRule.stationTurnsD 7`, with the
TDNK store column (`x = -1` odd, `0` even), start row (`y = 3` reading `1`, `-1` reading `0`) and
store top (`y = 17` writing `1`, `19` writing `0`) written out. -/
def liftCorners (odd b w : Bool) : List (ℤ × ℤ × ℤ) :=
  let x₀ : ℤ := if odd then -1 else 0
  let ys : ℤ := if b then 3 else -1
  let top : ℤ := if w then 17 else 19
  let r : ℤ := if b then 2 else 0
  [(-1, 1, 1), (1, 1, 1), (1, 1, 0), (2, 1, 0), (2, r, 0), (1, r, 0), (1, ys, 0),
    (x₀, ys, 0), (x₀, ys, 2), (x₀, 13, 2), (x₀, 13, 9), (x₀, top, 9)] ++
  (if odd then
    [(-1, top, 8), (2, top, 8), (2, top, 7), (4, top, 7), (4, top, 10),
      (4, 20, 10), (5, 20, 10), (5, 12, 10), (5, 12, 3), (5, 1, 3), (5, 1, 0)]
  else
    [(2, top, 9), (2, top, 7), (3, top, 7)] ++ (if w then [(3, 19, 7)] else []) ++
      [(3, 19, 10), (3, 12, 10), (3, 12, 3), (3, 1, 3), (3, 1, 0)]) ++
  [(12, 1, 0), (12, 6, 0), (12, 6, 7), (31, 6, 7), (31, 9, 7), (31, 9, 6), (31, 7, 6),
    (26, 7, 6), (26, 7, 0), (26, 1, 0), (31, 1, 0)]

theorem liftCorners_eq (odd b w : Bool) :
    liftCorners odd b w = Tile.Construction.Chain.ShearRule.stationTurnsD 7 odd b w := by
  cases odd <;> cases b <;> cases w <;>
    simp [liftCorners, Tile.Construction.Chain.ShearRule.stationTurnsD,
        Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.storeX,
      Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.startY,
          Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.storeY,
      Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.guideTail]

/-- The LIFT sites are the polyline through the LIFT station corners. -/
private theorem liftSites_corners (odd b wb : Bool) :
    liftSites odd b wb = Tile.Geometry.Segments.polyline (liftCorners (!odd) b wb) := by
  unfold liftSites Tile.Construction.Chain.LiftOutBox.liftSt
  rw [liftCorners_eq]

/-- The source's installed four sides have the SAME projected site shapes.
The particular kinds and frame labels are NOT asserted equal. This is only
the original small four-shape coordinate data, including elbowed odd rows. -/
private theorem outSites_side (side : Fin 4) (odd b bp : Bool) :
    outSites side odd b bp = outSites 0 odd b bp := by
  unfold outSites
  rw [Tile.Construction.Passes.Out.OutgoingSource.cbpData_slots side odd]

/-- The already checked CBP slot box, applied to exactly this projection. -/
private theorem outSites_box (side : Fin 4) (odd b bp : Bool)
    (u : Tile.Construction.Passes.Lift.Lift1J.Pt) (hu : u ∈ outSites side odd b bp) :
    -1 ≤ u.1 ∧ u.1 ≤ 31 ∧ u.2.1 ≤ 20 := by
  obtain ⟨sl, hsl, rfl⟩ : ∃ sl ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData side
      odd).slots b bp,
      (sl.1 0, sl.1 1, sl.1 2) = u := by
    simpa only [outSites, List.mem_map] using hu
  obtain ⟨hx0,hx1,hy0,hy1,hz0,hz1⟩ :=
    Tile.Construction.Dispatch.Cube.cbp_slot_box side odd b bp hsl
  exact ⟨hx0,hx1,hy1⟩

/-- The eight LIFT templates have these axis bounds
(`Tile.Construction.Chain.LiftOutBox.liftSt_box`, read off the corners). -/
private theorem liftSites_box (odd b wb : Bool)
    (v : Tile.Construction.Passes.Lift.Lift1J.Pt) (hv : v ∈ liftSites odd b wb) :
    -1 ≤ v.1 ∧ v.1 ≤ 31 ∧ -1 ≤ v.2.1 := by
  obtain ⟨h1, h2, h3, -, -, -⟩ :=
    Tile.Construction.Chain.LiftOutBox.of_all (Tile.Construction.Chain.LiftOutBox.liftSt_box (!odd)
        b wb) hv
  exact ⟨h1, h2, h3⟩

/-- Extract only cells that could possibly participate in an OUT/LIFT
intersection under the required +17 shift. -/
private def outHigh (side : Fin 4) (odd b bp : Bool) :
    List Tile.Construction.Passes.Lift.Lift1J.Pt :=
  (outSites side odd b bp).filter (fun u => decide (16 ≤ u.2.1))

private def liftLow (odd b wb : Bool) :
    List Tile.Construction.Passes.Lift.Lift1J.Pt :=
  (liftSites odd b wb).filter (fun v => decide (v.2.1 ≤ 3))

/-- The OUT site projection is the polyline through the station corners
(`Tile.Construction.Passes.Cbp.Level.Boxes.slotPts_polyline`, odd elbow included). -/
private theorem outSites_corners (odd b bp : Bool) :
    outSites 0 odd b bp =
      Tile.Geometry.Segments.polyline (Tile.Construction.Passes.Cbp.Level.Boxes.stationCorners odd b
          bp) :=
  Tile.Construction.Passes.Cbp.Level.Boxes.slotPts_polyline odd b bp

/-- The same-column slice, on the station corners and the sheared LIFT station corners. -/
private theorem corner_same_column (odd b bp wb : Bool) :
    ((Tile.Geometry.Segments.polyline (Tile.Construction.Passes.Cbp.Level.Boxes.stationCorners odd b
        bp)).filter
      (fun u => decide (16 ≤ u.2.1))).all (fun u =>
        ((Tile.Geometry.Segments.polyline (liftCorners (!odd) bp wb)).filter
          (fun v => decide (v.2.1 ≤ 3))).all
          (fun v => decide (u ≠ (v.1,v.2.1+17,v.2.2)))) = true := by
  cases odd <;> cases b <;> cases bp <;> cases wb <;> decide +kernel

/-- The only genuinely synchronized local shape: the receiving read
bit is the previous OUT row's WRITTEN bit. LIFT write bit is arbitrary. -/
private theorem same_column_slice_check (odd b bp wb : Bool) :
    (outHigh 0 odd b bp).all (fun u => (liftLow odd bp wb).all
      (fun v => decide (u ≠ (v.1,v.2.1+17,v.2.2)))) = true := by
  unfold outHigh liftLow
  rw [outSites_corners, liftSites_corners]
  exact corner_same_column odd b bp wb

private theorem same_column_slice (odd b bp wb : Bool)
    (u v : Tile.Construction.Passes.Lift.Lift1J.Pt) (hu : u ∈ outHigh 0 odd b bp)
    (hv : v ∈ liftLow odd bp wb) :
    u ≠ (v.1,v.2.1+17,v.2.2) := by
  have h := (List.all_eq_true.mp (same_column_slice_check odd b bp wb)) u hu
  exact of_decide_eq_true ((List.all_eq_true.mp h) v hv)

/-- The neighbouring-column slice, on the station corners and the LIFT station corners. -/
private theorem corner_adjacent_column (odd b bp bLift wb right : Bool) :
    ((Tile.Geometry.Segments.polyline (Tile.Construction.Passes.Cbp.Level.Boxes.stationCorners odd b
        bp)).filter
      (fun u => decide (16 ≤ u.2.1))).all (fun u =>
        ((Tile.Geometry.Segments.polyline (liftCorners (!odd) bLift wb)).filter
          (fun v => decide (v.2.1 ≤ 3))).all
          (fun v => decide (u ≠
            (v.1+(if right then (32:Int) else -32),v.2.1+17,v.2.2)))) = true := by
  cases odd <;> cases b <;> cases bp <;> cases bLift <;>
    cases wb <;> cases right <;> decide +kernel

/-- The two neighbouring slabs are independent bits. `right` means
the LIFT column is immediately to the right (+32); left means -32.
There is no incorrect bLift=bp premise here. -/
private theorem adjacent_column_slice_check (odd b bp bLift wb right : Bool) :
    (outHigh 0 odd b bp).all (fun u => (liftLow odd bLift wb).all
      (fun v => decide (u ≠
        (v.1+(if right then (32:Int) else -32),v.2.1+17,v.2.2)))) = true := by
  unfold outHigh liftLow
  rw [outSites_corners, liftSites_corners]
  exact corner_adjacent_column odd b bp bLift wb right

private theorem adjacent_column_slice (odd b bp bLift wb right : Bool)
    (u v : Tile.Construction.Passes.Lift.Lift1J.Pt) (hu : u ∈ outHigh 0 odd b bp)
    (hv : v ∈ liftLow odd bLift wb) :
    u ≠ (v.1+(if right then (32:Int) else -32),v.2.1+17,v.2.2) := by
  have h := (List.all_eq_true.mp
    (adjacent_column_slice_check odd b bp bLift wb right)) u hu
  exact of_decide_eq_true ((List.all_eq_true.mp h) v hv)

/-- The requested complete geometry leaf: arbitrary columns and original
OUT and LIFT shape bits. Only equal columns synchronize. The full source
odd elbow is in outSites, and the original +7 LIFT shear is in liftSites. -/
theorem out_lift_station_source_disjoint
    (side : Fin 4) (odd b bp bLift wb : Bool) (c d : Nat)
    (hSync : c = d → bLift = bp)
    (u v : Tile.Construction.Passes.Lift.Lift1J.Pt)
    (hu : u ∈ outSites side odd b bp)
    (hv : v ∈ liftSites odd bLift wb) :
    ((32 * (c : Int) + u.1, u.2.1, u.2.2) : Tile.Construction.Passes.Lift.Lift1J.Pt) ≠
      ((32 * (d : Int) + v.1, v.2.1 + 17, v.2.2) : Tile.Construction.Passes.Lift.Lift1J.Pt) := by
  intro heq
  obtain ⟨huLo,huHi,huY⟩ := outSites_box side odd b bp u hu
  obtain ⟨hvLo,hvHi,hvY⟩ := liftSites_box odd bLift wb v hv
  have hx := congrArg Prod.fst heq
  have hy := congrArg (fun a : Tile.Construction.Passes.Lift.Lift1J.Pt => a.2.1) heq
  have hz := congrArg (fun a : Tile.Construction.Passes.Lift.Lift1J.Pt => a.2.2) heq
  simp only at hx hy hz
  have hn : c = d ∨ c = d + 1 ∨ d = c + 1 := by omega
  have hHigh : 16 ≤ u.2.1 := by omega
  have hLow : v.2.1 ≤ 3 := by omega
  have hu0 : u ∈ outSites 0 odd b bp := by
    simpa only [outSites_side side odd b bp] using hu
  have huS : u ∈ outHigh 0 odd b bp := by
    simp [outHigh, List.mem_filter, hu0, hHigh]
  have hvS : v ∈ liftLow odd bLift wb := by
    simp [liftLow, List.mem_filter, hv, hLow]
  rcases hn with hsame | hleft | hright
  · have hbit := hSync hsame
    subst bLift
    apply same_column_slice odd b bp wb u v huS hvS
    apply Prod.ext
    · omega
    · apply Prod.ext <;> omega
  · have hcd : (c:Int) = (d:Int)+1 := by exact_mod_cast hleft
    apply adjacent_column_slice odd b bp bLift wb false u v huS hvS
    apply Prod.ext
    · change u.1 = v.1 + (-32:Int)
      omega
    · apply Prod.ext <;> omega
  · have hdc : (d:Int) = (c:Int)+1 := by exact_mod_cast hright
    apply adjacent_column_slice odd b bp bLift wb true u v huS hvS
    apply Prod.ext
    · change u.1 = v.1 + (32:Int)
      omega
    · apply Prod.ext <;> omega

/-- Exact original source-slot projection. Its `hm` is the original
slot-membership extracted directly by List.mem_map from
SourcePiece.outStation.moves; no surrogate CBP shapes. -/
theorem out_slot_is_source_site (side : Fin 4) (odd b bp : Bool)
    (sl : Tile.Construction.Select.Select.Slot)
    (hsl : sl ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp) :
    (sl.1 0, sl.1 1, sl.1 2) ∈ outSites side odd b bp :=
  List.mem_map_of_mem hsl

/-- Keep the actual column index and read bit when locating a source
station cell. The generic mem_stations helper forgets this synchronization. -/
private theorem stationsAt_member_shape (p : Tile.Construction.Passes.Delay.Control.Parity) :
    ∀ (bits : List Bool) (st : Tile.Construction.Passes.Lift.Lft1Control.State) (i : Nat)
      (m : Tile.Construction.Passes.Out.OutgoingSource.StringMove),
      m ∈ Tile.Construction.Passes.Lift.PaintLiftStation.stationsAt p st i bits →
      ∃ (d : Fin bits.length) (wb : Bool) (v : Tile.Construction.Passes.Lift.Lift1J.Pt),
        v ∈ Tile.Construction.Chain.LiftOutBox.liftSt
            (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p) (bits[d.val]'d.isLt) wb ∧
        Tile.Construction.Passes.Lift.Lift1J.P3 m.1 = Tile.Construction.Chain.LiftOutBox.sx
            (32*((i+d.val:Nat):Int)) v := by
  intro bits
  induction bits with
  | nil => intro st i m hm; simp [Tile.Construction.Passes.Lift.PaintLiftStation.stationsAt] at hm
  | cons b bits ih =>
    intro st i m hm
    rw [Tile.Construction.Passes.Lift.PaintLiftStation.stationsAt,List.mem_append] at hm
    rcases hm with hh | ht
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hh
      refine ⟨⟨0,by simp⟩,Tile.Construction.Passes.Lift.Lft1Control.written st b,
          Tile.Construction.Passes.Lift.Lift1J.P3 q.1,?_,?_⟩
      · change Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf q ∈
          Tile.Construction.Chain.LiftOutBox.liftSt
              (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p) b
              (Tile.Construction.Passes.Lift.Lft1Control.written st b)
        rw [← Tile.Construction.Passes.Lift.PaintLiftGeom.shearedStation_cells p st b]
        exact List.mem_map_of_mem hq
      · change Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf
          (Tile.Construction.Passes.Lift.Lift1J.tx (32*(i:Int)) q) = _
        rw [Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf_tx]
        rfl
    · obtain ⟨d,wb,v,hv,he⟩ := ih (Tile.Construction.Passes.Lift.Lft1Control.step st b) (i+1) m ht
      refine ⟨⟨d.val+1,by simp only [List.length_cons]; omega⟩,wb,v,?_,?_⟩
      · simpa only [List.getElem_cons_succ] using hv
      · have hi : (i+1)+d.val = i+(d.val+1) := by omega
        simpa only [hi] using he

end Tile.Construction.Passes.Out.LiftConsistent
namespace Tile.Construction.Passes.Out.LiftConsistent.LiftRoute
open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Chain.LiftOutBox

/-! Only the actually selected CBP four station shapes, for all four
    sides and both parities. No control-state/table/stock enumeration. -/
private theorem slots_east_boundary {D : Tile.Construction.Select.Select.Data} (hW : D.WF)
    (b bp : Bool) (slot : Tile.Construction.Select.Select.Slot)
    (hs : slot ∈ D.slots b bp) (hx : slot.1 0 = 31) :
    slot.1 1 = 1 ∨ 6 ≤ slot.1 2 := by
  have h := List.all_eq_true.mp (hW.geometry b bp) slot hs
  simp only [Tile.Construction.Select.Select.Data.geomB,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at h
  rcases h.2 with (hne | hf) | hz
  · exact False.elim (hne hx)
  · exact Or.inl (by rw [hf]; rfl)
  · exact Or.inr hz

/-- The installed odd elbow only raises z; it preserves the low-y fork
alternative or the high-z alternative of the original source geometry. -/
private theorem cbp_east_boundary (side : Fin 4) (odd b bp : Bool)
    (slot : Tile.Construction.Select.Select.Slot)
    (hs : slot ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp)
    (hx : slot.1 0 = 31) : slot.1 1 = 1 ∨ 6 ≤ slot.1 2 := by
  cases odd with
  | false =>
    exact slots_east_boundary (Tile.Construction.Passes.Cbp.StationLinks.even_wf side) b bp slot hs
        hx
  | true =>
    obtain ⟨v,hv,he⟩ := Tile.Construction.Dispatch.Cube.mem_elbowSlots
      ((Tile.Construction.Family.Select.oddData side).slots b bp) slot hs
    have hvx : v.1 0 = 31 := by
      rcases he with he | he
      · simpa only [he] using hx
      · simpa [he,Pi.add_apply,Tile.Construction.Select.Select.pos] using hx
    rcases slots_east_boundary (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side) b bp v hv hvx
        with hy | hz
    · left
      rcases he with he | he <;> rw [he] <;>
        simp [Pi.add_apply,Tile.Construction.Select.Select.pos,hy]
    · right
      rcases he with he | he
      · simpa only [he] using hz
      · rw [he]
        change 6 ≤ v.1 2 + 1
        omega

/-! Frame translation of the true next LIFT frame. -/
private theorem lift_frame_place (f : NativeFrame)
    (u : Position 3) :
    (f.shift (pos 0 17 0)).place u =
      f.place ((pos 0 17 0) + u) :=
  Tile.Construction.Dispatch.Cube.shift_place f (pos 0 17 0) u

private theorem place_inj (f : NativeFrame) :
    Function.Injective f.place := by
  intro a b h
  apply QuarterTurn.rotatePosition_injective
    (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel h

/-! Exact position of an OUT original slot in its station column. -/
private theorem out_slot_position (side : Fin 4) (odd b bp : Bool)
    (L : Nat) (c : Fin L)
    (slot : Tile.Construction.Select.Select.Slot)
    (hs : slot ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp) :
    let q := Position.translate
      (cbpStationOrigin side odd L c.val) slot.1
    q 0 = 32 * (c.val : Int) + slot.1 0 ∧
    q 1 = slot.1 1 := by
  have hcol : cbpStationOrigin side odd L c.val =
      ![32 * (c.val : Int),0,0] := by
    rw [cbpStationOrigin_eq]
    exact Tile.Construction.Dispatch.Cube.columnOrigin_coords L c.val c.isLt
  simp only [hcol, Position.translate_apply]
  constructor <;> simp

/-! The canonical routeR has EXACTLY the sheared original route source
    positions; the temporary final LU is not part of routeR. -/
private theorem routeR_position_member (L : Nat)
    (hL : 1 ≤ L) (r : Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR)
    (hr : r ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.routeR L) :
    Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf r ∈
      Tile.Construction.Chain.LiftOutBox.route
        (liftPre false) (liftSegE false) (liftSegW false)
        (liftHead false) L := by
  rw [← Tile.Construction.Passes.Lift.PaintLiftGeom.route_cells false L hL]
  exact List.mem_map_of_mem hr

/-! The only bounded source geometry comparison needed for this turn.
    c is a true source Fin L, not a fabricated arbitrary column index.
    No assumptions about output bits, table states or choice rows. -/
theorem original_out_slot_vs_lift_routeR
    (side : Fin 4) (odd b bp : Bool)
    (L : Nat) (c : Fin L)
    (slot : Tile.Construction.Select.Select.Slot)
    (hs : slot ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp)
    (r : Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR)
    (hr : r ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.routeR L) :
    Position.translate (cbpStationOrigin side odd L c.val) slot.1 ≠
      pos 0 17 0 + r.1 := by
  intro heq
  obtain ⟨xlo,xhi,ylo,yhi,zlo,zhi⟩ :=
    Tile.Construction.Dispatch.Cube.cbp_slot_box side odd b bp hs
  have hL : 1 ≤ L := Nat.lt_of_le_of_lt (Nat.zero_le c.val) c.isLt
  have hxcol := (out_slot_position side odd b bp L c slot hs).1
  have hycol := (out_slot_position side odd b bp L c slot hs).2
  have hx :
      32*(c.val : Int) + slot.1 0 = r.1 0 := by
    have h := congrFun heq (0 : Fin 3)
    rw [cbpStationOrigin_eq,Tile.Construction.Dispatch.Cube.columnOrigin_coords L c.val c.isLt] at h
    simpa [Position.translate_apply,Pi.add_apply,pos] using h
  have hy : slot.1 1 = 17 + r.1 1 := by
    have h := congrFun heq (1 : Fin 3)
    rw [cbpStationOrigin_eq,Tile.Construction.Dispatch.Cube.columnOrigin_coords L c.val c.isLt] at h
    simpa [Position.translate_apply,Pi.add_apply,pos] using h
  have hz : slot.1 2 = r.1 2 := by
    have h := congrFun heq (2 : Fin 3)
    rw [cbpStationOrigin_eq,Tile.Construction.Dispatch.Cube.columnOrigin_coords L c.val c.isLt] at h
    simpa [Position.translate_apply,pos,Pi.add_apply] using h
  have hr0 := routeR_position_member L hL r hr
  rcases Tile.Construction.Chain.LiftOutBox.mem_route hr0 with
      ⟨q,hq,hrq⟩ | ⟨q,hq,hrq⟩ |
      ⟨k,hk,q,hq,hrq⟩ | ⟨q,hq,hrq⟩
  · -- Only the initial tail has y potentially below 8.
    obtain ⟨hqxlo,hqxhi,hqylo,hqyhi,_,_⟩ :=
      Tile.Construction.Chain.LiftOutBox.of_all (Tile.Construction.Chain.LiftOutBox.liftPre_box
          false) hq
    have hrx : r.1 0 = 32*(L : Int)-1 + q.1 := by
      have h := congrArg (fun a : Tile.Construction.Model.Scale.Pt => a.1) hrq
      simpa [Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf,
          Tile.Construction.Passes.Lift.Lift1J.P3,
        Tile.Construction.Chain.LiftOutBox.sx,add_comm] using h
    have hry : r.1 1 = q.2.1 := by
      have h := congrArg (fun a : Tile.Construction.Model.Scale.Pt => a.2.1) hrq
      simpa [Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf,
          Tile.Construction.Passes.Lift.Lift1J.P3,
        Tile.Construction.Chain.LiftOutBox.sx] using h
    have hcL : (c.val : Int) + 1 ≤ (L : Int) := by
      exact_mod_cast Nat.succ_le_of_lt c.isLt
    have hs31 : slot.1 0 = 31 := by omega
    have hrz : r.1 2 = q.2.2 := by
      have h := congrArg (fun a : Tile.Construction.Model.Scale.Pt => a.2.2) hrq
      simpa [Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf,
          Tile.Construction.Passes.Lift.Lift1J.P3,Tile.Construction.Chain.LiftOutBox.sx] using h
    rcases cbp_east_boundary side odd b bp slot hs hs31 with hsy | hsz
    · omega
    · omega
  · -- The east reset segment begins at y=8; shifted y>=25.
    have hqy := (Tile.Construction.Chain.LiftOutBox.of_all
      (Tile.Construction.Chain.LiftOutBox.liftSegE_box false) hq).2.2.1
    have hry : r.1 1 = q.2.1 := by
      have h := congrArg (fun a : Tile.Construction.Model.Scale.Pt => a.2.1) hrq
      simpa [Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf,
          Tile.Construction.Passes.Lift.Lift1J.P3,
        Tile.Construction.Chain.LiftOutBox.sx] using h
    omega
  · -- Every middle segment likewise has y>=8, regardless of its index k.
    have hqy := (Tile.Construction.Chain.LiftOutBox.of_all
      (Tile.Construction.Chain.LiftOutBox.liftSegW_box false) hq).2.2.1
    have hry : r.1 1 = q.2.1 := by
      have h := congrArg (fun a : Tile.Construction.Model.Scale.Pt => a.2.1) hrq
      simpa [Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf,
          Tile.Construction.Passes.Lift.Lift1J.P3,
        Tile.Construction.Chain.LiftOutBox.sx] using h
    omega
  · -- The actual sheared head is also entirely above the OUT stations.
    have hqy := (Tile.Construction.Chain.LiftOutBox.of_all
      (Tile.Construction.Chain.LiftOutBox.liftHead_box false) hq).2.2.1
    have hry : r.1 1 = q.2.1 := by
      have h := congrArg (fun a : Tile.Construction.Model.Scale.Pt => a.2.1) hrq
      simpa [Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf,
          Tile.Construction.Passes.Lift.Lift1J.P3,
        Tile.Construction.Chain.LiftOutBox.sx] using h
    omega

/-! The real next word: BTERM writes the actual output of the exit
    path. This is NOT an independent freely chosen LIFT word. -/
private def nextWord (w : WordVersion) (side : Fin 4)
    (odd : Bool) (ex : OutExit w side odd) : WordVersion :=
  w.write ((SourcePiece.bterm w side odd ex).output)

private theorem nextWord_length (w : WordVersion) (side : Fin 4)
    (odd : Bool) (ex : OutExit w side odd) :
    (nextWord w side odd ex).bits.length = w.bits.length := by
  have hl := Tile.Construction.Select.Tail.output_length (Tile.Construction.Arm.Passes.toCbp ex)
  simpa [nextWord,WordVersion.write,SourcePiece.output,
    Tile.Construction.Arm.Passes.toCbp,
        Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.output]
    using hl

/-! The original LIFT route is this source list, and the outer renderer
    maps each WHOLE six-face tile without altering its source coordinate. -/
private def emittedLiftRoute (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) (f : NativeFrame) :
    List StringMove :=
  (Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
    (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p key w.bits.length)).map
       (fun m => (m.1, plainTile f.turn m.2))

private theorem emittedLiftRoute_in_actual_source
    (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Engine.finalState .lift1 w.bits) = some key)
    (f : NativeFrame) (hw : w.bits ≠ [])
    (m : StringMove)
    (hm : m ∈ emittedLiftRoute w p key f) :
    m ∈ (SourcePiece.lift1 w p key live).moves f.turn := by
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hm
  change m ∈ (Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p key w.bits).map
      (fun q => (q.1,plainTile f.turn q.2))
  rw [Tile.Construction.Passes.Lift.PaintLiftPass.lift1_pass_eq p key w.bits hw]
  apply List.mem_map.mpr
  exact ⟨r,List.mem_append.mpr (Or.inr hr),he⟩

/-! EXACT original OUT station / LIFT route consumer.
    The only key hypothesis is the constructor's native LIFT live witness.
    The word is the actual BTERM handoff word; p is flipped from OUT odd.
    Full rendered tile data are retained in both mOut and mLift. -/
theorem actual_outStation_nextLift_route_disjoint
    (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd)
    (c : Fin w.bits.length) (f : NativeFrame)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
       (Engine.finalState .lift1
         (nextWord w side odd ex).bits) = some key)
    (mOut mLift : StringMove)
    (hOut : mOut ∈
      (SourcePiece.outStation w side odd c
        (Tile.Construction.Arm.Passes.outTrace ex c)).moves f.turn)
    (hLift : mLift ∈ emittedLiftRoute
        (nextWord w side odd ex)
        (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)) key
        (f.shift (pos 0 17 0))) :
    mLift ∈
        (SourcePiece.lift1 (nextWord w side odd ex)
          (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)) key live).moves
            (f.shift (pos 0 17 0)).turn ∧
      f.place mOut.1 ≠ (f.shift (pos 0 17 0)).place mLift.1 := by
  let v := nextWord w side odd ex
  let p := Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)
  have hlen : v.bits.length = w.bits.length :=
    nextWord_length w side odd ex
  have hnonempty : v.bits ≠ [] := by
    intro hz
    have hc := c.isLt
    rw [hz] at hlen
    simp at hlen
    omega
  refine ⟨emittedLiftRoute_in_actual_source v p key live
    (f.shift (pos 0 17 0)) hnonempty mLift hLift,?_⟩
  intro hcollision
  have hsource : mOut ∈
      ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots
        (Tile.Construction.Arm.Passes.outTrace ex c).row.b
        (Tile.Construction.Arm.Passes.outTrace ex c).row.bp).map
          (fun slot =>
            (Position.translate (cbpStationOrigin side odd w.bits.length c.val) slot.1,
             Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
                 side)
               (GlueLift.liftTile
                 (fun lab => Tile.Construction.Family.SelectSpelling.spell side (odd,lab))
                 ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).tile slot.2.1
                   (Tile.Construction.Arm.Passes.outTrace ex c).row)))) := by
    simpa only [SourcePiece.moves] using hOut
  obtain ⟨slot,hslot,hslotEq⟩ := List.mem_map.mp hsource
  have hOutPos :
      mOut.1 =
        Position.translate (cbpStationOrigin side odd w.bits.length c.val)
          slot.1 := congrArg Prod.fst hslotEq.symm
  obtain ⟨src,hsrc,hsrcEq⟩ := List.mem_map.mp hLift
  have hLiftPos : mLift.1 = src.1 := by
    cases hsrcEq
    rfl
  have hroute :
      src ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
        (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p key w.bits.length) := by
    change src ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
      (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p key v.bits.length) at hsrc
    simpa only [hlen] using hsrc
  rw [Tile.Construction.Passes.Lift.Lift1RouteJ.shearedRoute_eq p key w.bits.length
      (Nat.lt_of_le_of_lt (Nat.zero_le c.val) c.isLt)] at hroute
  obtain ⟨r,hr,hrEq⟩ := List.mem_map.mp hroute
  have hRoutePos : src.1 = r.1 :=
    congrArg Prod.fst hrEq.symm
  have hlocal :
      Position.translate (cbpStationOrigin side odd w.bits.length c.val)
        slot.1 = pos 0 17 0 + r.1 := by
    apply place_inj f
    calc
      f.place
        (Position.translate (cbpStationOrigin side odd w.bits.length c.val)
          slot.1) = f.place mOut.1 := by rw [hOutPos]
      _ = (f.shift (pos 0 17 0)).place mLift.1 := hcollision
      _ = f.place (pos 0 17 0 + r.1) := by
        rw [lift_frame_place,hLiftPos,hRoutePos]
  exact original_out_slot_vs_lift_routeR side odd
    (Tile.Construction.Arm.Passes.outTrace ex c).row.b
    (Tile.Construction.Arm.Passes.outTrace ex c).row.bp
    w.bits.length c slot hslot r hr hlocal

#check @original_out_slot_vs_lift_routeR
#print axioms original_out_slot_vs_lift_routeR
#check @actual_outStation_nextLift_route_disjoint
#print axioms actual_outStation_nextLift_route_disjoint
end Tile.Construction.Passes.Out.LiftConsistent.LiftRoute
namespace Tile.Construction.Passes.Out.LiftConsistent
open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece
    StringMove plainTile)

private def emittedLiftStations (w : WordVersion) (p :
    Tile.Construction.Passes.Delay.Control.Parity)
    (f : NativeFrame) : List StringMove :=
  (Tile.Construction.Passes.Lift.PaintLiftStation.stationsAt p
      Tile.Construction.Passes.Lift.Lft1Control.initial 0 w.bits).map
    (fun m => (m.1,plainTile f.turn m.2))

/-- Actual OUT slots and the next word's actual LIFT station prefix.
The only bit synchronization used comes from this same exit's colTrace. -/
theorem actual_outStation_nextLift_stations_disjoint
    (w : WordVersion) (side : Fin 4) (odd : Bool) (ex : OutExit w side odd)
    (c : Fin w.bits.length) (f : NativeFrame) (mOut mLift : StringMove)
    (hOut : mOut ∈ (SourcePiece.outStation w side odd c
      (Tile.Construction.Arm.Passes.outTrace ex c)).moves f.turn)
    (hLift : mLift ∈ emittedLiftStations (LiftRoute.nextWord w side odd ex)
      (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)) (f.shift (pos 0 17 0))) :
    f.place mOut.1 ≠ (f.shift (pos 0 17 0)).place mLift.1 := by
  let p := Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)
  simp only [SourcePiece.moves] at hOut
  obtain ⟨slot,hslot,hslotEq⟩ := List.mem_map.mp hOut
  have hOutPos : mOut.1 = Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd w.bits.length c.val)
          slot.1 := by
    exact congrArg (fun a : StringMove => a.1) hslotEq.symm
  change mLift ∈ (Tile.Construction.Passes.Lift.PaintLiftStation.stationsAt p
      Tile.Construction.Passes.Lift.Lft1Control.initial 0
    (Tile.Construction.Arm.Passes.toCbp ex).output).map
      (fun m => (m.1,plainTile (f.shift (pos 0 17 0)).turn m.2)) at hLift
  obtain ⟨src,hsrc,hsrcEq⟩ := List.mem_map.mp hLift
  have hLiftPos : mLift.1 = src.1 := by
    cases hsrcEq
    rfl
  obtain ⟨d,wb,v,hv,hshape⟩ := stationsAt_member_shape p
    (Tile.Construction.Arm.Passes.toCbp ex).output Tile.Construction.Passes.Lift.Lft1Control.initial
        0 src hsrc
  have hpar : Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p = !odd := by cases odd <;> rfl
  have hv' : v ∈ liftSites odd ((Tile.Construction.Arm.Passes.toCbp ex).output[d.val]'d.isLt)
      wb := by
    simpa only [liftSites,hpar] using hv
  have hSync : c.val = d.val →
      (Tile.Construction.Arm.Passes.toCbp ex).output[d.val]'d.isLt =
        (Tile.Construction.Arm.Passes.outTrace ex c).row.bp := by
    intro hcd
    have hb := Tile.Construction.Select.Tail.colTrace_bp (Tile.Construction.Arm.Passes.toCbp ex)
        c.val c.isLt
    calc
      (Tile.Construction.Arm.Passes.toCbp ex).output[d.val]'d.isLt =
          (Tile.Construction.Arm.Passes.toCbp ex).output[c.val]'(by
            rw [Tile.Construction.Select.Tail.output_length]; exact c.isLt) := by
        congr 1
        exact hcd.symm
      _ = (Tile.Construction.Arm.Passes.outTrace ex c).row.bp := hb.symm
  intro he
  have hlocal : Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd w.bits.length c.val)
          slot.1 =
      pos 0 17 0 + src.1 := by
    apply LiftRoute.place_inj f
    calc
      f.place (Position.translate
          (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd w.bits.length
              c.val) slot.1) =
          f.place mOut.1 := by rw [hOutPos]
      _ = (f.shift (pos 0 17 0)).place mLift.1 := he
      _ = f.place (pos 0 17 0 + src.1) := by
        rw [Tile.Construction.Tower.PredSeams.frame_shift_place,hLiftPos]
  rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq,
    Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ c.isLt] at hlocal
  have hx := congrFun hlocal (0 : Fin 3)
  have hy := congrFun hlocal (1 : Fin 3)
  have hz := congrFun hlocal (2 : Fin 3)
  simp [Position.translate_apply,Pi.add_apply,pos] at hx hy hz
  have h0 := congrArg Prod.fst hshape
  have h1 := congrArg (fun a : Tile.Construction.Passes.Lift.Lift1J.Pt => a.2.1) hshape
  have h2 := congrArg (fun a : Tile.Construction.Passes.Lift.Lift1J.Pt => a.2.2) hshape
  simp [Tile.Construction.Passes.Lift.Lift1J.P3,Tile.Construction.Chain.LiftOutBox.sx] at h0 h1 h2
  apply out_lift_station_source_disjoint side odd (Tile.Construction.Arm.Passes.outTrace ex c).row.b
    (Tile.Construction.Arm.Passes.outTrace ex c).row.bp _ wb c.val d.val hSync
    (Tile.Construction.Passes.Lift.Lift1J.P3 slot.1) v (out_slot_is_source_site _ _ _ _ slot hslot)
        hv'
  apply Prod.ext
  · simp only [Tile.Construction.Passes.Lift.Lift1J.P3]
    omega
  · apply Prod.ext <;> simp only [Tile.Construction.Passes.Lift.Lift1J.P3] <;> omega

private theorem lift_piece_parts (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1 w.bits)=some key)
    (f : NativeFrame) (hw : w.bits ≠ []) :
    (SourcePiece.lift1 w p key live).moves f.turn =
      emittedLiftStations w p f ++ LiftRoute.emittedLiftRoute w p key f := by
  simp only [SourcePiece.moves,emittedLiftStations,LiftRoute.emittedLiftRoute,
    Tile.Construction.Passes.Lift.PaintLiftPass.lift1_pass_eq p key w.bits hw,List.map_append]

/-- Both source parts together are the whole actually emitted LIFT piece. -/
theorem actual_outStation_nextLift_piece_ne
    (w : WordVersion) (side : Fin 4) (odd : Bool) (ex : OutExit w side odd)
    (c : Fin w.bits.length) (f : NativeFrame)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1
      (LiftRoute.nextWord w side odd ex).bits)=some key)
    (mOut mLift : StringMove)
    (hOut : mOut ∈ (SourcePiece.outStation w side odd c
      (Tile.Construction.Arm.Passes.outTrace ex c)).moves f.turn)
    (hLift : mLift ∈ (SourcePiece.lift1 (LiftRoute.nextWord w side odd ex)
      (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)) key live).moves
        (f.shift (pos 0 17 0)).turn) :
    f.place mOut.1 ≠ (f.shift (pos 0 17 0)).place mLift.1 := by
  have hw : (LiftRoute.nextWord w side odd ex).bits ≠ [] := by
    intro hz
    have hl := LiftRoute.nextWord_length w side odd ex
    rw [hz] at hl
    simp only [List.length_nil] at hl
    have hc := c.isLt
    omega
  rw [lift_piece_parts _ _ key live _ hw] at hLift
  rcases List.mem_append.mp hLift with hs | hr
  · exact actual_outStation_nextLift_stations_disjoint w side odd ex c f mOut mLift hOut hs
  · exact (LiftRoute.actual_outStation_nextLift_route_disjoint
      w side odd ex c f key live mOut mLift hOut hr).2

/-- Original scheduled OUT supplies its own selected exit and actual
next LIFT key. The complete OUT station prefix is disjoint from the whole
actual next pass, with original full moves and frames. -/
theorem out_stations_next_lift_at
    {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root} {bay : Fin 3}
        {s idx i : Nat}
    (w : WordVersion) (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.out side odd⟩ f)
    (ctx' : Tile.Construction.Passes.Out.OutgoingSource.RunContext) (f' : NativeFrame)
    (hnext : Tile.Construction.Arm.Passes.passNext ⟨w,.out side odd⟩ f=some (.outgoing ctx' f')) :
    ∃ ex : OutExit w side odd,
      ctx'=⟨LiftRoute.nextWord w side odd ex,.lift1
          (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd))⟩ ∧
      f'=f.shift (pos 0 17 0) ∧
      ((Tile.Construction.Arm.Passes.passPieces ⟨w,.out side odd⟩).flatMap fun P =>
        Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)) =
        ((List.finRange w.bits.length).flatMap fun c =>
          Tile.Construction.Intake.DeliveryMoves.placed f ((SourcePiece.outStation w side odd c
            (Tile.Construction.Arm.Passes.outTrace ex c)).moves f.turn)) ++
        Tile.Construction.Intake.DeliveryMoves.placed f ((SourcePiece.outExtra w side odd ex).moves
            f.turn) ++
        Tile.Construction.Intake.DeliveryMoves.placed f ((SourcePiece.bterm w side odd ex).moves
            f.turn) ∧
      List.Disjoint
        (((List.finRange w.bits.length).flatMap fun c =>
          Tile.Construction.Intake.DeliveryMoves.placed f ((SourcePiece.outStation w side odd c
            (Tile.Construction.Arm.Passes.outTrace ex c)).moves f.turn)).map Prod.fst)
        (((Tile.Construction.Arm.Passes.passPieces ctx').flatMap fun P =>
          Tile.Construction.Intake.DeliveryMoves.placed f' (P.moves f'.turn)).map Prod.fst) := by
  classical
  by_cases he : Nonempty (OutExit w side odd)
  · let ex := Classical.choice he
    have hl : (Tile.Construction.Arm.Passes.passPieces ⟨w,.out side odd⟩).getLast?=
        some (SourcePiece.bterm w side odd ex) := by
      simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.outPieces,
          dif_pos he,
        List.getLast?_append,List.getLast?_cons_cons,List.getLast?_singleton,Option.some_or] <;> rfl
    have hhand : (SourcePiece.bterm w side odd ex).handoff f=some (.outgoing ctx' f') := by
      simpa only [Tile.Construction.Arm.Passes.passNext,hl,Option.bind_some] using hnext
    obtain ⟨idx',i',-,hA'⟩ := Tile.Construction.Arm.Passes.adv_at hcb hA hhand
    have hshape : ctx'=⟨LiftRoute.nextWord w side odd ex,
        .lift1 (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd))⟩ ∧
            f'=f.shift (pos 0 17 0) := by
      simpa only [SourcePiece.handoff,LiftRoute.nextWord,Option.some.injEq,
        Tile.Construction.Passes.Out.OutgoingSource.HandoffTarget.outgoing.injEq] using hhand.symm
    obtain ⟨rfl,rfl⟩ := hshape
    refine ⟨ex,rfl,rfl,?_,?_⟩
    · simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.outPieces,
        dif_pos he,
        List.flatMap_append,List.flatMap_map,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.append_assoc]
      rfl
    · have hex := Tile.Construction.Passes.Lift.CopyHandoffSeams.lift1_key_of_at _ _ _ hcb hA'
      let key := hex.choose
      have hp : Tile.Construction.Arm.Passes.passPieces
          ⟨LiftRoute.nextWord w side odd ex,.lift1
              (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd))⟩ =
          [SourcePiece.lift1 (LiftRoute.nextWord w side odd ex)
            (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)) key hex.choose_spec] := by
        simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.liftPieces,
            dif_pos hex] <;> rfl
      rw [hp]
      simp only [List.flatMap_singleton]
      intro x hx hy
      rw [List.map_flatMap] at hx
      obtain ⟨c,hc,hcx⟩ := List.mem_flatMap.mp hx
      simp only [Tile.Construction.Intake.DeliveryMoves.placed,List.map_map,Function.comp_def]
          at hcx hy
      obtain ⟨a,ha,hax⟩ := List.mem_map.mp hcx
      obtain ⟨b,hb,hbx⟩ := List.mem_map.mp hy
      exact actual_outStation_nextLift_piece_ne w side odd ex c f key hex.choose_spec
        a b ha hb (hax.trans hbx.symm)
  · have hz : Tile.Construction.Arm.Passes.passNext ⟨w,.out side odd⟩ f=none := by
      simp only [Tile.Construction.Arm.Passes.passNext,Tile.Construction.Arm.Passes.passPieces,
          Tile.Construction.Arm.Passes.outPieces,
        dif_neg he,List.getLast?_nil,Option.bind_none]
    rw [hz] at hnext
    cases hnext

end Tile.Construction.Passes.Out.LiftConsistent
namespace Tile.Construction.Passes.Out.LiftConsistent.BtermRoute
open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Lift.CopyConsistent
open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece
    StringMove plainTile)

open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headC cellsM mem_segsC)
open Tile.Construction.Passes.Lift.Lift1RouteJ (cT cS cH sh32 cellsR)
open Tile.Checker.TreeStock (pos)

/-! ONLY fixed source blocks. All lengths remain symbolic. -/

/-- BTERM tail has no possible cell at shifted-LIFT height. -/
private theorem out_tail_y :
    ∀ q ∈ tailC, q.2.1 ≤ 8 := by decide

private theorem out_first_y :
    ∀ q ∈ segC .first, q.2.1 ≤ 18 := by decide

private theorem out_middle_yx :
    ∀ q ∈ segC .middle, q.2.1 ≤ 19 ∧ q.1 ≤ 1 := by
  decide

/-- The exact y25 tip of the 51-role BTERM head, not a y-box assumption.
headC also contains the reference LU, which is below y25. -/
private theorem out_head_top :
    ∀ q ∈ headC,
      q.2.1 ≤ 25 ∧
        (q.2.1 = 25 → q.2.2 ≤ 4 ∧ q.1 ≤ 2) := by
  decide

private theorem lift_tail_bottom :
    ∀ q ∈ cT,
      31 ≤ q.1 ∧ 2 ≤ q.2.1 ∧ q.2.1 ≤ 8 := by
  decide

/-- Only the low-y end with x≤1 is needed. The fixed lower-reset's
x=31,y=8,z=4 is allowed: it does NOT satisfy this boundary x condition. -/
private theorem lift_segment_bottom :
    ∀ first : Bool, ∀ q ∈ cS first,
      -1 ≤ q.1 ∧ 8 ≤ q.2.1 ∧
        (q.2.1 = 8 → q.1 ≤ 1 → 5 ≤ q.2.2) := by
  intro first
  cases first <;> decide

private theorem lift_head_bottom :
    ∀ q ∈ cH,
      8 ≤ q.2.1 ∧ (q.2.1 = 8 → 5 ≤ q.2.2) := by
  decide

/-- A symbolic arbitrary-length upper boundary for all OUT reference
return sites. Its reference LU is harmless (y=18). -/
private theorem out_arbitrary_bound (m : Nat) :
    ∀ q ∈ cellsM m,
      q.2.1 ≤ 25 ∧
      (q.2.1 = 25 → q.2.2 ≤ 4 ∧ q.1 ≤ 1) ∧
      (19 ≤ q.2.1 → q.1 ≤ 32*(m : Int)+1) := by
  intro q hq
  simp only [cellsM, List.mem_append] at hq
  rcases hq with ht | hs
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    have hy := out_tail_y u hu
    rcases u with ⟨x,y,z⟩
    simp [sh] at *
    omega
  rcases hs with hs | hs
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
    have hy := out_first_y u hu
    rcases u with ⟨x,y,z⟩
    simp [sh] at *
    omega
  rcases hs with hm | hh
  · obtain ⟨k,hk0,hkm,u,hu,rfl⟩ := mem_segsC hm
    obtain ⟨hy,hx⟩ := out_middle_yx u hu
    rcases u with ⟨x,y,z⟩
    simp [sh] at *
    omega
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hh
    obtain ⟨hy,hhi⟩ := out_head_top u hu
    have hx := Tile.Construction.Passes.Out.BtermLiftJ.head_geom.2.1 u hu
    rcases u with ⟨x,y,z⟩
    simp [sh] at *
    constructor
    · omega
    constructor
    · intro h25
      have hlast := hhi (by omega)
      constructor <;> omega
    · intro h19
      omega

/-- Arbitrary-length position disjointness of BOTH ORIGINAL source
reference geometries (a slightly stronger over-approximation than the
emitted-only claim). The repeated index i is symbolic. -/
theorem bterm_lift_reference_disjoint (m : Nat) :
    ∀ q ∈ cellsM m, ∀ r ∈ cellsR (m+1),
      q ≠ (r.1, r.2.1+17, r.2.2) := by
  intro q hq r hr heq
  obtain ⟨hyq,hq25,hq19⟩ := out_arbitrary_bound m q hq
  simp only [cellsR, List.mem_append] at hr
  rcases hr with ht | hr
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hx,hy,hY⟩ := lift_tail_bottom u hu
    have qY : 19 ≤ q.2.1 := by
      have he := congrArg (fun z : Tile.Construction.Passes.Out.BtermLiftJ.Pt => z.2.1) heq
      simp [sh32] at he
      omega
    have hqX := hq19 qY
    have heX := congrArg (fun z : Tile.Construction.Passes.Out.BtermLiftJ.Pt => z.1) heq
    rcases u with ⟨x,y,z⟩
    simp [sh32] at *
    omega
  rcases hr with hs | hh
  · obtain ⟨i,hi,hs⟩ := List.mem_flatMap.mp hs
    have him : i < m+1 :=
      List.mem_range.mp (List.mem_reverse.mp hi)
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
    obtain ⟨hx,hy,hz⟩ :=
      lift_segment_bottom (decide (i+1=m+1)) u hu
    have hY := congrArg (fun z : Tile.Construction.Passes.Out.BtermLiftJ.Pt => z.2.1) heq
    have hX := congrArg (fun z : Tile.Construction.Passes.Out.BtermLiftJ.Pt => z.1) heq
    have hZ := congrArg (fun z : Tile.Construction.Passes.Out.BtermLiftJ.Pt => z.2.2) heq
    have h25 : q.2.1 = 25 := by
      simp [sh32] at hY
      omega
    obtain ⟨hqZ,hqX⟩ := hq25 h25
    have hi0 : i=0 := by
      rcases u with ⟨x,y,z⟩
      simp [sh32] at *
      omega
    have hUX : u.1 ≤ 1 := by
      subst i
      simp [sh32] at hX
      omega
    have hUY : u.2.1 = 8 := by
      simp [sh32] at hY
      omega
    have hUZ := hz hUY hUX
    simp [sh32] at hZ
    omega
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hh
    obtain ⟨hy,hz⟩ := lift_head_bottom u hu
    have hY := congrArg (fun z : Tile.Construction.Passes.Out.BtermLiftJ.Pt => z.2.1) heq
    have hZ := congrArg (fun z : Tile.Construction.Passes.Out.BtermLiftJ.Pt => z.2.2) heq
    have h25 : q.2.1 = 25 := by
      simp [sh32] at hY
      omega
    have hqZ := (hq25 h25).1
    have hUY : u.2.1 = 8 := by
      simp [sh32] at hY
      omega
    have hUZ := hz hUY
    simp [sh32] at hZ
    omega

/-! ### Exact source-list membership, no tile substitution ### -/

/-- The actual BTERM emitted tile (Port source) is contained in the
checked reference geometric route. routeM_eq is used ONLY to inject the
emitted body into the reference; the LU is not put in bodyM. -/
theorem emitted_bterm_mem_cells (m : Nat)
    (a : Tile.Checker.FiniteSingletonTrace.PhysicalMove 3
        Tile.Construction.Family.SelectKeyedRoute.Port)
    (ha : a ∈ Tile.Construction.Passes.Out.BtermLiftJ.bodyM m) :
    Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈ cellsM m := by
  have hf : a ∈ Tile.Construction.Passes.Out.BtermLiftJ.routeM m := by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq]
    exact List.mem_append_left _ ha
  have hx : a.1 ∈ (Tile.Construction.Passes.Out.BtermLiftJ.routeM m).map Prod.fst :=
    List.mem_map_of_mem hf
  rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_fst] at hx
  obtain ⟨u,hu,hpos⟩ := List.mem_map.mp hx
  have hP : Tile.Construction.Passes.Lift.Lift1J.P3 a.1 = u := by
    rw [← hpos]
    rfl
  rwa [hP]

/-- The actual sheared return is routeR, with no emitted LIFT₂ LU. The
checked source-subset theorem appends that LU to the *reference cellsR*
only; membership of every actual routeR tile is then immediate. -/
theorem emitted_lift_mem_cells (n : Nat) (a : Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR)
    (ha : a ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n) :
    Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈ cellsR n := by
  have hm : Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈
      (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n).map
          Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf := by
    exact List.mem_map_of_mem ha
  have hc := Tile.Construction.Passes.Lift.CopyConsistent.route_cells_with_lu n
  rw [← hc]
  exact List.mem_append_left _ hm

/-- Full source spelled LIFT tile's membership: shearedRoute_eq
retains the original parity and final key and exactly the unchanged
symbolic tile. This only projects its position. -/
theorem actual_lift_return_mem_cells
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (key :
        Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (n : Nat) (hn : 1 ≤ n)
    (a : Tile.Construction.Passes.Lift.Lft1Shear.Move)
    (ha : a ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
      (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p key n)) :
    Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈ cellsR n := by
  rw [Tile.Construction.Passes.Lift.Lift1RouteJ.shearedRoute_eq p key n hn] at ha
  obtain ⟨u,hu,he⟩ := List.mem_map.mp ha
  have hpos : Tile.Construction.Passes.Lift.Lift1J.P3 a.1 =
      Tile.Construction.Passes.Lift.Lift1J.P3 u.1 := by
    rw [←he]
    rfl
  rw [hpos]
  exact emitted_lift_mem_cells n u hu

/-- Source positions only, but both original full tiles remain the
exact inputs. The original frame shift is +17 in y with unchanged turn.
This consumes no independently chosen wrong word, parity or key. -/
theorem original_bterm_lift_return_disjoint
    (m : Nat) (frame : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame)
    (out : Tile.Checker.FiniteSingletonTrace.PhysicalMove 3
        Tile.Construction.Family.SelectKeyedRoute.Port)
    (hout : out ∈ Tile.Construction.Passes.Out.BtermLiftJ.bodyM m)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (key :
        Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (lift : Tile.Construction.Passes.Lift.Lft1Shear.Move)
    (hlift : lift ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
      (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p key (m+1))) :
    frame.place out.1 ≠
      (frame.shift (pos 0 17 0)).place lift.1 := by
  intro hglobal
  rw [Tile.Construction.Tower.PredSeams.frame_shift_place] at hglobal
  have hlocal : out.1 = pos 0 17 0 + lift.1 :=
    (LiftRoute.place_inj frame) hglobal
  have hPt := congrArg Tile.Construction.Passes.Lift.Lift1J.P3 hlocal
  have hm := emitted_bterm_mem_cells m out hout
  have hl := actual_lift_return_mem_cells p key (m+1) (by omega)
    lift hlift
  have hcoords :
      Tile.Construction.Passes.Lift.Lift1J.P3 out.1 =
        ((Tile.Construction.Passes.Lift.Lift1J.P3 lift.1).1,
         (Tile.Construction.Passes.Lift.Lift1J.P3 lift.1).2.1+17,
         (Tile.Construction.Passes.Lift.Lift1J.P3 lift.1).2.2) := by
    simpa [Tile.Construction.Passes.Lift.Lift1J.P3,pos,Pi.add_apply,add_comm] using hPt
  exact (bterm_lift_reference_disjoint m _ hm _ hl) hcoords

#check @bterm_lift_reference_disjoint
#print axioms bterm_lift_reference_disjoint
#check @original_bterm_lift_return_disjoint
#print axioms original_bterm_lift_return_disjoint
end Tile.Construction.Passes.Out.LiftConsistent.BtermRoute
namespace Tile.Construction.Passes.Out.LiftConsistent
open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Lift.CopyConsistent
open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece
    StringMove plainTile)


/-! ### Emitted BTERM body versus actual LIFT stations
The final reference LU is deliberately absent from these source lists.
The first segment is checked only at positive relative columns. -/
end Tile.Construction.Passes.Out.LiftConsistent
namespace Tile.Construction.Passes.Out.LiftConsistent.BtermStations
open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Lift.CopyConsistent
open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece
    StringMove plainTile)
open Tile.Construction.Passes.Out.BtermLiftJ

private def nextY (e : Pt) : Pt := (e.1,e.2.1+17,e.2.2)
private def highCells (cs : List Pt) : List Pt :=
  cs.filter (fun c => decide (16 ≤ c.2.1))
private def lowLift (odd b bp : Bool) : List Pt :=
  (liftSites odd b bp).filter (fun e => decide (e.2.1 ≤ 8))
private def leaf (cs : List Pt) (delta : Nat) (odd b bp : Bool) : Bool :=
  (highCells cs).all fun c => (lowLift odd b bp).all fun e =>
    decide (c + sh delta ≠ nextY e)

/-- `leaf` with the LIFT sites read off the LIFT station corners. -/
private def leafC (cs : List Pt) (delta : Nat) (odd b bp : Bool) : Bool :=
  (highCells cs).all fun c =>
    ((Tile.Geometry.Segments.polyline (liftCorners (!odd) b bp)).filter
      (fun e => decide (e.2.1 ≤ 8))).all fun e => decide (c + sh delta ≠ nextY e)

private theorem leaf_corners (cs : List Pt) (delta : Nat) (odd b bp : Bool) :
    leaf cs delta odd b bp = leafC cs delta odd b bp := by
  unfold leaf leafC lowLift
  rw [liftSites_corners]

private theorem first_corners (odd b bp : Bool) :
    leafC (segC .first) 1 odd b bp = true ∧
    leafC (segC .first) 2 odd b bp = true := by
  cases odd <;> cases b <;> cases bp <;> decide
private theorem middle_corners (odd b bp : Bool) :
    leafC (segC .middle) 0 odd b bp = true ∧
    leafC (segC .middle) 1 odd b bp = true ∧
    leafC (segC .middle) 2 odd b bp = true := by
  cases odd <;> cases b <;> cases bp <;> decide
private theorem head_corners (odd b bp : Bool) :
    leafC (headPiece.map Prod.fst) 0 odd b bp = true := by
  cases odd <;> cases b <;> cases bp <;> decide

private theorem first_check (odd b bp : Bool) :
    leaf (segC .first) 1 odd b bp = true ∧
    leaf (segC .first) 2 odd b bp = true := by
  rw [leaf_corners, leaf_corners]
  exact first_corners odd b bp
private theorem middle_check (odd b bp : Bool) :
    leaf (segC .middle) 0 odd b bp = true ∧
    leaf (segC .middle) 1 odd b bp = true ∧
    leaf (segC .middle) 2 odd b bp = true := by
  rw [leaf_corners, leaf_corners, leaf_corners]
  exact middle_corners odd b bp
private theorem head_check (odd b bp : Bool) :
    leaf (headPiece.map Prod.fst) 0 odd b bp = true := by
  rw [leaf_corners]
  exact head_corners odd b bp

private theorem leaf_ne (cs : List Pt) (delta : Nat) (odd b bp : Bool)
    (h : leaf cs delta odd b bp = true)
    (c e : Pt) (hc : c ∈ cs) (he : e ∈ liftSites odd b bp)
    (hyc : 16 ≤ c.2.1) (hye : e.2.1 ≤ 8) :
    c + sh delta ≠ nextY e := by
  have hc' : c ∈ highCells cs := by simp [highCells,hc,hyc]
  have he' : e ∈ lowLift odd b bp := by simp [lowLift,he,hye]
  exact of_decide_eq_true ((List.all_eq_true.mp
    ((List.all_eq_true.mp h) c hc')) e he')

/-- Exact emitted body geometry, excluding the reference LU. -/
def bodyCells (m : Nat) : List Pt :=
  tailC.map (· + sh (m+1)) ++
    ((segC .first).map (· + sh (m+1)) ++
      (segsC m ++ (headPiece.map Prod.fst).map (· + sh 0)))

private theorem P3_P (c : Pt) : Tile.Construction.Passes.Lift.Lift1J.P3 (P c) = c := rfl

theorem bodyM_positions (m : Nat) :
    (bodyM m).map (fun a => Tile.Construction.Passes.Lift.Lift1J.P3 a.1) = bodyCells m := by
  have h : ((bodyM m).map Prod.fst).map Tile.Construction.Passes.Lift.Lift1J.P3 = bodyCells m := by
    simp only [bodyM,bodyCells,List.map_append,map_fst_toMove,segsM_fst,
      List.map_map,Function.comp_def,P3_P,tailC,segC]
    simp only [toMove,P3_P]
    have hid : (segsC m).map (fun x => x) = segsC m := by
      change (segsC m).map id = segsC m
      exact List.map_id _
    rw [hid]
  simpa only [List.map_map,Function.comp_def] using h


/-- Cancelling the common column offset preserves the original local shift. -/
private theorem cancel_column (c e : Pt) (k d delta : Nat)
    (hk : k = d + delta)
    (h : c + sh k = (32*(d:Int)+e.1,e.2.1+17,e.2.2)) :
    c + sh delta = nextY e := by
  have hx := congrArg Prod.fst h
  have hy := congrArg (fun q : Pt => q.2.1) h
  have hz := congrArg (fun q : Pt => q.2.2) h
  have hk' : (k:Int) = (d:Int)+(delta:Int) := by exact_mod_cast hk
  simp only [sh,Prod.fst_add,Prod.snd_add] at hx hy hz ⊢
  apply Prod.ext
  · change c.1 + (32*(delta:Int)-1) = e.1
    omega
  · apply Prod.ext
    · change c.2.1 + 0 = e.2.1+17
      omega
    · change c.2.2 + 0 = e.2.2
      omega

private theorem segment_ne (ph : Tile.Construction.Family.SelectKeyedRoute.Phase) (k d : Nat)
    (hf : ph = .first → d < k) (odd b bp : Bool)
    (c e : Pt) (hc : c ∈ segC ph) (he : e ∈ liftSites odd b bp) :
    c + sh k ≠ (32*(d:Int)+e.1,e.2.1+17,e.2.2) := by
  intro h
  obtain ⟨hcLo,hcHi,-,-⟩ := (seg_geom ph).2.1 c hc
  obtain ⟨heLo,heHi,heY⟩ := liftSites_box odd b bp e he
  have hx := congrArg Prod.fst h
  have hy := congrArg (fun q : Pt => q.2.1) h
  simp only [sh,Prod.fst_add,Prod.snd_add] at hx hy
  have hyMax : c.2.1 ≤ 25 := by
    cases ph with
    | first => have hy0 := BtermRoute.out_first_y c hc; omega
    | middle => have hy0 := (BtermRoute.out_middle_yx c hc).1; omega
  have hhigh : 16 ≤ c.2.1 := by omega
  have hlow : e.2.1 ≤ 8 := by omega
  have hkd : k = d ∨ k = d+1 ∨ k = d+2 := by omega
  cases ph with
  | first =>
    have hd := hf rfl
    rcases hkd with hk | hk | hk
    · omega
    · exact (leaf_ne _ 1 odd b bp (first_check odd b bp).1 c e hc he hhigh hlow)
        (cancel_column c e k d 1 hk h)
    · exact (leaf_ne _ 2 odd b bp (first_check odd b bp).2 c e hc he hhigh hlow)
        (cancel_column c e k d 2 hk h)
  | middle =>
    rcases hkd with hk | hk | hk
    · exact (leaf_ne _ 0 odd b bp (middle_check odd b bp).1 c e hc he hhigh hlow)
        (cancel_column c e k d 0 (by omega) h)
    · exact (leaf_ne _ 1 odd b bp (middle_check odd b bp).2.1 c e hc he hhigh hlow)
        (cancel_column c e k d 1 hk h)
    · exact (leaf_ne _ 2 odd b bp (middle_check odd b bp).2.2 c e hc he hhigh hlow)
        (cancel_column c e k d 2 hk h)

/-- Every emitted BTERM body cell avoids all genuine next station columns.
The strict station bound excludes the nonexistent first-segment delta zero. -/
theorem body_station_disjoint (L : Nat) (d : Fin L) (odd b bp : Bool)
    (q e : Pt) (hq : q ∈ bodyCells (L-1)) (he : e ∈ liftSites odd b bp) :
    q ≠ (32*(d.val:Int)+e.1,e.2.1+17,e.2.2) := by
  have hL : 0 < L := by have := d.isLt; omega
  have hlen : L-1+1 = L := by omega
  obtain ⟨heLo,heHi,heY⟩ := liftSites_box odd b bp e he
  simp only [bodyCells,hlen,List.mem_append,List.mem_map] at hq
  rcases hq with ⟨c,hc,rfl⟩ | ⟨c,hc,rfl⟩ | hq | ⟨c,hc,rfl⟩
  · intro h
    have hy := congrArg (fun r : Pt => r.2.1) h
    have hcY := BtermRoute.out_tail_y c hc
    simp only [sh,Prod.fst_add,Prod.snd_add] at hy
    omega
  · exact segment_ne .first L d.val (by intro _; exact d.isLt) odd b bp c e hc he
  · obtain ⟨k,hkLo,hkHi,c,hc,rfl⟩ := mem_segsC hq
    exact segment_ne .middle k d.val (by intro h; cases h) odd b bp c e hc he
  · have hcActual : c ∈ headPiece.map Prod.fst := List.mem_map.mpr hc
    intro h
    have hcHead : c ∈ headC := by
      simp only [headC,List.map_append,List.mem_append]
      exact Or.inl hcActual
    have hcX := (head_geom.2.1 c hcHead).2.1
    have hcY := (BtermRoute.out_head_top c hcHead).1
    have hx := congrArg Prod.fst h
    have hy := congrArg (fun r : Pt => r.2.1) h
    simp only [sh,Prod.fst_add,Prod.snd_add] at hx hy
    have hd : d.val = 0 := by omega
    have hhigh : 16 ≤ c.2.1 := by omega
    have hlow : e.2.1 ≤ 8 := by omega
    exact (leaf_ne _ 0 odd b bp (head_check odd b bp) c e hcActual he hhigh hlow)
      (cancel_column c e 0 d.val 0 (by omega) h)

#check @body_station_disjoint
#print axioms body_station_disjoint

#print axioms first_check
#print axioms middle_check
#print axioms head_check
#check @bodyM_positions
#print axioms bodyM_positions
end Tile.Construction.Passes.Out.LiftConsistent.BtermStations
namespace Tile.Construction.Passes.Out.LiftConsistent
open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Lift.CopyConsistent
open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece
    StringMove plainTile)


/-- The exact BTERM source tiles avoid the actual next station prefix;
only positions are projected, while both source renderings stay intact. -/
theorem actual_bterm_nextLift_stations_disjoint
    (w : WordVersion) (side : Fin 4) (odd : Bool) (ex : OutExit w side odd)
    (f : NativeFrame) (mOut mLift : StringMove)
    (hOut : mOut ∈ (SourcePiece.bterm w side odd ex).moves f.turn)
    (hLift : mLift ∈ emittedLiftStations (LiftRoute.nextWord w side odd ex)
      (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)) (f.shift (pos 0 17 0))) :
    f.place mOut.1 ≠ (f.shift (pos 0 17 0)).place mLift.1 := by
  let p := Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)
  let v := LiftRoute.nextWord w side odd ex
  have hlen : v.bits.length = w.bits.length := LiftRoute.nextWord_length w side odd ex
  simp only [SourcePiece.moves] at hOut
  obtain ⟨srcOut,hsrcOut,hOutEq⟩ := List.mem_map.mp hOut
  have hOutPos : mOut.1 = srcOut.1 := by cases hOutEq; rfl
  change mLift ∈ (Tile.Construction.Passes.Lift.PaintLiftStation.stationsAt p
      Tile.Construction.Passes.Lift.Lft1Control.initial 0
    v.bits).map (fun m => (m.1,plainTile (f.shift (pos 0 17 0)).turn m.2)) at hLift
  obtain ⟨srcLift,hsrcLift,hLiftEq⟩ := List.mem_map.mp hLift
  have hLiftPos : mLift.1 = srcLift.1 := by cases hLiftEq; rfl
  obtain ⟨d,wb,e,he,hshape⟩ := stationsAt_member_shape p v.bits
    Tile.Construction.Passes.Lift.Lft1Control.initial 0 srcLift hsrcLift
  let d' : Fin w.bits.length := ⟨d.val,by rw [← hlen]; exact d.isLt⟩
  have hpar : Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p = !odd := by cases odd <;> rfl
  have he' : e ∈ liftSites odd (v.bits[d.val]'d.isLt) wb := by
    simpa only [liftSites,hpar] using he
  have hbody : Tile.Construction.Passes.Lift.Lift1J.P3 srcOut.1 ∈
      BtermStations.bodyCells (w.bits.length-1) := by
    rw [← BtermStations.bodyM_positions]
    exact List.mem_map_of_mem hsrcOut
  intro hcollision
  have hlocal : srcOut.1 = pos 0 17 0 + srcLift.1 := by
    apply LiftRoute.place_inj f
    rw [← hOutPos,← hLiftPos,← Tile.Construction.Tower.PredSeams.frame_shift_place]
    exact hcollision
  have hx := congrFun hlocal (0:Fin 3)
  have hy := congrFun hlocal (1:Fin 3)
  have hz := congrFun hlocal (2:Fin 3)
  simp [pos,Pi.add_apply] at hx hy hz
  have h0 := congrArg Prod.fst hshape
  have h1 := congrArg (fun q : Tile.Construction.Passes.Lift.Lift1J.Pt => q.2.1) hshape
  have h2 := congrArg (fun q : Tile.Construction.Passes.Lift.Lift1J.Pt => q.2.2) hshape
  simp [Tile.Construction.Passes.Lift.Lift1J.P3,Tile.Construction.Chain.LiftOutBox.sx] at h0 h1 h2
  apply BtermStations.body_station_disjoint w.bits.length d' odd _ wb
    (Tile.Construction.Passes.Lift.Lift1J.P3 srcOut.1) e hbody he'
  apply Prod.ext
  · change srcOut.1 0 = 32*(d.val:Int)+e.1
    omega
  · apply Prod.ext
    · change srcOut.1 1 = e.2.1+17
      omega
    · change srcOut.1 2 = e.2.2
      omega

#check @actual_bterm_nextLift_stations_disjoint
#print axioms actual_bterm_nextLift_stations_disjoint


/-- The same exit's real BTERM body and real LIFT return retain their
whole source tiles; the Q93 reference is only a membership bound. -/
theorem actual_bterm_nextLift_route_disjoint
    (w : WordVersion) (side : Fin 4) (odd : Bool) (ex : OutExit w side odd)
    (f : NativeFrame) (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (mOut mLift : StringMove)
    (hOut : mOut ∈ (SourcePiece.bterm w side odd ex).moves f.turn)
    (hLift : mLift ∈ LiftRoute.emittedLiftRoute (LiftRoute.nextWord w side odd ex)
      (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)) key (f.shift (pos 0 17 0))) :
    f.place mOut.1 ≠ (f.shift (pos 0 17 0)).place mLift.1 := by
  have hn : w.bits.length-1+1 = w.bits.length := by have := ex.column.isLt; omega
  have hlen := LiftRoute.nextWord_length w side odd ex
  simp only [SourcePiece.moves] at hOut
  obtain ⟨srcOut,hsrcOut,hOutEq⟩ := List.mem_map.mp hOut
  have hOutPos : mOut.1 = srcOut.1 := by cases hOutEq; rfl
  obtain ⟨srcLift,hsrcLift,hLiftEq⟩ := List.mem_map.mp hLift
  have hLiftPos : mLift.1 = srcLift.1 := by cases hLiftEq; rfl
  change srcLift ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
    (Tile.Construction.Passes.Lift.Lft1Route.routePieceN _ key
        (LiftRoute.nextWord w side odd ex).bits.length) at hsrcLift
  rw [hlen,← hn] at hsrcLift
  rw [hOutPos,hLiftPos]
  exact BtermRoute.original_bterm_lift_return_disjoint (w.bits.length-1) f
    srcOut hsrcOut _ key srcLift hsrcLift

/-- All actual BTERM cells avoid both emitted parts of the next LIFT pass. -/
theorem actual_bterm_nextLift_piece_ne
    (w : WordVersion) (side : Fin 4) (odd : Bool) (ex : OutExit w side odd)
    (f : NativeFrame) (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1
      (LiftRoute.nextWord w side odd ex).bits)=some key)
    (mOut mLift : StringMove)
    (hOut : mOut ∈ (SourcePiece.bterm w side odd ex).moves f.turn)
    (hLift : mLift ∈ (SourcePiece.lift1 (LiftRoute.nextWord w side odd ex)
      (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)) key live).moves
      (f.shift (pos 0 17 0)).turn) :
    f.place mOut.1 ≠ (f.shift (pos 0 17 0)).place mLift.1 := by
  have hw : (LiftRoute.nextWord w side odd ex).bits ≠ [] := by
    intro hz
    have hl := LiftRoute.nextWord_length w side odd ex
    rw [hz] at hl
    have := ex.column.isLt
    simp only [List.length_nil] at hl
    omega
  rw [lift_piece_parts _ _ key live _ hw] at hLift
  rcases List.mem_append.mp hLift with hs | hr
  · exact actual_bterm_nextLift_stations_disjoint w side odd ex f mOut mLift hOut hs
  · exact actual_bterm_nextLift_route_disjoint w side odd ex f key mOut mLift hOut hr

#check @actual_bterm_nextLift_piece_ne
#print axioms actual_bterm_nextLift_piece_ne


/-- The original single OUT extra lies below the entire actual next LIFT.
The lower bound comes from the checked whole source pass cell map. -/
theorem actual_outExtra_nextLift_piece_ne
    (w : WordVersion) (side : Fin 4) (odd : Bool) (ex : OutExit w side odd)
    (f : NativeFrame) (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1
      (LiftRoute.nextWord w side odd ex).bits)=some key)
    (mOut mLift : StringMove)
    (hOut : mOut ∈ (SourcePiece.outExtra w side odd ex).moves f.turn)
    (hLift : mLift ∈ (SourcePiece.lift1 (LiftRoute.nextWord w side odd ex)
      (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)) key live).moves
      (f.shift (pos 0 17 0)).turn) :
    f.place mOut.1 ≠ (f.shift (pos 0 17 0)).place mLift.1 := by
  let v := LiftRoute.nextWord w side odd ex
  let p := Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)
  have hlen : v.bits.length = w.bits.length := LiftRoute.nextWord_length w side odd ex
  have hw : v.bits ≠ [] := by
    intro hz
    have := ex.column.isLt
    rw [hz] at hlen
    simp only [List.length_nil] at hlen
    omega
  have hlast : w.bits.length-1 < w.bits.length := by have := ex.column.isLt; omega
  have hOutY : mOut.1 1 = 2 := by
    simp only [SourcePiece.moves,List.mem_singleton] at hOut
    rw [hOut]
    rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hlast]
    simp [Position.translate_apply,pos]
  simp only [SourcePiece.moves] at hLift
  obtain ⟨src,hsrc,hsrcEq⟩ := List.mem_map.mp hLift
  have hLiftPos : mLift.1 = src.1 := by cases hsrcEq; rfl
  have hm : Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf src ∈
      Tile.Construction.Chain.LiftOutBox.liftPass
          (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p)
        (Tile.Construction.Passes.Lift.PaintLiftGeom.shapes p
            Tile.Construction.Passes.Lift.Lft1Control.initial v.bits) := by
    rw [← Tile.Construction.Passes.Lift.PaintLiftGeom.lift1_pass_cells p key v.bits hw]
    exact List.mem_map_of_mem hsrc
  have hsh : Tile.Construction.Passes.Lift.PaintLiftGeom.shapes p
      Tile.Construction.Passes.Lift.Lft1Control.initial v.bits ≠ [] := by
    intro hz
    have hl := Tile.Construction.Passes.Lift.PaintLiftGeom.shapes_length p v.bits
        Tile.Construction.Passes.Lift.Lft1Control.initial
    rw [hz] at hl
    have hpos := List.length_pos_of_ne_nil hw
    simp only [List.length_nil] at hl
    omega
  have ht := Tile.Construction.Chain.LiftOutBox.lift_pass_tight
      (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p) _ hsh _ hm
  have hLiftY : -1 ≤ mLift.1 1 := by
    rw [hLiftPos]
    exact ht.2.2.1
  intro hcollision
  have hlocal : mOut.1 = pos 0 17 0 + mLift.1 := by
    apply LiftRoute.place_inj f
    rw [← Tile.Construction.Tower.PredSeams.frame_shift_place]
    exact hcollision
  have hy := congrFun hlocal (1:Fin 3)
  simp [pos,Pi.add_apply] at hy
  omega

/-- Complete original scheduled OUT and its actual next LIFT pass have
no common position. The actual schedule supplies the exit, output word,
live key and frame; no independent geometry or liveness premise is added. -/
theorem out_lift_at_positions_disjoint
    {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root} {bay : Fin 3}
        {s idx i : Nat}
    (w : WordVersion) (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.out side odd⟩ f)
    (ctx' : Tile.Construction.Passes.Out.OutgoingSource.RunContext) (f' : NativeFrame)
    (hnext : Tile.Construction.Arm.Passes.passNext ⟨w,.out side odd⟩ f=some (.outgoing ctx' f')) :
    List.Disjoint
      (((Tile.Construction.Arm.Passes.passPieces ⟨w,.out side odd⟩).flatMap fun P =>
        Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst)
      (((Tile.Construction.Arm.Passes.passPieces ctx').flatMap fun P =>
        Tile.Construction.Intake.DeliveryMoves.placed f' (P.moves f'.turn)).map Prod.fst) := by
  classical
  obtain ⟨ex,rfl,rfl,hparts,hstations⟩ :=
    out_stations_next_lift_at w side odd f hcb hA ctx' f' hnext
  rw [hparts,List.map_append,List.map_append]
  simp only [List.disjoint_append_left,and_assoc]
  refine ⟨hstations,?_,?_⟩
  all_goals
    by_cases hex : ∃ key, Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1
          (LiftRoute.nextWord w side odd ex).bits)=some key
    · let key := hex.choose
      have hp : Tile.Construction.Arm.Passes.passPieces
          ⟨LiftRoute.nextWord w side odd ex,.lift1
              (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd))⟩ =
          [SourcePiece.lift1 (LiftRoute.nextWord w side odd ex)
            (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)) key hex.choose_spec] := by
        simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.liftPieces,
            dif_pos hex] <;> rfl
      rw [hp]
      simp only [List.flatMap_singleton]
      intro x hx hy
      simp only [Tile.Construction.Intake.DeliveryMoves.placed,List.map_map,Function.comp_def]
          at hx hy
      obtain ⟨a,ha,hax⟩ := List.mem_map.mp hx
      obtain ⟨b,hb,hbx⟩ := List.mem_map.mp hy
      first
      | exact actual_outExtra_nextLift_piece_ne w side odd ex f key hex.choose_spec
          a b ha hb (hax.trans hbx.symm)
      | exact actual_bterm_nextLift_piece_ne w side odd ex f key hex.choose_spec
          a b ha hb (hax.trans hbx.symm)
    · simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.liftPieces,
        dif_neg hex,
        List.flatMap_nil,List.map_nil,List.disjoint_nil_right]


#check @actual_outExtra_nextLift_piece_ne
#print axioms actual_outExtra_nextLift_piece_ne
#check @out_lift_at_positions_disjoint
#print axioms out_lift_at_positions_disjoint

#check @out_stations_next_lift_at
#print axioms out_stations_next_lift_at
#print axioms actual_outStation_nextLift_piece_ne
#check @actual_outStation_nextLift_stations_disjoint
#print axioms actual_outStation_nextLift_stations_disjoint
#check @out_lift_station_source_disjoint
#print axioms out_lift_station_source_disjoint
#print axioms out_slot_is_source_site
end Tile.Construction.Passes.Out.LiftConsistent
