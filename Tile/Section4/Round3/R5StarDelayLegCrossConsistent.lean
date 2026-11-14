/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarArmConsistent
import Tile.Section4.Round3.R5StarShearBoundaryConsistent
import Tile.Section4.Round3.R5StarDelayAdjacentConsistent
import Tile.Section4.Round3.R5StarTravelAdjacentConsistent

/-! Source-position adapters for the original incoming TRAVEL-to-DELAY
leg comparisons. Original station tiles, keys and source suffix order remain
unchanged. This module does not assert turned DELAY-to-TRAVEL separation. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarDelayLegCrossConsistent
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open DelayStructuralControl (Mode Parity DState DKey delta)
open R5OutBtermLiftJ (P sh segC headPiece)
open R5StarOutgoingSource (SourcePiece DelayRun StringMove)
open R5StarTravelAdjacentConsistent (trvCells)

/-- Eight original coordinate shapes only: actual read/write bits and
parity, with no control-state, pass, stock or word enumeration. -/
private theorem station_native_checked (p : Parity) (b w : Bool) :
    (DelayStructuralPositions.stationPositions p b w).all
      (fun q => decide (R5Lift1J.P3 q ∈ (R5TravelJ.entsT p b w).map R5Lift1J.Ent.c)) = true := by
  cases p <;> cases b <;> cases w <;> decide

/-- Every original DELAY station position belongs to its actual native
read/write shape. This is a position projection, never tile identification. -/
theorem delay_station_native (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : Position 3)
    (hq : q ∈ (DelayStructuralStation.stationPiece mu p s b).map Prod.fst) :
    R5Lift1J.P3 q ∈ (R5TravelJ.entsT p b (delta s b).1).map R5Lift1J.Ent.c := by
  change q ∈ (DelayStructuralPassDriver.localMoves mu p s b).map Prod.fst at hq
  rw [DelayStructuralPositions.localMoves_positions] at hq
  exact of_decide_eq_true (List.all_eq_true.mp (station_native_checked p b (delta s b).1) q hq)

/-- Original first/middle segment coordinates, before any symbolic
repetition or translation. Their source payloads are not evaluated. -/
private theorem segment_native_checked (first : Bool) :
    (DelayStructuralSegmentGeometry.segmentPositions first).all
      (fun q => decide (R5Lift1J.P3 q + (-31,0,0) ∈
        segC (if first then .first else .middle))) = true := by
  cases first <;> decide

/-- The emitted source head contains its actual gate, not a future LU. -/
private theorem head_native_checked :
    DelayStructuralStageGeometry.headGeom.all
      (fun q => decide (R5Lift1J.P3 q + (1,0,0) ∈ headPiece.map Prod.fst)) = true := by decide


open DelayStructuralRouteContinuation (continuingPiece segmentPiece nextLaunch)
open R5StarTravelAdjacentConsistent (trvCells)

private theorem middle_member (q : R5Lift1J.Pt) (hq : q ∈ segC .middle)
    (k m : Nat) (hk : 1 ≤ k) (hkm : k ≤ m) :
    q+sh k ∈ R5OutBtermLiftJ.segsC m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [R5OutBtermLiftJ.segsC,List.mem_append]
    by_cases he : k=m+1
    · exact Or.inl (List.mem_map.mpr ⟨q,hq,by rw [he]⟩)
    · exact Or.inr (ih (by omega))

/-- Exact retained source suffix: fork, reversed first/middle segments,
then the emitted gate head. Semantic labels and keys remain unrestricted;
only a source-derived width is required by this position-only helper. -/
theorem retained_tail_native (mu : Mode) (p : Parity) (k : DKey)
    (L : Nat) (hL : 2 ≤ L) (a : PhysicalMove 3 DelayStructuralCore.Label)
    (ha : a ∈ (continuingPiece mu p k 0 0 L).drop
      (DelayStructuralRouteGeometry.prefixPoints (32*(L:Int)-1) 0 k).length) :
    R5Lift1J.P3 a.1 ∈ trvCells (L-1) := by
  have hlen : L-1+1=L := by omega
  rw [R5StarDelayCube.drop_continuing] at ha
  simp only [zero_sub,zero_add,List.mem_append] at ha
  change R5Lift1J.P3 a.1 ∈ R5OutBtermLiftJ.headCell (L-1) ::
    R5StarOutLiftConsistent.BtermStations.bodyCells (L-1)
  simp only [List.mem_cons,R5StarOutLiftConsistent.BtermStations.bodyCells,hlen,
    List.mem_append,List.mem_map]
  rcases ha with (hf | hs) | hh
  · obtain rfl := List.mem_singleton.mp hf
    refine Or.inr (Or.inl ⟨(0,8,5),by decide,?_⟩)
    apply Prod.ext
    · simp [sh,R5Lift1J.P3,pos]; ring
    · apply Prod.ext <;> simp [sh,R5Lift1J.P3,pos]
  · obtain ⟨i,hi,hai⟩ := List.mem_flatMap.mp hs
    have hiL : i < L := List.mem_range.mp (List.mem_reverse.mp hi)
    rw [R5StarDelayReturnParents.segmentPiece_shift] at hai
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hai
    have hp : v.1 ∈ DelayStructuralSegmentGeometry.segmentPositions (decide (i+1=L)) := by
      rw [←DelayStructuralSegmentGeometry.segmentPiece_positions mu p k]
      exact List.mem_map_of_mem hv
    have hm := of_decide_eq_true
      (List.all_eq_true.mp (segment_native_checked (decide (i+1=L))) v.1 hp)
    have heq : R5Lift1J.P3 (Tile.Checker.FiniteSingletonTrace.translateMove
        (pos ((-1+32*((i+1:Nat):Int))-31) 0 0) v).1 =
        (R5Lift1J.P3 v.1+(-31,0,0))+sh (i+1) := by
      apply Prod.ext
      · change ((-1+32*((i+1:Nat):Int))-31)+v.1 0 =
          (v.1 0+(-31))+(32*((i+1:Nat):Int)-1)
        ring
      · apply Prod.ext
        · change 0+v.1 1=(v.1 1+0)+0
          omega
        · change 0+v.1 2=(v.1 2+0)+0
          omega
    by_cases he : i+1=L
    · simp only [he,decide_true,ite_true] at hm
      exact Or.inr (Or.inr (Or.inl ⟨_,hm,by simpa only [he] using heq.symm⟩))
    · simp only [decide_eq_false_iff_not.mpr he,ite_false] at hm
      exact Or.inr (Or.inr (Or.inr (Or.inl
        (heq ▸ middle_member _ hm (i+1) (L-1) (by omega) (by omega)))))
  · have hp : a.1 ∈ DelayStructuralStageGeometry.headGeom := by
      rw [←DelayStructuralStageGeometry.headPiece_positions mu p k (nextLaunch mu p k)]
      exact List.mem_map_of_mem hh
    have hm := of_decide_eq_true (List.all_eq_true.mp head_native_checked a.1 hp)
    obtain ⟨v,hv,hve⟩ := List.mem_map.mp hm
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨_,⟨v,hv,hve⟩,?_⟩)))
    apply Prod.ext
    · simp [sh]
    · apply Prod.ext <;> simp [sh]

/-- Original rendered delayTail membership retains its exact full tile
until this projection. No future occurrence or altered return is supplied. -/
theorem delay_tail_native (run : DelayRun) (d : ∃ phase bit first final, run.key = .deposit phase bit first final)
    (hc : DelayStructuralWest.continuing run.key=true) (turn : Fin 4)
    (hL : 2 ≤ run.word.bits.length) (a : StringMove)
    (ha : a ∈ (SourcePiece.delayTail run d hc).moves turn) :
    R5Lift1J.P3 a.1 ∈ trvCells (run.word.bits.length-1) := by
  simp only [SourcePiece.moves,List.mem_map] at ha
  obtain ⟨v,hv,rfl⟩ := ha
  exact retained_tail_native run.mode run.parity run.key _ hL v hv

#check retained_tail_native
#check delay_tail_native
#print axioms retained_tail_native
#print axioms delay_tail_native
#check delay_station_native
#print axioms delay_station_native
#print axioms station_native_checked
#print axioms segment_native_checked
#print axioms head_native_checked

open R5StarOutgoingSource (WordVersion Engine NativeFrame RunContext RunKind)
open R5Lift1J (Ent Pt)
open R5ChainLiftOutBox (sx)
open R5StarTravelAdjacentConsistent (up17)

private def TravelGeometry (w : WordVersion) (p : Parity)
    (mode : TravelTrvR5Key.Mode) (q : Position 3) : Prop :=
  (∃ (c : Fin w.bits.length) (e : Ent),
    e ∈ R5TravelJ.entsT p w.bits[c.val]
      (TravelTrvR5Control.written (Engine.stateAt (.travel mode) w.bits c.val) w.bits[c.val]) ∧
    R5Lift1J.P3 q=sx (32*(c.val:Int)) e.c) ∨
  R5Lift1J.P3 q ∈ trvCells (w.bits.length-1)

private theorem source_travel_geometry (P : SourcePiece) (w : WordVersion) (p : Parity)
    (mode : TravelTrvR5Key.Mode) (hc : P.context=⟨w,.travel p mode⟩)
    (turn : Fin 4) (hL : 2 ≤ w.bits.length) (a : StringMove) (ha : a ∈ P.moves turn) :
    TravelGeometry w p mode a.1 ∧
      R5StarPieceBoxRoutes.StdBox w.bits.length (R5StarOutgoingFrames.ptOf a.1) := by
  cases P
  case travelStation w0 p0 mode0 c =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.travel.injEq] at hc
    obtain ⟨rfl,rfl,rfl⟩ := hc
    have hp := List.mem_map_of_mem (f := Prod.fst) ha
    rw [R5StarTravelConsistent.station_positions] at hp
    obtain ⟨e,he,heq⟩ := List.mem_map.mp hp
    exact ⟨Or.inl ⟨c,e,he,by rw [←heq]; rfl⟩,
      R5StarPieceBoxStations.travelStation_box w0 p0 mode0 c turn ha⟩
  case travelRoute w0 p0 mode0 key live =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.travel.injEq] at hc
    obtain ⟨rfl,rfl,rfl⟩ := hc
    refine ⟨Or.inr ?_,R5StarPieceBoxRoutes.travelRoute_box w0 p0 mode0 key live (by omega) turn ha⟩
    rw [←R5StarTravelAdjacentConsistent.travel_route_cells w0 p0 mode0 key live turn]
    exact List.mem_map_of_mem ha
  all_goals simp [SourcePiece.context] at hc

private theorem tail_y_upper : ∀ q ∈ R5OutBtermLiftJ.tailC, q.2.1 ≤ 8 := by decide
private theorem first_y_upper : ∀ q ∈ segC .first, q.2.1 ≤ 18 := by decide

/-- The complete original TRAVEL route, not just its final station,
is low in its actual rightmost source strip. -/
private theorem trv_right_strip (L : Nat) (hL : 2 ≤ L) (q : Pt)
    (hq : q ∈ trvCells (L-1)) (hx : 32*(L:Int)-1 ≤ q.1) : q.2.1 ≤ 18 := by
  have hlen : L-1+1=L := by omega
  simp only [trvCells,R5StarOutLiftConsistent.BtermStations.bodyCells,hlen,
    List.mem_cons,List.mem_append] at hq
  rcases hq with he | ht | hf | hm | hh
  · rw [he]
    simp [R5OutBtermLiftJ.headCell,sh]
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    have hy := tail_y_upper r hr
    simpa [sh] using (show r.2.1 ≤ 18 by omega)
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
    simpa [sh] using first_y_upper r hr
  · obtain ⟨j,hj1,hjL,r,hr,rfl⟩ := R5OutBtermLiftJ.mem_segsC hm
    have hb := (R5OutBtermLiftJ.seg_geom .middle).2.1 r hr
    simp only [sh,Prod.fst_add,Prod.fst] at hx
    have hj : (j:Int) ≤ (L:Int)-1 := by omega
    omega
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hh
    have hrC : r ∈ R5OutBtermLiftJ.headC := by
      unfold R5OutBtermLiftJ.headC
      rw [List.map_append]
      exact List.mem_append_left _ hr
    have hb := R5OutBtermLiftJ.head_geom.2.1 r hrC
    simp only [sh,Prod.fst_add,Prod.fst,Nat.cast_zero,mul_zero] at hx
    omega

/-- Source-derived old right-strip bound, preserving the original piece,
row state and emitted route. No geometric premise other than the strip is
exported beyond this private native helper. -/
private theorem travel_right_strip (P : SourcePiece) (w : WordVersion) (p : Parity)
    (mode : TravelTrvR5Key.Mode) (hc : P.context=⟨w,.travel p mode⟩)
    (turn : Fin 4) (hL : 2 ≤ w.bits.length) (a : StringMove) (ha : a ∈ P.moves turn)
    (hx : 32*(w.bits.length:Int)-1 ≤ a.1 0) : a.1 1 ≤ 18 := by
  rcases (source_travel_geometry P w p mode hc turn hL a ha).1 with ⟨c,e,he,heq⟩ | hr
  · have hb := R5StarTravelAdjacentConsistent.station_bounds p _ _ e he
    have hs := (R5TravelJ.allShapesT p _ _).slab e he
    have hX := congrArg Prod.fst heq
    have hY := congrArg (fun q : Pt => q.2.1) heq
    change a.1 0=e.c.1+32*(c.val:Int) at hX
    change a.1 1=e.c.2.1 at hY
    have hcL := c.isLt
    have hnot : ¬16 ≤ e.c.2.1 := by
      intro hhigh
      have he5 := hb.2.2.1 hhigh
      omega
    omega
  · exact trv_right_strip _ hL _ hr hx

private theorem delay_station_geometry (run : DelayRun) (c : Fin run.word.bits.length)
    (turn : Fin 4) (a : StringMove) (ha : a ∈ (SourcePiece.delayStation run c).moves turn) :
    let st := Engine.stateAt (.delay run.initial) run.word.bits c.val
    ∃ e : Ent, e ∈ R5TravelJ.entsT run.parity run.word.bits[c.val]
      (delta st run.word.bits[c.val]).1 ∧
      R5Lift1J.P3 a.1=sx (32*(c.val:Int)) e.c := by
  simp only [SourcePiece.moves,List.mem_map] at ha
  obtain ⟨v,hv,rfl⟩ := ha
  have hp := delay_station_native run.mode run.parity _ _ v.1 (List.mem_map_of_mem hv)
  obtain ⟨e,he,heq⟩ := List.mem_map.mp hp
  refine ⟨e,he,?_⟩
  rw [heq,R5StarDispatchCube.columnOrigin_coords _ _ c.isLt]
  apply Prod.ext
  · simp [R5Lift1J.P3,sx,Position.translate,pos,Matrix.vecHead,Matrix.vecTail,add_comm]
  · apply Prod.ext <;>
      simp [R5Lift1J.P3,sx,Position.translate,pos,Matrix.vecHead,Matrix.vecTail]

private theorem delay_station_lower (run : DelayRun) (c : Fin run.word.bits.length)
    (turn : Fin 4) (a : StringMove) (ha : a ∈ (SourcePiece.delayStation run c).moves turn) :
    -1 ≤ a.1 1 := by
  obtain ⟨e,he,heq⟩ := delay_station_geometry run c turn a ha
  have hy := (R5StarTravelAdjacentConsistent.station_bounds run.parity _ _ e he).1
  have hh := congrArg (fun q : Pt => q.2.1) heq
  change a.1 1=e.c.2.1 at hh
  omega

private theorem delay_tail_lower (run : DelayRun)
    (d : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (hc : DelayStructuralWest.continuing run.key=true) (turn : Fin 4)
    (hL : 2 ≤ run.word.bits.length) (a : StringMove)
    (ha : a ∈ (SourcePiece.delayTail run d hc).moves turn) : -1 ≤ a.1 1 := by
  simp only [SourcePiece.moves,List.mem_map] at ha
  obtain ⟨v,hv,rfl⟩ := ha
  rw [R5StarDelayCube.drop_continuing] at hv
  have hb := R5StarDelayCube.rest_box run.mode run.parity run.key _ (by omega) hv
  have hy := hb.2.2.1
  change 8 ≤ v.1 1 at hy
  change -1 ≤ v.1 1
  omega

private theorem idle_prefix_lower (ph : Nat) (q : Position 3)
    (hq : q ∈ DelayStructuralStageGeometry.serialPrefixPositions (.idle ph)) : 2 ≤ q 1 := by
  have h : ∀ q ∈ DelayStructuralStageGeometry.serialPrefixPositions (.idle 0), 2 ≤ q 1 := by decide
  exact h q hq

private theorem delay_idle_lower (run : DelayRun) (ph : Nat) (hk : run.key=.idle ph)
    (turn : Fin 4) (hL : 2 ≤ run.word.bits.length) (a : StringMove)
    (ha : a ∈ (SourcePiece.delayIdle run ph hk).moves turn) : -1 ≤ a.1 1 := by
  simp only [SourcePiece.moves,List.mem_map] at ha
  obtain ⟨v,hv,rfl⟩ := ha
  rcases R5StarDelayCube.mem_continuing run.mode run.parity (.idle ph) _ hv with hp | hr
  · rw [R5StarDelayReturnParents.prefixPiece_shift] at hp
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
    have hpos := List.mem_map_of_mem (f := Prod.fst) hu
    rw [DelayStructuralStageGeometry.prefixPiece_positions] at hpos
    have hy := idle_prefix_lower ph u.1 hpos
    change -1 ≤ 0+u.1 1
    omega
  · have hb := R5StarDelayCube.rest_box run.mode run.parity (.idle ph) _ (by omega) hr
    have hy := hb.2.2.1
    change 8 ≤ v.1 1 at hy
    change -1 ≤ v.1 1
    omega

/-- Actual repaired points cannot meet any old TRAVEL source at any
positive native +17 multiple. Its first cap is excluded by the actual x
strip before using y; it is not replaced by an old prefix cell. -/
private theorem travel_new_shift_ne (P : SourcePiece) (w : WordVersion) (p : Parity)
    (mode : TravelTrvR5Key.Mode) (hc : P.context=⟨w,.travel p mode⟩)
    (run : DelayRun) (d : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (turn : Fin 4) (hL : 2 ≤ w.bits.length) (hlen : run.word.bits.length=w.bits.length)
    (a b : StringMove) (ha : a ∈ P.moves turn)
    (hb : b ∈ (SourcePiece.delayNew run d).moves turn) (deltaY : Nat) (hd : 1 ≤ deltaY) :
    a.1 ≠ pos 0 (17*(deltaY:Int)) 0+b.1 := by
  have hbox := (source_travel_geometry P w p mode hc turn hL a ha).2
  have hxmax := hbox.2.1
  change a.1 0 ≤ 32*(w.bits.length:Int) at hxmax
  have hs := R5StarDelayCrossConsistent.repaired_new_slices run d turn (by omega) b hb
  rw [hlen] at hs
  intro he
  have hx := congrFun he (0:Fin 3)
  have hy := congrFun he (1:Fin 3)
  change a.1 0=0+b.1 0 at hx
  change a.1 1=17*(deltaY:Int)+b.1 1 at hy
  have hstrip : b.1 0=32*(w.bits.length:Int)-1 ∨ b.1 0=32*(w.bits.length:Int) := by omega
  have hnew : 2 ≤ b.1 1 := by rcases hstrip with hh | hh; exact (hs.2.1 hh).1; exact (hs.2.2 hh).1
  have hold := travel_right_strip P w p mode hc turn hL a ha (by omega)
  omega

private theorem travel_delay_station_local_ne (P : SourcePiece) (w : WordVersion) (p : Parity)
    (mode : TravelTrvR5Key.Mode) (hc : P.context=⟨w,.travel p mode⟩)
    (run : DelayRun) (c : Fin run.word.bits.length) (turn : Fin 4)
    (hL : 2 ≤ w.bits.length) (hbits : run.word.bits=Engine.output (.travel mode) w.bits)
    (hpar : run.parity=p.flip) (a b : StringMove) (ha : a ∈ P.moves turn)
    (hb : b ∈ (SourcePiece.delayStation run c).moves turn) : a.1 ≠ pos 0 17 0+b.1 := by
  obtain ⟨z,hz,hbz⟩ := delay_station_geometry run c turn b hb
  rw [hpar] at hz
  have hlen : run.word.bits.length=w.bits.length := by rw [hbits,R5StarDelayGeneration.output_length]
  have hga := (source_travel_geometry P w p mode hc turn hL a ha).1
  intro he
  have hpt : R5Lift1J.P3 a.1=up17 (R5Lift1J.P3 b.1) := by
    have hh := congrArg R5Lift1J.P3 he
    simpa [R5Lift1J.P3,pos,Pi.add_apply,up17] using hh
  rw [hbz] at hpt
  rcases hga with ⟨d,x,hx,hax⟩ | haR
  · have hread : d.val=c.val → run.word.bits[c.val]=
        TravelTrvR5Control.written (Engine.stateAt (.travel mode) w.bits d.val) w.bits[d.val] := by
      intro hdc
      simpa only [hbits,←hdc] using R5StarTravelAdjacentConsistent.travel_output_get w.bits mode d.val d.isLt
    rw [hax] at hpt
    exact R5StarTravelAdjacentConsistent.station_pair_positions_ne p _ _ _ _ x z hx hz _ _ hread hpt
  · exact R5StarTravelAdjacentConsistent.travel_RS _ hL p.flip _ _ c.val
      (by rw [←hlen]; exact c.isLt) z hz _ haR hpt

private theorem travel_delay_tail_local_ne (P : SourcePiece) (w : WordVersion) (p : Parity)
    (mode : TravelTrvR5Key.Mode) (hc : P.context=⟨w,.travel p mode⟩)
    (run : DelayRun) (d : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (hcont : DelayStructuralWest.continuing run.key=true) (turn : Fin 4)
    (hL : 2 ≤ w.bits.length) (hlen : run.word.bits.length=w.bits.length)
    (a b : StringMove) (ha : a ∈ P.moves turn)
    (hb : b ∈ (SourcePiece.delayTail run d hcont).moves turn) : a.1 ≠ pos 0 17 0+b.1 := by
  have hbR := delay_tail_native run d hcont turn (by rw [hlen]; exact hL) b hb
  rw [hlen] at hbR
  have hga := (source_travel_geometry P w p mode hc turn hL a ha).1
  intro he
  have hpt : R5Lift1J.P3 a.1=up17 (R5Lift1J.P3 b.1) := by
    have hh := congrArg R5Lift1J.P3 he
    simpa [R5Lift1J.P3,pos,Pi.add_apply,up17] using hh
  rcases hga with ⟨c,x,hx,hax⟩ | haR
  · rw [hax] at hpt
    exact R5StarTravelAdjacentConsistent.travel_SR _ hL p _ _ c.val c.isLt x hx _ hbR hpt
  · exact R5StarTravelAdjacentConsistent.travel_RR _ hL _ _ haR hbR hpt

private theorem zero_not_idle (run : DelayRun) (hg : run.generation=0)
    (hw : R5StarDelayGeneration.Stoppable run.original.bits) (ph : Nat) : run.key ≠ .idle ph := by
  have hs := (DelayStructuralWord.stage_keys run.original.bits hw.1 hw.2).1 0 (by have := hw.2; omega)
  have hzero : DelayTransducer.phasePass 0=0 := rfl
  rw [hzero] at hs
  intro hk
  rw [R5StarDelayGeneration.run_key_eq,hg] at hk
  have hh := hs.symm.trans hk
  cases hh

private theorem delay_lower_or_new (Q : SourcePiece) (run : DelayRun)
    (hc : Q.context=⟨run.word,.delay run⟩) (turn : Fin 4)
    (hL : 2 ≤ run.word.bits.length) (b : StringMove) (hb : b ∈ Q.moves turn) :
    -1 ≤ b.1 1 ∨ ∃ d : (∃ ph bit first final, run.key=.deposit ph bit first final),
      Q=SourcePiece.delayNew run d := by
  cases Q
  case delayStation r c =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.delay.injEq] at hc
    have hr : r=run := hc.2
    subst r
    exact Or.inl (delay_station_lower run c turn b hb)
  case delayIdle r ph hk =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.delay.injEq] at hc
    have hr : r=run := hc.2
    subst r
    exact Or.inl (delay_idle_lower run ph hk turn hL b hb)
  case delayNew r d =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.delay.injEq] at hc
    have hr : r=run := hc.2
    subst r
    exact Or.inr ⟨d,rfl⟩
  case delayTail r d hcont =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.delay.injEq] at hc
    have hr : r=run := hc.2
    subst r
    exact Or.inl (delay_tail_lower run d hcont turn hL b hb)
  all_goals simp [SourcePiece.context] at hc

private theorem travel_delay_zero_local_ne (P Q : SourcePiece) (w : WordVersion) (p : Parity)
    (mode : TravelTrvR5Key.Mode) (hc : P.context=⟨w,.travel p mode⟩)
    (run : DelayRun) (hQ : Q.context=⟨run.word,.delay run⟩)
    (hg : run.generation=0) (hw : R5StarDelayGeneration.Stoppable run.original.bits)
    (turn : Fin 4) (hL : 2 ≤ w.bits.length)
    (hbits : run.word.bits=Engine.output (.travel mode) w.bits) (hpar : run.parity=p.flip)
    (a b : StringMove) (ha : a ∈ P.moves turn) (hb : b ∈ Q.moves turn) :
    a.1 ≠ pos 0 17 0+b.1 := by
  have hlen : run.word.bits.length=w.bits.length := by rw [hbits,R5StarDelayGeneration.output_length]
  cases Q
  case delayStation r c =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.delay.injEq] at hQ
    have hr : r=run := hQ.2
    subst r
    exact travel_delay_station_local_ne P w p mode hc run c turn hL hbits hpar a b ha hb
  case delayIdle r ph hk =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.delay.injEq] at hQ
    have hr : r=run := hQ.2
    subst r
    exact False.elim (zero_not_idle run hg hw ph hk)
  case delayNew r d =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.delay.injEq] at hQ
    have hr : r=run := hQ.2
    subst r
    simpa only [Nat.cast_one,mul_one] using
      travel_new_shift_ne P w p mode hc run d turn hL hlen a b ha hb 1 le_rfl
  case delayTail r d hcont =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.delay.injEq] at hQ
    have hr : r=run := hQ.2
    subst r
    exact travel_delay_tail_local_ne P w p mode hc run d hcont turn hL hlen a b ha hb
  all_goals simp [SourcePiece.context] at hQ

open R5StarOutgoingSource.Dispatch (Root)
open R5StarOutgoingEnvelope (At fr cK mk0 wTrv)
open R5StarOutgoingLegs (segAt legAt)
open R5StarTravelWord (stageVal chainVals slot)
open FanStructuralWord (chainId)
open R5TravelRouteOK (modeAt)

private theorem place_inj (f : NativeFrame) : Function.Injective f.place := by
  intro a b he
  apply QuarterTurn.rotatePosition_injective (QT.rhoPow f.turn.val)
  exact add_left_cancel he

private theorem shift_shift (f : NativeFrame) (a b : Position 3) :
    (f.shift a).shift b=f.shift (a+b) :=
  congrArg (fun origin => (⟨origin,f.turn⟩ : NativeFrame))
    (R5StarPredSeams.frame_shift_place f a b)

private theorem fr_shift_zero (n : Nat) (root : Root) (bay : Fin 3)
    (s idx i j : Nat) (hz : (legAt n bay idx).dz=0) :
    (fr n root bay s idx i).shift (pos 0 (17*((j:Int)-i)) 0)=fr n root bay s idx j := by
  have hh := R5StarOutgoingFrames.legFrame_advance n
    (Paper.GridLayout.slice.embed root.word.sender) s (legAt n bay idx) (i:Int) ((j:Int)-i)
  have hi : (i:Int)+((j:Int)-i)=j := by ring
  simpa only [fr,hz,zero_mul,hi] using hh

private theorem incoming_frames
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {ctx ctx' : RunContext} {f g : NativeFrame}
    (ht : segAt bay idx=.trv stage) (hd : segAt bay (idx+1)=.dly (stage+1))
    (hA : At n root bay s idx i ctx f) (hB : At n root bay s (idx+1) j ctx' g) :
    g=f.shift (pos 0 (17*((stageVal n (chainId bay) stage:Int)+1+j-i)) 0) := by
  obtain ⟨_,hhi,hz⟩ := R5StarOutgoingLegs.trv_leg n bay hA.1 ht
  obtain ⟨_,hz',_⟩ := R5StarOutgoingLegs.dly_leg n bay hB.1 hd
  have h0 := fr_shift_zero n root bay s idx i (stageVal n (chainId bay) stage) hz
  have h1 := R5StarOutgoingEnvelope.seam' n root bay s hB.1
    (R5StarOutgoingEnvelope.not_dly_trv ht) hhi hz
  have h2 := fr_shift_zero n root bay s (idx+1) 0 j hz'
  rw [R5StarArmConsistent.at_frame_eq hA,R5StarArmConsistent.at_frame_eq hB]
  calc
    fr n root bay s (idx+1) j=(fr n root bay s (idx+1) 0).shift (pos 0 (17*(j:Int)) 0) := by
      simpa only [Nat.cast_zero,sub_zero] using h2.symm
    _=((fr n root bay s idx (stageVal n (chainId bay) stage)).shift (pos 0 17 0)).shift
        (pos 0 (17*(j:Int)) 0) := by rw [h1]
    _=(((fr n root bay s idx i).shift
        (pos 0 (17*((stageVal n (chainId bay) stage:Int)-i)) 0)).shift (pos 0 17 0)).shift
        (pos 0 (17*(j:Int)) 0) := by rw [h0]
    _=(fr n root bay s idx i).shift _ := by
      rw [shift_shift,shift_shift]
      congr 1
      funext d
      fin_cases d <;> simp [pos] <;> ring

private theorem parity_inj : Function.Injective (fun p : Parity => p.toBool) := by
  intro p q he
  cases p <;> cases q <;> cases he <;> rfl

/-- All three original incoming TRAVEL-to-DELAY leg interfaces, on the
original rooted At witnesses and unchanged emitted full source moves.
Actual source geometry first excludes the repaired prefix; only then are
the old final pass, new generation zero, output bits and parity derived. -/
theorem travel_delay_legs_source_ne
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (ht : segAt bay idx=.trv stage) (hd : segAt bay (idx+1)=.dly (stage+1))
    (hA : At n root bay s idx i P.context f) (hB : At n root bay s (idx+1) j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) : f.place a.1 ≠ g.place b.1 := by
  have hclA := hA.2.2.2.2
  rw [ht] at hclA
  obtain ⟨_,hi,⟨p,hkind⟩,hbitsA⟩ := hclA
  have hcP : P.context=⟨P.context.word,.travel p (modeAt (stageVal n (chainId bay) stage) i)⟩ :=
    congrArg (fun k => RunContext.mk P.context.word k) hkind
  have hclB := hB.2.2.2.2
  rw [hd] at hclB
  obtain ⟨run,hctxB,_,_,hgen,_,hbitsOriginal,_⟩ := hclB
  have hBrun : At n root bay s (idx+1) j ⟨run.word,.delay run⟩ g := by
    simpa only [←hctxB] using hB
  obtain ⟨_,_,_,hstop,_⟩ := R5StarDelayAdjacentConsistent.at_delay_source_data run g hBrun
  have hL : 2 ≤ P.context.word.bits.length := by
    rw [hA.2.2.1]
    exact R5StarOutgoingEnvelope.two_le_L n
  have hlen : run.word.bits.length=P.context.word.bits.length := by
    have hh := hB.2.2.1
    rw [hctxB] at hh
    exact hh.trans hA.2.2.1.symm
  have hf := incoming_frames ht hd hA hB
  have hturn : g.turn=f.turn := by rw [hf]; rfl
  have hb' : b ∈ Q.moves f.turn := by simpa only [hturn] using hb
  let gap : Nat := stageVal n (chainId bay) stage+1+j-i
  have hgap : 1 ≤ gap := by dsimp [gap]; omega
  have hcast : (gap:Int)=(stageVal n (chainId bay) stage:Int)+1+j-i := by dsimp [gap]; omega
  intro he
  rw [hf,R5StarPredSeams.frame_shift_place] at he
  have hp := place_inj f he
  rw [←hcast] at hp
  have hlow : -1 ≤ b.1 1 := by
    rcases delay_lower_or_new Q run hctxB f.turn (by rw [hlen]; exact hL) b hb' with hlo | ⟨d,rfl⟩
    · exact hlo
    · exact False.elim (travel_new_shift_ne P P.context.word p _ hcP run d f.turn hL hlen
        a b ha hb' gap hgap hp)
  have hold := (source_travel_geometry P P.context.word p _ hcP f.turn hL a ha).2.2.2.2.1
  change a.1 1 ≤ 25 at hold
  have hy := congrFun hp (1:Fin 3)
  change a.1 1=17*(gap:Int)+b.1 1 at hy
  have hgap1 : gap=1 := by omega
  have hfinal : i=stageVal n (chainId bay) stage ∧ j=0 := by dsimp [gap] at hgap1; constructor <;> omega
  obtain ⟨rfl,rfl⟩ := hfinal
  have hg : run.generation=0 := hgen
  have hparA := hA.2.2.2.1
  have hparB := hB.2.2.2.1
  rw [hkind] at hparA
  rw [hctxB] at hparB
  change p.toBool=_ at hparA
  change run.entryParity.toBool=_ at hparB
  have hpar0 : run.parity=run.entryParity := by simp [DelayRun.parity,hg]
  rw [←hpar0] at hparB
  rw [R5StarOutgoingEnvelope.phi_succ_trv hA.1 ht] at hparB
  have hpar : run.parity=p.flip := by
    apply parity_inj
    change run.parity.toBool=p.flip.toBool
    rw [R5StarOutgoingEnvelope.toBool_flip']
    exact hparB.trans (R5StarOutgoingEnvelope.bit_flip hparA).symm
  have hprogram : stage+1 < (chainVals n (chainId bay)).length ∧
      R5TravelRouteOK.prog (slot (chainId bay) stage+1)=some .dly := by
    obtain ⟨_,hn⟩ := R5StarOutgoingLegs.next_trv n bay hA.1 ht
    rcases hn with ⟨hlen,hn⟩ | ⟨_,hs,_⟩
    · rcases hn with ⟨_,hs⟩ | ⟨hk,_⟩ | ⟨_,hs⟩
      · rw [hd] at hs; cases hs
      · exact ⟨hlen,hk⟩
      · rw [hd] at hs; cases hs
    · rw [hd] at hs; cases hs
  have hout := (R5StarTravelWord.travel_exit (cK root bay) (mk0 root bay) n
    (chainId bay) stage hprogram.1 .dly hprogram.2 rfl).1
  have hbits : run.word.bits=Engine.output
      (.travel (modeAt (stageVal n (chainId bay) stage) (stageVal n (chainId bay) stage)))
      P.context.word.bits := by
    change DelayStructuralWord.stageRow run.original.bits run.generation=_
    rw [hg]
    change run.original.bits=_
    rw [hbitsOriginal,hbitsA]
    exact hout.symm
  apply travel_delay_zero_local_ne P Q P.context.word p _ hcP run hctxB hg hstop f.turn
    hL hbits hpar a b ha hb'
  simpa only [hgap1,Nat.cast_one,mul_one] using hp

#check travel_delay_legs_source_ne
#print axioms travel_delay_legs_source_ne
#print axioms travel_right_strip
#print axioms trv_right_strip
#print axioms source_travel_geometry
#print axioms travel_delay_zero_local_ne



/-! ### The actual high band of the incoming TDM source -/

private def plus7 (q : Pt) : Pt := (q.1,q.2.1,q.2.2+7)

private theorem tdm_station_high_checked (p b : Bool) :
    ((R5TdnStructJ.entsN p b).filter (fun e => decide (16 ≤ e.c.2.1))).all
      (fun e => decide (plus7 e.c ∈ (R5TravelJ.entsT (R5TdnStructJ.par p) b b).map Ent.c)) = true := by
  cases p <;> cases b <;> decide

/-- The actual outer negative shear is inverted only above both crossing
bands. Original north17 bridges and actual read/write bits remain present. -/
theorem tdm_station_high_unsheared (p b : Bool) (e : Ent)
    (he : e ∈ R5TdnStructJ.entsN p b) (hy : 16 ≤ e.c.2.1) :
    plus7 e.c ∈ (R5TravelJ.entsT (R5TdnStructJ.par p) b b).map Ent.c := by
  exact of_decide_eq_true (List.all_eq_true.mp (tdm_station_high_checked p b) e
    (List.mem_filter.mpr ⟨he,by simpa only [decide_eq_true_eq] using hy⟩))

private theorem negative_tail_high_checked :
    R5TdnRouteJ.cT.all (fun q => decide (q.2.1 < 16)) = true := by decide

private theorem negative_segment_high_checked (first : Bool) :
    ((R5TdnRouteJ.cS first).filter (fun q => decide (16 ≤ q.2.1))).all
      (fun q => decide (plus7 q + (-31,0,0) ∈ segC (if first then .first else .middle))) = true := by
  cases first <;> decide

/-- Only eH is emitted: the reference LU at y18 is deliberately absent. -/
private theorem negative_head_high_checked :
    ((R5TdnRouteJ.eH.map R5TdnRouteJ.EntR.c).filter
      (fun q => decide (16 ≤ q.2.1))).all
      (fun q => decide (plus7 q + (1,0,0) ∈ headPiece.map Prod.fst)) = true := by decide

private theorem high_member {xs : List Pt} {q : Pt} {F : Pt → Prop} [DecidablePred F]
    (h : (xs.filter (fun q => decide (16 ≤ q.2.1))).all (fun q => decide (F q)) = true)
    (hq : q ∈ xs) (hy : 16 ≤ q.2.1) : F q :=
  of_decide_eq_true (List.all_eq_true.mp h q
    (List.mem_filter.mpr ⟨hq,by simpa only [decide_eq_true_eq] using hy⟩))

private theorem plus7_offset (q : Pt) (k : Nat) :
    plus7 (q+R5TdnRouteJ.sh32 k)=(plus7 q+(-31,0,0))+sh (k+1) := by
  apply Prod.ext
  · simp [plus7,R5TdnRouteJ.sh32,sh]; ring
  · apply Prod.ext <;> simp [plus7,R5TdnRouteJ.sh32,sh]

/-- Symbolic inverse shear on the original emitted routeBody. Arbitrary
source spelling and full tiles are retained until position projection;
no prospective LU is added on either side. -/
theorem tdm_route_high_unsheared (L : Nat) (hL : 2 ≤ L)
    {Label : Type} [DecidableEq Label]
    (M : PhysicalTile 3 R5Lift1RouteJ.LR → PhysicalTile 3 Label)
    (a : PhysicalMove 3 Label) (ha : a ∈ R5TdnRouteJ.routeBody M L)
    (hy : 16 ≤ a.1 1) : plus7 (R5Lift1J.P3 a.1) ∈ trvCells (L-1) := by
  have hlen : L-1+1=L := by omega
  simp only [R5TdnRouteJ.routeBody,R5TdnRouteJ.segG,List.mem_append,
    List.mem_map,List.mem_flatMap,List.mem_reverse,List.mem_range] at ha
  change plus7 (R5Lift1J.P3 a.1) ∈
    R5OutBtermLiftJ.headCell (L-1) :: R5StarOutLiftConsistent.BtermStations.bodyCells (L-1)
  simp only [List.mem_cons,R5StarOutLiftConsistent.BtermStations.bodyCells,hlen,
    List.mem_append,List.mem_map]
  rcases ha with ⟨e,he,rfl⟩ | ⟨i,hi,⟨e,he,rfl⟩⟩ | ⟨e,he,rfl⟩
  · have hb := of_decide_eq_true (List.all_eq_true.mp negative_tail_high_checked e.c
      (List.mem_map.mpr ⟨e,he,rfl⟩))
    change e.c.2.1 < 16 at hb
    change 16 ≤ e.c.2.1+0 at hy
    omega
  · have hq : e.c ∈ R5TdnRouteJ.cS (decide (i+1=L)) := List.mem_map.mpr ⟨e,List.mem_append.mpr he,rfl⟩
    have hhigh : 16 ≤ e.c.2.1 := by
      change 16 ≤ e.c.2.1+0 at hy
      omega
    have hm := high_member (negative_segment_high_checked (decide (i+1=L))) hq hhigh
    have hoff := plus7_offset e.c i
    have hpos : R5Lift1J.P3 (R5TdnRouteJ.mvS M (R5TdnRouteJ.sh32 i) e).1 =
        e.c+R5TdnRouteJ.sh32 i := by rfl
    rw [hpos,hoff]
    by_cases heq : i+1=L
    · simp only [heq,decide_true,ite_true] at hm
      exact Or.inr (Or.inr (Or.inl ⟨_,hm,by rw [heq]⟩))
    · simp only [decide_eq_false_iff_not.mpr heq,ite_false] at hm
      exact Or.inr (Or.inr (Or.inr (Or.inl
        (middle_member _ hm (i+1) (L-1) (by omega) (by omega)))))
  · have hq : e.c ∈ R5TdnRouteJ.eH.map R5TdnRouteJ.EntR.c := List.mem_map.mpr ⟨e,he,rfl⟩
    have hhigh : 16 ≤ e.c.2.1 := by
      change 16 ≤ e.c.2.1+0 at hy
      omega
    have hm := high_member negative_head_high_checked hq hhigh
    obtain ⟨v,hv,hve⟩ := List.mem_map.mp hm
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨_,⟨v,hv,hve⟩,?_⟩)))
    symm
    change plus7 (e.c+R5TdnRouteJ.sh32 0)=(plus7 e.c+(1,0,0))+sh 0
    apply Prod.ext
    · simp [plus7,R5TdnRouteJ.sh32,sh]
    · apply Prod.ext <;> simp [plus7,R5TdnRouteJ.sh32,sh]

#check tdm_station_high_unsheared
#check tdm_route_high_unsheared
#print axioms tdm_station_high_unsheared
#print axioms tdm_route_high_unsheared
#print axioms negative_segment_high_checked
#print axioms negative_head_high_checked


private def TdmNativeGeometry (w : WordVersion) (p : Bool) (q : Pt) : Prop :=
  (∃ (c : Fin w.bits.length) (e : Ent),
    e ∈ R5TravelJ.entsT (R5TdnStructJ.par p) w.bits[c.val] w.bits[c.val] ∧
    q=sx (32*(c.val:Int)) e.c) ∨ q ∈ trvCells (w.bits.length-1)

private theorem tdm_high_geometry (P : SourcePiece) (w : WordVersion)
    (j : TdmStructuralCore.Pass) (mu p : Bool) (hc : P.context=⟨w,.tdm j mu p⟩)
    (turn : Fin 4) (hL : 2 ≤ w.bits.length) (a : StringMove)
    (ha : a ∈ P.moves turn) (hy : 16 ≤ a.1 1) :
    TdmNativeGeometry w p (plus7 (R5Lift1J.P3 a.1)) := by
  cases P
  case tdmStation w0 j0 mu0 p0 c =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.tdm.injEq] at hc
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hc
    have hp := List.mem_map_of_mem (f := Prod.fst) ha
    rw [R5StarTdmTdnConsistent.tdmStation_positions] at hp
    obtain ⟨e,he,heq⟩ := List.mem_map.mp hp
    have hpos : R5Lift1J.P3 a.1=sx (32*(c.val:Int)) e.c := by rw [←heq]; rfl
    have hyE : 16 ≤ e.c.2.1 := by
      have hh := congrArg (fun q : Pt => q.2.1) hpos
      change a.1 1=e.c.2.1 at hh
      omega
    obtain ⟨z,hz,hze⟩ := List.mem_map.mp (tdm_station_high_unsheared p0 _ e he hyE)
    refine Or.inl ⟨c,z,hz,?_⟩
    rw [hpos]
    change sx (32*(c.val:Int)) (plus7 e.c)=sx (32*(c.val:Int)) z.c
    rw [hze]
  case tdmRoute w0 j0 mu0 p0 =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.tdm.injEq] at hc
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hc
    simp only [SourcePiece.moves,List.mem_map] at ha
    obtain ⟨v,hv,rfl⟩ := ha
    exact Or.inr (tdm_route_high_unsheared _ hL _ v hv hy)
  all_goals simp [SourcePiece.context] at hc

private theorem tdm_high_right_strip (w : WordVersion) (p : Bool) (q : Pt)
    (hL : 2 ≤ w.bits.length) (hq : TdmNativeGeometry w p q)
    (hx : 32*(w.bits.length:Int)-1 ≤ q.1) : q.2.1 ≤ 18 := by
  rcases hq with ⟨c,e,he,rfl⟩ | hr
  · have hb := R5StarTravelAdjacentConsistent.station_bounds (R5TdnStructJ.par p) _ _ e he
    have hs := (R5TravelJ.allShapesT (R5TdnStructJ.par p) _ _).slab e he
    have hc := c.isLt
    change 32*(w.bits.length:Int)-1 ≤ e.c.1+32*(c.val:Int) at hx
    change e.c.2.1 ≤ 18
    by_contra hn
    have he5 := hb.2.2.1 (by omega)
    omega
  · exact trv_right_strip _ hL q hr hx

private theorem plus7_collision (a b : StringMove)
    (he : a.1=pos 0 17 (-7)+b.1) :
    plus7 (R5Lift1J.P3 a.1)=up17 (R5Lift1J.P3 b.1) := by
  rw [he]
  apply Prod.ext
  · simp [plus7,R5Lift1J.P3,up17,pos,Pi.add_apply]
  · apply Prod.ext
    · simp [plus7,R5Lift1J.P3,up17,pos,Pi.add_apply,add_comm]
    · simp [plus7,R5Lift1J.P3,up17,pos,Pi.add_apply]

private theorem tdm_new_shift_ne (P : SourcePiece) (w : WordVersion)
    (j : TdmStructuralCore.Pass) (mu p : Bool) (hc : P.context=⟨w,.tdm j mu p⟩)
    (run : DelayRun) (d : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (turn : Fin 4) (hL : 2 ≤ w.bits.length) (hlen : run.word.bits.length=w.bits.length)
    (a b : StringMove) (ha : a ∈ P.moves turn)
    (hb : b ∈ (SourcePiece.delayNew run d).moves turn)
    (hxmax : a.1 0 ≤ 32*(w.bits.length:Int)) (gap : Nat) (hgap : 1 ≤ gap) (z : Int) :
    a.1 ≠ pos 0 (17*(gap:Int)) z+b.1 := by
  have hs := R5StarDelayCrossConsistent.repaired_new_slices run d turn (by omega) b hb
  rw [hlen] at hs
  intro he
  have hx := congrFun he (0:Fin 3)
  have hy := congrFun he (1:Fin 3)
  change a.1 0=0+b.1 0 at hx
  change a.1 1=17*(gap:Int)+b.1 1 at hy
  have hstrip : b.1 0=32*(w.bits.length:Int)-1 ∨ b.1 0=32*(w.bits.length:Int) := by omega
  have hnew : 2 ≤ b.1 1 := by
    rcases hstrip with hh | hh
    · exact (hs.2.1 hh).1
    · exact (hs.2.2 hh).1
  have hhigh : 16 ≤ a.1 1 := by omega
  have hg := tdm_high_geometry P w j mu p hc turn hL a ha hhigh
  have hold := tdm_high_right_strip w p _ hL hg (by change _ ≤ a.1 0; omega)
  change a.1 1 ≤ 18 at hold
  omega

private theorem tdm_delay_zero_local_ne (P Q : SourcePiece) (w : WordVersion)
    (j : TdmStructuralCore.Pass) (mu p : Bool) (hc : P.context=⟨w,.tdm j mu p⟩)
    (run : DelayRun) (hQ : Q.context=⟨run.word,.delay run⟩)
    (hg : run.generation=0) (hw : R5StarDelayGeneration.Stoppable run.original.bits)
    (turn : Fin 4) (hL : 2 ≤ w.bits.length)
    (hbits : run.word.bits=w.bits) (hpar : run.parity=(R5TdnStructJ.par p).flip)
    (a b : StringMove) (ha : a ∈ P.moves turn) (hb : b ∈ Q.moves turn)
    (hxmax : a.1 0 ≤ 32*(w.bits.length:Int)) : a.1 ≠ pos 0 17 (-7)+b.1 := by
  have hlen : run.word.bits.length=w.bits.length := congrArg List.length hbits
  cases Q
  case delayStation r c =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.delay.injEq] at hQ
    have hr : r=run := hQ.2
    subst r
    intro he
    have hlo := delay_station_lower run c turn b hb
    have hy := congrFun he (1:Fin 3)
    change a.1 1=17+b.1 1 at hy
    have hga := tdm_high_geometry P w j mu p hc turn hL a ha (by omega)
    obtain ⟨z,hz,hbz⟩ := delay_station_geometry run c turn b hb
    rw [hpar] at hz
    have hpt := plus7_collision a b he
    rw [hbz] at hpt
    rcases hga with ⟨d,x,hx,hax⟩ | haR
    · have hread : d.val=c.val → run.word.bits[c.val]=w.bits[d.val] := by
        intro hdc
        simp only [hbits,hdc]
      rw [hax] at hpt
      exact R5StarTravelAdjacentConsistent.station_pair_positions_ne (R5TdnStructJ.par p)
        _ _ _ _ x z hx hz _ _ hread hpt
    · exact R5StarTravelAdjacentConsistent.travel_RS _ hL (R5TdnStructJ.par p).flip
        _ _ c.val (by rw [←hlen]; exact c.isLt) z hz _ haR hpt
  case delayIdle r ph hk =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.delay.injEq] at hQ
    have hr : r=run := hQ.2
    subst r
    exact False.elim (zero_not_idle run hg hw ph hk)
  case delayNew r d =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.delay.injEq] at hQ
    have hr : r=run := hQ.2
    subst r
    simpa only [Nat.cast_one,mul_one] using
      tdm_new_shift_ne P w j mu p hc run d turn hL hlen a b ha hb hxmax 1 le_rfl (-7)
  case delayTail r d hcont =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.delay.injEq] at hQ
    have hr : r=run := hQ.2
    subst r
    intro he
    have hlo := delay_tail_lower run d hcont turn (by rw [hlen]; exact hL) b hb
    have hy := congrFun he (1:Fin 3)
    change a.1 1=17+b.1 1 at hy
    have hga := tdm_high_geometry P w j mu p hc turn hL a ha (by omega)
    have hbR := delay_tail_native run d hcont turn (by rw [hlen]; exact hL) b hb
    rw [hlen] at hbR
    have hpt := plus7_collision a b he
    rcases hga with ⟨c,x,hx,hax⟩ | haR
    · rw [hax] at hpt
      exact R5StarTravelAdjacentConsistent.travel_SR _ hL (R5TdnStructJ.par p)
        _ _ c.val c.isLt x hx _ hbR hpt
    · exact R5StarTravelAdjacentConsistent.travel_RR _ hL _ _ haR hbR hpt
  all_goals simp [SourcePiece.context] at hQ

private theorem tdm_incoming_frames
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {ctx ctx' : RunContext} {f g : NativeFrame}
    (ht : segAt bay idx=.tdm stage) (hd : segAt bay (idx+1)=.dly stage)
    (hA : At n root bay s idx i ctx f) (hB : At n root bay s (idx+1) j ctx' g) :
    g=f.shift (pos 0 (17*(3+(j:Int)-i)) (-7*(3-(i:Int)))) := by
  obtain ⟨hhi,hz⟩ := R5StarOutgoingLegs.tdm_leg n bay hA.1 ht
  obtain ⟨_,hz',_⟩ := R5StarOutgoingLegs.dly_leg n bay hB.1 hd
  have h0 := R5StarOutgoingFrames.legFrame_advance n
    (Paper.GridLayout.slice.embed root.word.sender) s (legAt n bay idx) (i:Int) (2-(i:Int))
  have h1 := R5StarOutgoingEnvelope.seam' n root bay s hB.1
    (R5StarOutgoingEnvelope.not_dly_tdm ht) (by rw [hhi]; rfl) hz
  have h2 := fr_shift_zero n root bay s (idx+1) 0 j hz'
  have hi : (i:Int)+(2-(i:Int))=2 := by ring
  simp only [hz,hi] at h0
  have h0' : (fr n root bay s idx i).shift (pos 0 (17*(2-(i:Int))) (-7*(2-(i:Int))))=
      fr n root bay s idx 2 := by simpa only [fr,Nat.cast_ofNat] using h0
  rw [R5StarArmConsistent.at_frame_eq hA,R5StarArmConsistent.at_frame_eq hB]
  calc
    fr n root bay s (idx+1) j=(fr n root bay s (idx+1) 0).shift (pos 0 (17*(j:Int)) 0) := by
      simpa only [Nat.cast_zero,sub_zero] using h2.symm
    _=((fr n root bay s idx 2).shift (pos 0 17 (-7))).shift (pos 0 (17*(j:Int)) 0) := by rw [h1]
    _=(((fr n root bay s idx i).shift (pos 0 (17*(2-(i:Int))) (-7*(2-(i:Int))))).shift
        (pos 0 17 (-7))).shift (pos 0 (17*(j:Int)) 0) := by rw [h0']
    _=(fr n root bay s idx i).shift _ := by
      rw [shift_shift,shift_shift]
      congr 1
      funext d
      fin_cases d <;> simp [pos] <;> ring

/-- The original TDM2-to-DELAY leg interface. Both words, parity, final
and initial pass indices and the real negative-z frame shift are derived
from the same rooted At clauses, without a new handoff or bit premise. -/
theorem tdm_delay_legs_source_ne
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (ht : segAt bay idx=.tdm stage) (hd : segAt bay (idx+1)=.dly stage)
    (hA : At n root bay s idx i P.context f) (hB : At n root bay s (idx+1) j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) : f.place a.1 ≠ g.place b.1 := by
  have hclA := hA.2.2.2.2
  rw [ht] at hclA
  obtain ⟨_,hi3,p,hkind,hbitsA⟩ := hclA
  have hcP : P.context=⟨P.context.word,.tdm ⟨i,hi3⟩ false p⟩ :=
    congrArg (fun k => RunContext.mk P.context.word k) hkind
  have hclB := hB.2.2.2.2
  rw [hd] at hclB
  obtain ⟨run,hctxB,_,_,hgen,_,hbitsOriginal,_⟩ := hclB
  have hBrun : At n root bay s (idx+1) j ⟨run.word,.delay run⟩ g := by
    simpa only [←hctxB] using hB
  obtain ⟨_,_,_,hstop,_⟩ := R5StarDelayAdjacentConsistent.at_delay_source_data run g hBrun
  have hL : 2 ≤ P.context.word.bits.length := by
    rw [hA.2.2.1]
    exact R5StarOutgoingEnvelope.two_le_L n
  have hlen : run.word.bits.length=P.context.word.bits.length := by
    have hh := hB.2.2.1
    rw [hctxB] at hh
    exact hh.trans hA.2.2.1.symm
  have hf := tdm_incoming_frames ht hd hA hB
  have hturn : g.turn=f.turn := by rw [hf]; rfl
  have hb' : b ∈ Q.moves f.turn := by simpa only [hturn] using hb
  let gap : Nat := 3+j-i
  have hgap : 1 ≤ gap := by dsimp [gap]; omega
  have hcast : (gap:Int)=3+(j:Int)-i := by dsimp [gap]; omega
  have hstd := (R5StarArmConsistent.at_source_local_box hA ha).2
  rw [ht] at hstd
  have hxmax := hstd.2.1
  change a.1 0 ≤ 32*(ScaleR5.wordLengthR5 n:Int) at hxmax
  rw [←hA.2.2.1] at hxmax
  intro he
  rw [hf,R5StarPredSeams.frame_shift_place] at he
  have hp := place_inj f he
  rw [←hcast] at hp
  have hlow : -1 ≤ b.1 1 := by
    rcases delay_lower_or_new Q run hctxB f.turn (by rw [hlen]; exact hL) b hb' with hlo | ⟨d,rfl⟩
    · exact hlo
    · exact False.elim (tdm_new_shift_ne P P.context.word ⟨i,hi3⟩ false p hcP
        run d f.turn hL hlen a b ha hb' hxmax gap hgap _ hp)
  have hold := hstd.2.2.2.1
  change a.1 1 ≤ 25 at hold
  have hy := congrFun hp (1:Fin 3)
  change a.1 1=17*(gap:Int)+b.1 1 at hy
  have hgap1 : gap=1 := by omega
  have hfinal : i=2 ∧ j=0 := by dsimp [gap] at hgap1; constructor <;> omega
  obtain ⟨rfl,rfl⟩ := hfinal
  have hg : run.generation=0 := hgen
  have hbits : run.word.bits=P.context.word.bits := by
    change DelayStructuralWord.stageRow run.original.bits run.generation=_
    rw [hg]
    change run.original.bits=_
    exact hbitsOriginal.trans hbitsA.symm
  have hparA := hA.2.2.2.1
  have hparB := hB.2.2.2.1
  rw [hkind] at hparA
  rw [hctxB] at hparB
  change p=_ at hparA
  change run.entryParity.toBool=_ at hparB
  have hstep : R5StarOutgoingEnvelope.phi n bay (idx+1) 0=
      R5StarOutgoingEnvelope.phi n bay idx 2+1 := by
    simp only [R5StarOutgoingEnvelope.phi,R5StarOutgoingEnvelope.phiBase_succ n bay hA.1,
      ht,hd,R5StarOutgoingEnvelope.segFlips,R5StarOutgoingEnvelope.passFlips,Nat.add_zero]
  rw [hstep] at hparB
  have hpar0 : run.parity=run.entryParity := by simp [DelayRun.parity,hg]
  have hpar : run.parity=(R5TdnStructJ.par p).flip := by
    apply parity_inj
    change run.parity.toBool=(R5TdnStructJ.par p).flip.toBool
    rw [hpar0,R5StarOutgoingEnvelope.toBool_flip']
    have hpb : (R5TdnStructJ.par p).toBool=p := by cases p <;> rfl
    rw [hpb]
    exact hparB.trans (R5StarOutgoingEnvelope.bit_flip hparA).symm
  apply tdm_delay_zero_local_ne P Q P.context.word ⟨2,hi3⟩ false p hcP run hctxB hg
    hstop f.turn hL hbits hpar a b ha hb' hxmax
  norm_num only [hgap1,Nat.cast_one,mul_one,Nat.cast_ofNat,sub_self,sub_zero] at hp
  exact hp

#check tdm_delay_legs_source_ne
#print axioms tdm_delay_legs_source_ne
#print axioms tdm_high_geometry
#print axioms tdm_new_shift_ne
#print axioms tdm_delay_zero_local_ne

end Tile.Section4.Round3.R5StarDelayLegCrossConsistent
