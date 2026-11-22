/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Travel.AdjacentConsistent
import Tile.Construction.Progress.ColoredOneStep
import Tile.Construction.Passes.Tdm.TdnConsistent

/-! Low-band position projections of the original negatively sheared
TDM/TDN sources. Full emitted tiles and source spellings are retained up
to the position projection; no replacement TRAVEL execution is assumed. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Tdm.ShearBoundaryConsistent
open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Lift.Lift1J (Pt Ent)
open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headPiece headCell)
open Tile.Construction.Travel.AdjacentConsistent (trvCells)

/-- Only the four original station shapes are compared, at their actual
low coordinates. Widths, columns, words and pass indices remain symbolic. -/
private theorem station_low_checked (p b : Bool) :
    ((Tile.Construction.Passes.Tdn.StructJ.entsN p b).filter (fun e => decide (e.c.2.1 ≤ 8))).all
      (fun e => decide (e.c ∈ (Tile.Construction.Travel.J.entsT
          (Tile.Construction.Passes.Tdn.StructJ.par p) b b).map Ent.c)) = true := by
  cases p <;> cases b <;> decide

/-- The original negative station has an unchanged unsheared position
below the outer and north bridge bands. This identifies positions only. -/
theorem negative_station_low_unsheared (p b : Bool) (e : Ent)
    (he : e ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b) (hy : e.c.2.1 ≤ 8) :
    e.c ∈ (Tile.Construction.Travel.J.entsT (Tile.Construction.Passes.Tdn.StructJ.par p) b b).map
        Ent.c := by
  have hm : e ∈ (Tile.Construction.Passes.Tdn.StructJ.entsN p b).filter
      (fun e => decide (e.c.2.1 ≤ 8)) :=
    List.mem_filter.mpr ⟨he,by simpa only [decide_eq_true_eq] using hy⟩
  exact of_decide_eq_true (List.all_eq_true.mp (station_low_checked p b) e hm)

/-- Original fixed tail block, including its retained reset head. -/
private theorem tail_low_checked :
    (Tile.Construction.Passes.Tdn.RouteJ.cT.filter (fun q => decide (q.2.1 ≤ 8))).all
      (fun q => decide (q + (-31,0,0) ∈ (0,2,0) :: tailC)) = true := by decide

/-- Original first/middle lower path, west chain and fork. No list over
word lengths or controller states is evaluated. -/
private theorem segment_low_checked (first : Bool) :
    ((Tile.Construction.Passes.Tdn.RouteJ.cS first).filter (fun q => decide (q.2.1 ≤ 8))).all
      (fun q => decide (q + (-31,0,0) ∈ segC (if first then .first else .middle))) = true := by
  cases first <;> decide

/-- The reference LU has y=18 and contributes nothing to this low band. -/
private theorem head_low_checked :
    (Tile.Construction.Passes.Tdn.RouteJ.cH.filter (fun q => decide (q.2.1 ≤ 8))).all
      (fun q => decide (q + (1,0,0) ∈ headPiece.map Prod.fst)) = true := by decide

private theorem low_member {xs : List Pt} {q : Pt} {F : Pt → Prop} [DecidablePred F]
    (h : (xs.filter (fun q => decide (q.2.1 ≤ 8))).all (fun q => decide (F q)) = true)
    (hq : q ∈ xs) (hy : q.2.1 ≤ 8) : F q :=
  of_decide_eq_true (List.all_eq_true.mp h q
    (List.mem_filter.mpr ⟨hq,by simpa only [decide_eq_true_eq] using hy⟩))

private theorem offset_eq (q : Pt) (k : Nat) :
    q + Tile.Construction.Passes.Tdn.RouteJ.sh32 k = (q + (-31,0,0)) + sh (k+1) := by
  apply Prod.ext
  · simp only [Tile.Construction.Passes.Tdn.RouteJ.sh32,sh,Prod.fst_add,Prod.fst,Nat.cast_add,
      Nat.cast_one]
    ring
  · apply Prod.ext <;> simp [Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]

private theorem middle_mem (q : Pt) (hq : q ∈ segC .middle) (k m : Nat)
    (hk : 1 ≤ k) (hkm : k ≤ m) : q + sh k ∈ Tile.Construction.Passes.Out.BtermLiftJ.segsC m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Tile.Construction.Passes.Out.BtermLiftJ.segsC,List.mem_append]
    by_cases he : k=m+1
    · left
      exact List.mem_map.mpr ⟨q,hq,by rw [he]⟩
    · exact Or.inr (ih (by omega))

/-- Symbolic repetition of the original fixed source blocks. The full
negative route's reference LU is harmless only because this is a low-band
projection: no LU is added to the target emitted TRAVEL body. -/
theorem negative_cells_low_unsheared (L : Nat) (hL : 2 ≤ L) (q : Pt)
    (hq : q ∈ Tile.Construction.Passes.Tdn.RouteJ.cellsR L) (hy : q.2.1 ≤ 8) :
    q ∈ trvCells (L-1) := by
  have hlen : L-1+1=L := by omega
  unfold Tile.Construction.Passes.Tdn.RouteJ.cellsR at hq
  simp only [List.mem_append,List.mem_map,List.mem_flatMap,List.mem_reverse,List.mem_range] at hq
  change q ∈ headCell (L-1) :: Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells
      (L-1)
  simp only [List.mem_cons,Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,hlen,
    List.mem_append,List.mem_map]
  rcases hq with ⟨a,ha,rfl⟩ | ⟨i,hi,⟨a,ha,rfl⟩⟩ | ⟨a,ha,rfl⟩
  · have halow : a.2.1 ≤ 8 := by simpa [Tile.Construction.Passes.Tdn.RouteJ.sh32] using hy
    have hm := low_member tail_low_checked ha halow
    simp only [List.mem_cons] at hm
    have hoff : a + Tile.Construction.Passes.Tdn.RouteJ.sh32 ((L:Int)-1) =
        (a+(-31,0,0)) + sh L := by
      apply Prod.ext
      · simp [Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]; ring
      · apply Prod.ext <;> simp [Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]
    rcases hm with he | hm
    · left
      simpa only [headCell,hlen,he] using hoff
    · exact Or.inr (Or.inl ⟨_,hm,hoff.symm⟩)
  · have halow : a.2.1 ≤ 8 := by simpa [Tile.Construction.Passes.Tdn.RouteJ.sh32] using hy
    have hm := low_member (segment_low_checked (decide (i+1=L))) ha halow
    have hoff := offset_eq a i
    by_cases he : i+1=L
    · simp only [he,decide_true,ite_true] at hm
      exact Or.inr (Or.inr (Or.inl ⟨_,hm,by simpa only [he] using hoff.symm⟩))
    · simp only [decide_eq_false_iff_not.mpr he,ite_false] at hm
      exact Or.inr (Or.inr (Or.inr (Or.inl
        (hoff ▸ middle_mem _ hm (i+1) (L-1) (by omega) (by omega)))))
  · have halow : a.2.1 ≤ 8 := by simpa [Tile.Construction.Passes.Tdn.RouteJ.sh32] using hy
    have hm := low_member head_low_checked ha halow
    obtain ⟨v,hv,hve⟩ := List.mem_map.mp hm
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨_,⟨v,hv,hve⟩,?_⟩)))
    apply Prod.ext
    · simp [Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]
    · apply Prod.ext <;> simp [Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]

/-- Actual arbitrary-spelling routeBody membership, with every full tile
retained until projecting its position. No new source-key premise is used. -/
theorem negative_route_low_unsheared (L : Nat) (hL : 2 ≤ L)
    {Label : Type} [DecidableEq Label]
    (M : Tile.Checker.FiniteSingletonTrace.PhysicalTile 3
        Tile.Construction.Passes.Lift.Lift1RouteJ.LR →
      Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 Label)
    (a : Tile.Checker.FiniteSingletonTrace.PhysicalMove 3 Label)
    (ha : a ∈ Tile.Construction.Passes.Tdn.RouteJ.routeBody M L) (hy : a.1 1 ≤ 8) :
    Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈ trvCells (L-1) := by
  have hp := List.mem_map_of_mem (f := Prod.fst) ha
  have hf := Tile.Construction.Passes.Tdn.RouteJ.routeM_fst M L
  rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_split,List.map_append] at hf
  have hc : a.1 ∈ (Tile.Construction.Passes.Tdn.RouteJ.cellsR L).map P := by
    rw [←hf]
    exact List.mem_append_left _ hp
  obtain ⟨q,hq,heq⟩ := List.mem_map.mp hc
  have he : Tile.Construction.Passes.Lift.Lift1J.P3 a.1=q := by rw [←heq]; rfl
  rw [he]
  apply negative_cells_low_unsheared L hL q hq
  change (Tile.Construction.Passes.Lift.Lift1J.P3 a.1).2.1 ≤ 8 at hy
  rwa [he] at hy


open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion Engine StringMove)
open Tile.Construction.Passes.Lift.Lift1J (Parity)
open Tile.Construction.Chain.LiftOutBox (sx)
open Tile.Construction.Travel.AdjacentConsistent (up17)

/-- A position-only source projection. The station branch retains the
actual read bit and column; the route branch retains the emitted width. -/
private def LowGeometry (w : WordVersion) (p : Bool) (q : Position 3) : Prop :=
  (∃ (c : Fin w.bits.length) (e : Ent),
    e ∈ Tile.Construction.Travel.J.entsT (Tile.Construction.Passes.Tdn.StructJ.par p) w.bits[c.val]
        w.bits[c.val] ∧
    Tile.Construction.Passes.Lift.Lift1J.P3 q = sx (32*(c.val:Int)) e.c) ∨
  Tile.Construction.Passes.Lift.Lift1J.P3 q ∈ trvCells (w.bits.length-1)

private theorem station_low_geometry (w : WordVersion) (p : Bool)
    (c : Fin w.bits.length) (q : Position 3)
    (hq : q ∈ (Tile.Construction.Passes.Tdn.StructJ.entsN p w.bits[c.val]).map
      (fun e => P (sx (32*(c.val:Int)) e.c))) (hy : q 1 ≤ 8) :
    LowGeometry w p q := by
  obtain ⟨e,he,heq⟩ := List.mem_map.mp hq
  have hey : e.c.2.1 ≤ 8 := by rw [←heq] at hy; exact hy
  obtain ⟨z,hz,hze⟩ := List.mem_map.mp (negative_station_low_unsheared p _ e he hey)
  exact Or.inl ⟨c,z,hz,by rw [←heq,←hze]; rfl⟩

private theorem tdn_low_geometry (w : WordVersion) (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool) (turn : Fin 4) (hL : 2 ≤ w.bits.length) (a : StringMove)
    (ha : a ∈ (Tile.Construction.Arm.Passes.passPieces ⟨w,.tdn j p⟩).flatMap
      (fun P => P.moves turn)) (hy : a.1 1 ≤ 8) : LowGeometry w p a.1 := by
  obtain ⟨piece,hpiece,ham⟩ := List.mem_flatMap.mp ha
  simp only [Tile.Construction.Arm.Passes.passPieces,List.mem_append,List.mem_map,
      List.mem_singleton] at hpiece
  rcases hpiece with ⟨c,_,rfl⟩ | rfl
  · have hp := List.mem_map_of_mem (f := Prod.fst) ham
    rw [Tile.Construction.Passes.Tdm.TdnConsistent.tdnStation_positions] at hp
    exact station_low_geometry w p c a.1 hp hy
  · simp only [SourcePiece.moves,List.mem_map] at ham
    obtain ⟨m,hm,rfl⟩ := ham
    exact Or.inr (negative_route_low_unsheared _ hL _ m hm hy)

private theorem tdm_low_geometry (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool) (turn : Fin 4) (hL : 2 ≤ w.bits.length) (a : StringMove)
    (ha : a ∈ (Tile.Construction.Arm.Passes.passPieces ⟨w,.tdm j mode p⟩).flatMap
      (fun P => P.moves turn)) (hy : a.1 1 ≤ 8) : LowGeometry w p a.1 := by
  obtain ⟨piece,hpiece,ham⟩ := List.mem_flatMap.mp ha
  simp only [Tile.Construction.Arm.Passes.passPieces,List.mem_append,List.mem_map,
      List.mem_singleton] at hpiece
  rcases hpiece with ⟨c,_,rfl⟩ | rfl
  · have hp := List.mem_map_of_mem (f := Prod.fst) ham
    rw [Tile.Construction.Passes.Tdm.TdnConsistent.tdmStation_positions] at hp
    exact station_low_geometry w p c a.1 hp hy
  · simp only [SourcePiece.moves,List.mem_map] at ham
    obtain ⟨m,hm,rfl⟩ := ham
    exact Or.inr (negative_route_low_unsheared _ hL _ m hm hy)

private def TravelGeometry (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (q : Position 3) : Prop :=
  (∃ (c : Fin w.bits.length) (e : Ent),
    e ∈ Tile.Construction.Travel.J.entsT p w.bits[c.val]
      (Tile.Construction.Travel.TrvControl.written (Engine.stateAt (.travel mode) w.bits c.val)
          w.bits[c.val]) ∧
    Tile.Construction.Passes.Lift.Lift1J.P3 q = sx (32*(c.val:Int)) e.c) ∨
  Tile.Construction.Passes.Lift.Lift1J.P3 q ∈ trvCells (w.bits.length-1)

/-- Exact old emitted membership, using existing station and body source
projections and the existing whole-piece box producer. -/
private theorem travel_geometry (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (turn : Fin 4) (hL : 2 ≤ w.bits.length)
    (a : StringMove) (ha : a ∈ (Tile.Construction.Arm.Passes.travelPieces w p mode).flatMap
      (fun P => P.moves turn)) : TravelGeometry w p mode a.1 ∧ a.1 1 ≤ 25 := by
  classical
  obtain ⟨piece,hpiece,ham⟩ := List.mem_flatMap.mp ha
  simp only [Tile.Construction.Arm.Passes.travelPieces,List.mem_append,List.mem_map] at hpiece
  rcases hpiece with ⟨c,_,rfl⟩ | hpiece
  · have hp := List.mem_map_of_mem (f := Prod.fst) ham
    rw [Tile.Construction.Travel.Consistent.station_positions] at hp
    obtain ⟨e,he,heq⟩ := List.mem_map.mp hp
    exact ⟨Or.inl ⟨c,e,he,by rw [←heq]; rfl⟩,
      (Tile.Construction.Transport.PieceBoxStations.travelStation_box w p mode c turn ham).2.2.2.1⟩
  · by_cases hex : ∃ key, Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) w.bits) =
        some (.live key)
    · rw [dif_pos hex] at hpiece
      have hpiece' := List.mem_singleton.mp hpiece
      subst piece
      refine ⟨Or.inr ?_,?_⟩
      · rw [←Tile.Construction.Travel.AdjacentConsistent.travel_route_cells w p mode hex.choose
          hex.choose_spec turn]
        exact List.mem_map_of_mem ham
      · exact (Tile.Construction.Transport.PieceBoxRoutes.travelRoute_box w p mode hex.choose
          hex.choose_spec
          (by omega) turn ham).2.2.2.1
    · rw [dif_neg hex] at hpiece
      cases hpiece

private theorem par_toBool (p : Parity) : Tile.Construction.Passes.Tdn.StructJ.par p.toBool=p := by
  cases p <;> rfl

/-- The four old/new source comparisons use the checked unsheared
SS/SR/RS/RR lemmas only after the actual new source has entered its low band. -/
private theorem travel_negative_local_ne (w w' : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (turn : Fin 4) (hL : 2 ≤ w.bits.length)
    (hbits : w'.bits=Engine.output (.travel mode) w.bits)
    (a b : StringMove)
    (ha : a ∈ (Tile.Construction.Arm.Passes.travelPieces w p mode).flatMap (fun P => P.moves turn))
    (hb : b.1 1 ≤ 8 → LowGeometry w' p.flip.toBool b.1) :
    a.1 ≠ Tile.Checker.TreeStock.pos 0 17 0 + b.1 := by
  obtain ⟨hga,hay⟩ := travel_geometry w p mode turn hL a ha
  have hlen : w'.bits.length=w.bits.length := by
    rw [hbits,Tile.Construction.Passes.Delay.Generation.output_length]
  intro he
  have hpt : Tile.Construction.Passes.Lift.Lift1J.P3 a.1 =
      up17 (Tile.Construction.Passes.Lift.Lift1J.P3 b.1) := by
    have hh := congrArg Tile.Construction.Passes.Lift.Lift1J.P3 he
    simpa [Tile.Construction.Passes.Lift.Lift1J.P3,Tile.Checker.TreeStock.pos,Pi.add_apply,up17]
        using hh
  have hby : b.1 1 ≤ 8 := by
    have hh := congrFun he (1:Fin 3)
    change a.1 1 = 17+b.1 1 at hh
    omega
  have hgb := hb hby
  simp only [LowGeometry,par_toBool] at hgb
  rcases hga with ⟨c,x,hx,hax⟩ | haR
  · rcases hgb with ⟨d,z,hz,hbz⟩ | hbR
    · have hc : c.val=d.val → w'.bits[d.val] =
          Tile.Construction.Travel.TrvControl.written (Engine.stateAt (.travel mode) w.bits c.val)
              w.bits[c.val] := by
        intro hcd
        simpa only [hbits,←hcd] using Tile.Construction.Travel.AdjacentConsistent.travel_output_get
            w.bits mode c.val c.isLt
      rw [hax,hbz] at hpt
      exact Tile.Construction.Travel.AdjacentConsistent.station_pair_positions_ne p _ _ _ _ x z hx
          hz _ _ hc hpt
    · rw [hlen] at hbR
      rw [hax] at hpt
      exact Tile.Construction.Travel.AdjacentConsistent.travel_SR _ hL p _ _ c.val c.isLt x hx _ hbR
          hpt
  · rcases hgb with ⟨d,z,hz,hbz⟩ | hbR
    · rw [hbz] at hpt
      exact Tile.Construction.Travel.AdjacentConsistent.travel_RS _ hL p.flip _ _ d.val
        (by rw [←hlen]; exact d.isLt) z hz _ haR hpt
    · rw [hlen] at hbR
      exact Tile.Construction.Travel.AdjacentConsistent.travel_RR _ hL _ _ haR hbR hpt

/-- Full original TRAVEL to original TDN source comparison. The actual
next bit list suffices; no identification of WordVersion metadata occurs. -/
theorem travel_tdn_bits_local_ne (w w' : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (j : Tile.Construction.Passes.Tdn.Core.Pass)
        (turn : Fin 4)
    (hL : 2 ≤ w.bits.length) (hbits : w'.bits=Engine.output (.travel mode) w.bits)
    (a b : StringMove)
    (ha : a ∈ (Tile.Construction.Arm.Passes.travelPieces w p mode).flatMap (fun P => P.moves turn))
    (hb : b ∈ (Tile.Construction.Arm.Passes.passPieces ⟨w',.tdn j p.flip.toBool⟩).flatMap
      (fun P => P.moves turn)) : a.1 ≠ Tile.Checker.TreeStock.pos 0 17 0 + b.1 :=
  travel_negative_local_ne w w' p mode turn hL hbits a b ha
    (tdn_low_geometry w' j p.flip.toBool turn (by
      rw [hbits,Tile.Construction.Passes.Delay.Generation.output_length]; exact hL) b hb)

/-- The same full-source result for TDM, retaining its actual mode/pass
and spelled routeBody. Entry shift is +17 in y and zero in z. -/
theorem travel_tdm_bits_local_ne (w w' : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (j : Tile.Construction.Passes.Tdm.Core.Pass)
        (mu : Bool) (turn : Fin 4)
    (hL : 2 ≤ w.bits.length) (hbits : w'.bits=Engine.output (.travel mode) w.bits)
    (a b : StringMove)
    (ha : a ∈ (Tile.Construction.Arm.Passes.travelPieces w p mode).flatMap (fun P => P.moves turn))
    (hb : b ∈ (Tile.Construction.Arm.Passes.passPieces ⟨w',.tdm j mu p.flip.toBool⟩).flatMap
      (fun P => P.moves turn)) : a.1 ≠ Tile.Checker.TreeStock.pos 0 17 0 + b.1 :=
  travel_negative_local_ne w w' p mode turn hL hbits a b ha
    (tdm_low_geometry w' j mu p.flip.toBool turn (by
      rw [hbits,Tile.Construction.Passes.Delay.Generation.output_length]; exact hL) b hb)


/-- Inverse of the positive source shear, on the high band only. -/
def un7 (q : Pt) : Pt := (q.1,q.2.1,q.2.2-7)

private theorem un7_sx (d : Int) (q : Pt) : un7 (sx d q)=sx d (un7 q) := rfl

private theorem positive_station_high_checked (p : Parity) (b : Bool) :
    ((Tile.Construction.Passes.Lift.Lift1J.ents p b b).filter (fun e => decide (16 ≤ e.c.2.1))).all
      (fun e => decide (un7 e.c ∈ (Tile.Construction.Travel.J.entsT p b b).map Ent.c)) = true := by
  cases p <;> cases b <;> decide

/-- The original COPY shape keeps the north17 construction; only the
outer +7 shear is undone for original high-band vertices. -/
theorem copy_station_high_unshift (p : Parity) (b : Bool) (e : Ent)
    (he : e ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b b) (hy : 16 ≤ e.c.2.1) :
    un7 e.c ∈ (Tile.Construction.Travel.J.entsT p b b).map Ent.c := by
  exact of_decide_eq_true (List.all_eq_true.mp (positive_station_high_checked p b) e
    (List.mem_filter.mpr ⟨he,by simpa only [decide_eq_true_eq] using hy⟩))

private def positiveTail : List Pt := Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
    Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf
private def positiveSegment (first : Bool) : List Pt :=
  (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR
      first ++ Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
      Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf
private def positiveHead : List Pt := Tile.Construction.Passes.Lift.Lift1RouteJ.HR.map
    Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf

private theorem positive_tail_below :
    positiveTail.all (fun q => decide (q.2.1 < 16)) = true := by decide

private theorem positive_segment_high_checked (first : Bool) :
    ((positiveSegment first).filter (fun q => decide (16 ≤ q.2.1))).all
      (fun q => decide (un7 q + (-31,0,0) ∈ segC (if first then .first else .middle))) = true := by
  cases first <;> decide

/-- This is the actual emitted HR block, without the prospective LU. -/
private theorem positive_head_high_checked :
    (positiveHead.filter (fun q => decide (16 ≤ q.2.1))).all
      (fun q => decide (un7 q + (1,0,0) ∈ headPiece.map Prod.fst)) = true := by decide


private theorem high_member {xs : List Pt} {q : Pt} {F : Pt → Prop} [DecidablePred F]
    (h : (xs.filter (fun q => decide (16 ≤ q.2.1))).all (fun q => decide (F q)) = true)
    (hq : q ∈ xs) (hy : 16 ≤ q.2.1) : F q :=
  of_decide_eq_true (List.all_eq_true.mp h q
    (List.mem_filter.mpr ⟨hq,by simpa only [decide_eq_true_eq] using hy⟩))

private theorem positive_route_cells (L : Nat) :
    (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR L).map
        Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf =
      positiveTail.map (sx (32*(L:Int)-32)) ++
      (List.range L).reverse.flatMap (fun i =>
        (positiveSegment (decide (i+1=L))).map (sx (32*(i:Int)))) ++ positiveHead := by
  simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.routeR,List.map_append,List.map_flatMap,
    Tile.Construction.Passes.Lift.PaintLiftGeom.txR_cells,positiveTail,positiveSegment,positiveHead]

private theorem positive_offset (q : Pt) (k : Nat) :
    un7 (sx (32*(k:Int)) q) = (un7 q+(-31,0,0))+sh (k+1) := by
  apply Prod.ext
  · simp [un7,sx,sh]; ring
  · apply Prod.ext <;> simp [un7,sx,sh]

/-- The high band of the actual emitted positive route. Symbolic
segment repetitions are preserved, and HR contains no next-pass LU. -/
theorem copy_route_high_unshift (L : Nat) (hL : 2 ≤ L) (q : Pt)
    (hq : q ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR L).map
        Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf)
    (hy : 16 ≤ q.2.1) : un7 q ∈ trvCells (L-1) := by
  have hlen : L-1+1=L := by omega
  rw [positive_route_cells] at hq
  simp only [List.mem_append,List.mem_flatMap,List.mem_map,List.mem_reverse,List.mem_range] at hq
  change un7 q ∈ headCell (L-1) ::
      Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells (L-1)
  simp only [List.mem_cons,Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,hlen,
    List.mem_append,List.mem_map]
  rcases hq with (⟨a,ha,rfl⟩ | ⟨i,hi,⟨a,ha,rfl⟩⟩) | ha
  · have hlo := of_decide_eq_true (List.all_eq_true.mp positive_tail_below a ha)
    change a.2.1 < 16 at hlo
    change 16 ≤ a.2.1 at hy
    omega
  · have hm := high_member (positive_segment_high_checked (decide (i+1=L))) ha hy
    have hoff := positive_offset a i
    by_cases he : i+1=L
    · simp only [he,decide_true,ite_true] at hm
      exact Or.inr (Or.inr (Or.inl ⟨_,hm,by simpa only [he] using hoff.symm⟩))
    · simp only [decide_eq_false_iff_not.mpr he,ite_false] at hm
      exact Or.inr (Or.inr (Or.inr (Or.inl
        (hoff ▸ middle_mem _ hm (i+1) (L-1) (by omega) (by omega)))))
  · have hm := high_member positive_head_high_checked ha hy
    obtain ⟨v,hv,hve⟩ := List.mem_map.mp hm
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨_,⟨v,hv,hve⟩,?_⟩)))
    apply Prod.ext
    · simp [sh]
    · apply Prod.ext <;> simp [sh]

/-- Indexed COPY station membership retains the actual input bit;
the general stations membership theorem deliberately forgets this data. -/
private theorem copy_stations_member (p : Parity) :
    ∀ (bits : List Bool) (i : Nat) (q : Pt),
      q ∈ Tile.Construction.Chain.LiftOutBox.stations (Tile.Construction.Chain.LiftOutBox.liftSt
          (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p))
        i (bits.map (fun b => (b,b))) →
      ∃ (c : Fin bits.length) (e : Ent), e ∈ Tile.Construction.Passes.Lift.Lift1J.ents p bits[c.val]
          bits[c.val] ∧
        q = sx (32*((i+c.val:Nat):Int)) e.c := by
  intro bits
  induction bits with
  | nil => intro i q hq; simp [Tile.Construction.Chain.LiftOutBox.stations] at hq
  | cons b bits ih =>
    intro i q hq
    simp only [List.map_cons,Tile.Construction.Chain.LiftOutBox.stations,List.mem_append,
        List.mem_map] at hq
    rcases hq with ⟨u,hu,rfl⟩ | hq
    · rw [Tile.Construction.Passes.Lift.CopyConsistent.station_template] at hu
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
      exact ⟨⟨0,by simp⟩,e,he,by simp only [Nat.add_zero]⟩
    · obtain ⟨c,e,he,heq⟩ := ih (i+1) q hq
      refine ⟨⟨c.val+1,by simp only [List.length_cons]; omega⟩,e,?_,?_⟩
      · simpa only [List.getElem_cons_succ] using he
      · have hi : i+1+c.val=i+(c.val+1) := by omega
        simpa only [hi] using heq

/-- Actual full COPY source membership, projected after undoing only
its outer high-band shear. The original row bit and column remain indexed. -/
private theorem copy_high_geometry (w : WordVersion) (p : Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (turn : Fin 4)
    (hL : 2 ≤ w.bits.length) (a : StringMove)
    (ha : a ∈ (SourcePiece.copy w p j mu).moves turn) (hy : 16 ≤ a.1 1) :
    (∃ (c : Fin w.bits.length) (e : Ent), e ∈ Tile.Construction.Travel.J.entsT p w.bits[c.val]
        w.bits[c.val] ∧
      un7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1)=sx (32*(c.val:Int)) e.c) ∨
    un7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1) ∈ trvCells (w.bits.length-1) := by
  have hw : w.bits ≠ [] := by intro he; rw [he] at hL; simp at hL
  have hp := List.mem_map_of_mem (f := fun a : StringMove =>
      Tile.Construction.Passes.Lift.Lift1J.P3 a.1) ha
  simp only [SourcePiece.moves,List.map_map,Function.comp_def] at hp
  change Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈
      (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mu w.bits).map
      Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf at hp
  rw [Tile.Construction.Passes.Lift.PaintLiftGeom.copy_pass_cells p j mu w.bits hw] at hp
  simp only [Tile.Construction.Chain.LiftOutBox.liftPass,List.length_map,List.mem_append] at hp
  rcases hp with hs | hr
  · obtain ⟨c,e,he,heq⟩ := copy_stations_member p w.bits 0 _ hs
    have hey : 16 ≤ e.c.2.1 := by
      change 16 ≤ (Tile.Construction.Passes.Lift.Lift1J.P3 a.1).2.1 at hy
      rw [heq] at hy
      exact hy
    obtain ⟨z,hz,hze⟩ := List.mem_map.mp (copy_station_high_unshift p _ e he hey)
    left
    refine ⟨c,z,hz,?_⟩
    rw [heq,un7_sx,←hze]
    simp only [Nat.zero_add]
  · right
    rw [←Tile.Construction.Passes.Lift.PaintLiftGeom.route_cells
        (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p) w.bits.length (by omega)] at hr
    exact copy_route_high_unshift _ hL _ hr hy


private theorem travel_y_lower (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (turn : Fin 4) (hL : 2 ≤ w.bits.length)
    (a : StringMove) (ha : a ∈ (Tile.Construction.Arm.Passes.travelPieces w p mode).flatMap
      (fun P => P.moves turn)) : -1 ≤ a.1 1 := by
  classical
  obtain ⟨piece,hpiece,ham⟩ := List.mem_flatMap.mp ha
  simp only [Tile.Construction.Arm.Passes.travelPieces,List.mem_append,List.mem_map] at hpiece
  rcases hpiece with ⟨c,_,rfl⟩ | hpiece
  · exact (Tile.Construction.Transport.PieceBoxStations.travelStation_box w p mode c turn ham).2.2.1
  · by_cases hex : ∃ key, Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) w.bits) =
        some (.live key)
    · rw [dif_pos hex] at hpiece
      have hpiece' := List.mem_singleton.mp hpiece
      subst piece
      exact (Tile.Construction.Transport.PieceBoxRoutes.travelRoute_box w p mode hex.choose
          hex.choose_spec
        (by omega) turn ham).2.2.1
    · rw [dif_neg hex] at hpiece
      cases hpiece

/-- Original COPY1 versus the actual TRAVEL entry word at shift +17/+7.
Only bit lists are coupled; no full-tile or word metadata equality is inferred. -/
theorem copy1_travel_bits_local_ne (w w' : WordVersion) (p : Parity)
    (mode' : Tile.Construction.Travel.TrvKey.Mode) (turn : Fin 4) (hL : 2 ≤ w.bits.length)
    (hbits : w'.bits=w.bits) (a b : StringMove)
    (ha : a ∈ (SourcePiece.copy w p 1 false).moves turn)
    (hb : b ∈ (Tile.Construction.Arm.Passes.travelPieces w' p.flip mode').flatMap
        (fun P => P.moves turn)) :
    a.1 ≠ Tile.Checker.TreeStock.pos 0 17 7+b.1 := by
  have hL' : 2 ≤ w'.bits.length := by rw [hbits]; exact hL
  have hby := travel_y_lower w' p.flip mode' turn hL' b hb
  intro he
  have hay : 16 ≤ a.1 1 := by
    have hy := congrFun he (1:Fin 3)
    change a.1 1=17+b.1 1 at hy
    omega
  have hpt : un7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1)=up17
      (Tile.Construction.Passes.Lift.Lift1J.P3 b.1) := by
    have hh := congrArg (fun q => un7 (Tile.Construction.Passes.Lift.Lift1J.P3 q)) he
    simpa [un7,Tile.Construction.Passes.Lift.Lift1J.P3,Tile.Checker.TreeStock.pos,Pi.add_apply,up17]
        using hh
  have hga := copy_high_geometry w p 1 false turn hL a ha hay
  have hgb := (travel_geometry w' p.flip mode' turn hL' b hb).1
  rcases hga with ⟨c,x,hx,hax⟩ | haR
  · rcases hgb with ⟨d,z,hz,hbz⟩ | hbR
    · have hc : c.val=d.val → w'.bits[d.val]=w.bits[c.val] := by
        intro hcd
        simp only [hbits,hcd]
      rw [hax,hbz] at hpt
      exact Tile.Construction.Travel.AdjacentConsistent.station_pair_positions_ne p _ _ _ _ x z hx
          hz _ _ hc hpt
    · rw [hbits] at hbR
      rw [hax] at hpt
      exact Tile.Construction.Travel.AdjacentConsistent.travel_SR _ hL p _ _ c.val c.isLt x hx _ hbR
          hpt
  · rcases hgb with ⟨d,z,hz,hbz⟩ | hbR
    · rw [hbz] at hpt
      exact Tile.Construction.Travel.AdjacentConsistent.travel_RS _ hL p.flip _ _ d.val
        (by rw [←hbits]; exact d.isLt) z hz _ haR hpt
    · rw [hbits] at hbR
      exact Tile.Construction.Travel.AdjacentConsistent.travel_RR _ hL _ _ haR hbR hpt

#check copy1_travel_bits_local_ne
#print axioms copy1_travel_bits_local_ne
#print axioms copy_high_geometry
#check copy_route_high_unshift
#print axioms copy_route_high_unshift
#check copy_station_high_unshift
#print axioms copy_station_high_unshift
#print axioms positive_station_high_checked
#print axioms positive_tail_below
#print axioms positive_segment_high_checked
#print axioms positive_head_high_checked
#check travel_tdn_bits_local_ne
#check travel_tdm_bits_local_ne
#print axioms travel_tdn_bits_local_ne
#print axioms travel_tdm_bits_local_ne
#check negative_cells_low_unsheared
#check negative_route_low_unsheared
#print axioms negative_cells_low_unsheared
#print axioms negative_route_low_unsheared
#check negative_station_low_unsheared
#print axioms negative_station_low_unsheared
#print axioms station_low_checked
#print axioms tail_low_checked
#print axioms segment_low_checked
#print axioms head_low_checked
end Tile.Construction.Passes.Tdm.ShearBoundaryConsistent
