/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Delay.LegCrossConsistent
import Tile.Construction.Chain.FactsOfEnvelope

/-! Same-leg comparisons retain the original LIFT/COPY and TDM/TDN
sources. Only the old outer shear is inverted in its actual high band;
the next source is projected in its unchanged low band. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Tdm.ShearedSameLegConsistent
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (Pt Ent Parity)
open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headPiece headCell)
open Tile.Construction.Chain.LiftOutBox (sx)
open Tile.Construction.Travel.AdjacentConsistent (trvCells up17)
open Tile.Construction.Passes.Tdm.ShearBoundaryConsistent (un7)

/-- Eight original parity/read/write shapes; the writer need not copy. -/
private theorem positive_high_checked (p : Parity) (b v : Bool) :
    ((Tile.Construction.Passes.Lift.Lift1J.ents p b v).filter (fun e => decide (16 ≤ e.c.2.1))).all
      (fun e => decide (un7 e.c ∈ (Tile.Construction.Travel.J.entsT p b v).map Ent.c)) = true := by
  cases p <;> cases b <;> cases v <;> decide

/-- Original LIFT1 high vertices, with the actual written bit retained. -/
theorem positive_station_high_unsheared (p : Parity) (b v : Bool) (e : Ent)
    (he : e ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b v) (hy : 16 ≤ e.c.2.1) :
    un7 e.c ∈ (Tile.Construction.Travel.J.entsT p b v).map Ent.c := by
  exact of_decide_eq_true (List.all_eq_true.mp (positive_high_checked p b v) e
    (List.mem_filter.mpr ⟨he,by simpa only [decide_eq_true_eq] using hy⟩))

/-- Each next positive pass is an actual identity COPY station. -/
private theorem positive_low_checked (p : Parity) (b : Bool) :
    ((Tile.Construction.Passes.Lift.Lift1J.ents p b b).filter (fun e => decide (e.c.2.1 ≤ 8))).all
      (fun e => decide (e.c ∈ (Tile.Construction.Travel.J.entsT p b b).map Ent.c)) = true := by
  cases p <;> cases b <;> decide

theorem copy_station_low_unsheared (p : Parity) (b : Bool) (e : Ent)
    (he : e ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b b) (hy : e.c.2.1 ≤ 8) :
    e.c ∈ (Tile.Construction.Travel.J.entsT p b b).map Ent.c := by
  exact of_decide_eq_true (List.all_eq_true.mp (positive_low_checked p b) e
    (List.mem_filter.mpr ⟨he,by simpa only [decide_eq_true_eq] using hy⟩))

private def positiveTail : List Pt := Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
    Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf
private def positiveSegment (first : Bool) : List Pt :=
  (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR
      first ++ Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
      Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf
private def positiveHead : List Pt := Tile.Construction.Passes.Lift.Lift1RouteJ.HR.map
    Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf

private theorem positive_tail_low_checked :
    (positiveTail.filter (fun q => decide (q.2.1 ≤ 8))).all
      (fun q => decide (q+(-31,0,0) ∈ (0,2,0)::tailC)) = true := by decide

private theorem positive_segment_low_checked (first : Bool) :
    ((positiveSegment first).filter (fun q => decide (q.2.1 ≤ 8))).all
      (fun q => decide (q+(-31,0,0) ∈ segC (if first then .first else .middle))) = true := by
  cases first <;> decide

/-- HR is the original emitted head, with no prospective next LU. -/
private theorem positive_head_low_checked :
    (positiveHead.filter (fun q => decide (q.2.1 ≤ 8))).all
      (fun q => decide (q+(1,0,0) ∈ headPiece.map Prod.fst)) = true := by decide

private theorem low_member {xs : List Pt} {q : Pt} {F : Pt → Prop} [DecidablePred F]
    (h : (xs.filter (fun q => decide (q.2.1 ≤ 8))).all (fun q => decide (F q)) = true)
    (hq : q ∈ xs) (hy : q.2.1 ≤ 8) : F q :=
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

private theorem middle_mem (q : Pt) (hq : q ∈ segC .middle) (k m : Nat)
    (hk : 1 ≤ k) (hkm : k ≤ m) : q+sh k ∈ Tile.Construction.Passes.Out.BtermLiftJ.segsC m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Tile.Construction.Passes.Out.BtermLiftJ.segsC,List.mem_append]
    by_cases he : k=m+1
    · exact Or.inl (List.mem_map.mpr ⟨q,hq,by rw [he]⟩)
    · exact Or.inr (ih (by omega))

private theorem source_offset (q : Pt) (k : Nat) :
    sx (32*(k:Int)) q = (q+(-31,0,0))+sh (k+1) := by
  apply Prod.ext
  · simp [sx,sh]; ring
  · apply Prod.ext <;> simp [sx,sh]

/-- Symbolic original positive route assembly in the unchanged low band.
Width and reversed segment repetitions remain arbitrary. -/
theorem copy_route_low_unsheared (L : Nat) (hL : 2 ≤ L) (q : Pt)
    (hq : q ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR L).map
        Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf)
    (hy : q.2.1 ≤ 8) : q ∈ trvCells (L-1) := by
  have hlen : L-1+1=L := by omega
  rw [positive_route_cells] at hq
  simp only [List.mem_append,List.mem_flatMap,List.mem_map,List.mem_reverse,List.mem_range] at hq
  change q ∈ headCell (L-1) :: Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells
      (L-1)
  simp only [List.mem_cons,Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,hlen,
    List.mem_append,List.mem_map]
  rcases hq with (⟨a,ha,rfl⟩ | ⟨i,hi,⟨a,ha,rfl⟩⟩) | ha
  · have halow : a.2.1 ≤ 8 := hy
    have hm := low_member positive_tail_low_checked ha halow
    simp only [List.mem_cons] at hm
    have hoff : sx (32*(L:Int)-32) a = (a+(-31,0,0))+sh L := by
      apply Prod.ext
      · simp [sx,sh]; ring
      · apply Prod.ext <;> simp [sx,sh]
    rcases hm with he | hm
    · exact Or.inl (by simpa only [headCell,hlen,he] using hoff)
    · exact Or.inr (Or.inl ⟨_,hm,hoff.symm⟩)
  · have halow : a.2.1 ≤ 8 := hy
    have hm := low_member (positive_segment_low_checked (decide (i+1=L))) ha halow
    have hoff := source_offset a i
    by_cases he : i+1=L
    · simp only [he,decide_true,ite_true] at hm
      exact Or.inr (Or.inr (Or.inl ⟨_,hm,by simpa only [he] using hoff.symm⟩))
    · simp only [decide_eq_false_iff_not.mpr he,ite_false] at hm
      exact Or.inr (Or.inr (Or.inr (Or.inl
        (hoff ▸ middle_mem _ hm (i+1) (L-1) (by omega) (by omega)))))
  · have hm := low_member positive_head_low_checked ha hy
    obtain ⟨v,hv,hve⟩ := List.mem_map.mp hm
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨_,⟨v,hv,hve⟩,?_⟩)))
    apply Prod.ext
    · simp [sh]
    · apply Prod.ext <;> simp [sh]


open Tile.Construction.Passes.Out.OutgoingSource (WordVersion SourcePiece Engine StringMove
    NativeFrame RunContext bitRun)

private def NativeGeometry (L : Nat) (p : Parity) (read write : Fin L → Bool) (q : Pt) : Prop :=
  (∃ (c : Fin L) (e : Ent), e ∈ Tile.Construction.Travel.J.entsT p (read c) (write c) ∧
    q=sx (32*(c.val:Int)) e.c) ∨ q ∈ trvCells (L-1)

/-- Indexed source-template membership, before any position band is used. -/
private theorem indexed_stations_member (p : Parity) :
    ∀ (shapes : List (Bool × Bool)) (i : Nat) (q : Pt),
      q ∈ Tile.Construction.Chain.LiftOutBox.stations (Tile.Construction.Chain.LiftOutBox.liftSt
          (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p)) i shapes →
      ∃ (c : Fin shapes.length) (e : Ent),
        e ∈ Tile.Construction.Passes.Lift.Lift1J.ents p shapes[c.val].1 shapes[c.val].2 ∧
        q=sx (32*((i+c.val:Nat):Int)) e.c := by
  intro shapes
  induction shapes with
  | nil => intro i q hq; simp [Tile.Construction.Chain.LiftOutBox.stations] at hq
  | cons shape shapes ih =>
    intro i q hq
    simp only [Tile.Construction.Chain.LiftOutBox.stations,List.mem_append,List.mem_map] at hq
    rcases hq with ⟨u,hu,rfl⟩ | hq
    · rw [Tile.Construction.Passes.Lift.CopyConsistent.station_template] at hu
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
      exact ⟨⟨0,by simp⟩,e,he,by simp only [Nat.add_zero]⟩
    · obtain ⟨c,e,he,heq⟩ := ih (i+1) q hq
      refine ⟨⟨c.val+1,by simp only [List.length_cons];omega⟩,e,?_,?_⟩
      · simpa only [List.getElem_cons_succ] using he
      · have hi : i+1+c.val=i+(c.val+1) := by omega
        simpa only [hi] using heq

private theorem shapes_get? (p : Parity) :
    ∀ (bits : List Bool) (st : Tile.Construction.Passes.Lift.Lft1Control.State) (c : Nat),
      (Tile.Construction.Passes.Lift.PaintLiftGeom.shapes p st bits)[c]? =
        bits[c]?.map (fun b => (b,Tile.Construction.Passes.Lift.Lft1Control.written
          (Tile.Construction.Passes.Out.OutgoingSource.controlAt (Engine.delta .lift1) st bits c)
              b)) := by
  intro bits
  induction bits with
  | nil => intro st c; simp [Tile.Construction.Passes.Lift.PaintLiftGeom.shapes]
  | cons b bits ih =>
    intro st c
    cases c with
    | zero => simp [Tile.Construction.Passes.Lift.PaintLiftGeom.shapes,
        Tile.Construction.Passes.Out.OutgoingSource.controlAt,bitRun]
    | succ c =>
      simpa only [Tile.Construction.Passes.Lift.PaintLiftGeom.shapes,List.getElem?_cons_succ,
          Tile.Construction.Passes.Out.OutgoingSource.controlAt,
        List.take_succ_cons,bitRun,
            Engine.delta] using ih (Tile.Construction.Passes.Lift.Lft1Control.step st b) c

private theorem shapes_get (p : Parity) (bits : List Bool)
    (st : Tile.Construction.Passes.Lift.Lft1Control.State)
    (c : Fin bits.length) :
    (Tile.Construction.Passes.Lift.PaintLiftGeom.shapes p st bits)[c.val]'(by
        rw [Tile.Construction.Passes.Lift.PaintLiftGeom.shapes_length];exact c.isLt) =
      (bits[c.val],Tile.Construction.Passes.Lift.Lft1Control.written
          (Tile.Construction.Passes.Out.OutgoingSource.controlAt (Engine.delta .lift1) st bits
          c.val) bits[c.val]) := by
  have hsc : c.val < (Tile.Construction.Passes.Lift.PaintLiftGeom.shapes p st bits).length := by
    rw [Tile.Construction.Passes.Lift.PaintLiftGeom.shapes_length];exact c.isLt
  have h := shapes_get? p bits st c.val
  simpa only [List.getElem?_eq_getElem c.isLt,List.getElem?_eq_getElem hsc,
    Option.map_some,Option.some.injEq] using h

private theorem liftPass_member (p : Parity) (shapes : List (Bool × Bool))
    (hn : 1 ≤ shapes.length) (q : Pt)
    (hq : q ∈ Tile.Construction.Chain.LiftOutBox.liftPass
        (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p) shapes) :
    (∃ (c : Fin shapes.length) (e : Ent),
      e ∈ Tile.Construction.Passes.Lift.Lift1J.ents p shapes[c.val].1 shapes[c.val].2 ∧
          q=sx (32*(c.val:Int)) e.c) ∨
      q ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR shapes.length).map
          Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf := by
  simp only [Tile.Construction.Chain.LiftOutBox.liftPass,List.mem_append] at hq
  rcases hq with hs | hr
  · obtain ⟨c,e,he,heq⟩ := indexed_stations_member p shapes 0 q hs
    exact Or.inl ⟨c,e,he,by simpa only [Nat.zero_add] using heq⟩
  · exact Or.inr (by rwa [Tile.Construction.Passes.Lift.PaintLiftGeom.route_cells
      (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p) shapes.length hn])

private theorem un7_sx (d : Int) (q : Pt) : un7 (sx d q)=sx d (un7 q) := rfl

/-- The original LIFT1 writer's actual input prefix remains indexed. -/
private theorem lift_high_geometry (w : WordVersion) (p : Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 w.bits)=some key)
    (turn : Fin 4) (hL : 2 ≤ w.bits.length) (a : StringMove)
    (ha : a ∈ (SourcePiece.lift1 w p key live).moves turn) (hy : 16 ≤ a.1 1) :
    NativeGeometry w.bits.length p (fun c => w.bits[c.val])
      (fun c => Tile.Construction.Passes.Lift.Lft1Control.written
          (Engine.stateAt .lift1 w.bits c.val) w.bits[c.val])
      (un7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1)) := by
  have hw : w.bits ≠ [] := by intro he;rw [he] at hL;simp at hL
  have hp := List.mem_map_of_mem (f := fun a : StringMove =>
      Tile.Construction.Passes.Lift.Lift1J.P3 a.1) ha
  simp only [SourcePiece.moves,List.map_map,Function.comp_def] at hp
  change Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈
      (Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p key w.bits).map
      Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf at hp
  rw [Tile.Construction.Passes.Lift.PaintLiftGeom.lift1_pass_cells p key w.bits hw] at hp
  have hshape := liftPass_member p (Tile.Construction.Passes.Lift.PaintLiftGeom.shapes p
      Tile.Construction.Passes.Lift.Lft1Control.initial w.bits)
    (by rw [Tile.Construction.Passes.Lift.PaintLiftGeom.shapes_length];omega) _ hp
  rcases hshape with ⟨c,e,he,heq⟩ | hr
  · have hc : c.val < w.bits.length := by simpa only [Tile.Construction.Passes.Lift.PaintLiftGeom.shapes_length] using c.isLt
    let d : Fin w.bits.length := ⟨c.val,hc⟩
    have hg := shapes_get p w.bits Tile.Construction.Passes.Lift.Lft1Control.initial d
    rw [hg] at he
    change e ∈ Tile.Construction.Passes.Lift.Lift1J.ents p w.bits[d.val]
      (Tile.Construction.Passes.Lift.Lft1Control.written (Engine.stateAt .lift1 w.bits d.val)
          w.bits[d.val]) at he
    have hey : 16 ≤ e.c.2.1 := by
        change 16 ≤ (Tile.Construction.Passes.Lift.Lift1J.P3 a.1).2.1 at hy; rw [heq] at hy;exact hy
    obtain ⟨z,hz,hze⟩ := List.mem_map.mp (positive_station_high_unsheared p _ _ e he hey)
    exact Or.inl ⟨d,z,hz,by rw [heq,un7_sx,←hze]⟩
  · exact Or.inr (Tile.Construction.Passes.Tdm.ShearBoundaryConsistent.copy_route_high_unshift _ hL
      _
      (by simpa only [Tile.Construction.Passes.Lift.PaintLiftGeom.shapes_length] using hr) hy)

private theorem copy_position_cases (w : WordVersion) (p : Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (turn : Fin 4)
    (hL : 2 ≤ w.bits.length) (a : StringMove)
    (ha : a ∈ (SourcePiece.copy w p j mu).moves turn) :
    (∃ (c : Fin w.bits.length) (e : Ent), e ∈ Tile.Construction.Passes.Lift.Lift1J.ents p
        w.bits[c.val] w.bits[c.val] ∧
      Tile.Construction.Passes.Lift.Lift1J.P3 a.1=sx (32*(c.val:Int)) e.c) ∨
      Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈
          (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR w.bits.length).map
          Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf := by
  have hw : w.bits ≠ [] := by intro he;rw [he] at hL;simp at hL
  have hp := List.mem_map_of_mem (f := fun a : StringMove =>
      Tile.Construction.Passes.Lift.Lift1J.P3 a.1) ha
  simp only [SourcePiece.moves,List.map_map,Function.comp_def] at hp
  change Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈
      (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mu w.bits).map
      Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf at hp
  rw [Tile.Construction.Passes.Lift.PaintLiftGeom.copy_pass_cells p j mu w.bits hw] at hp
  have hshape := liftPass_member p (w.bits.map (fun b => (b,b))) (by simp;omega) _ hp
  rcases hshape with ⟨c,e,he,heq⟩ | hr
  · have hc : c.val < w.bits.length := by simpa only [List.length_map] using c.isLt
    exact Or.inl ⟨⟨c.val,hc⟩,e,by simpa only [List.getElem_map] using he,heq⟩
  · exact Or.inr (by simpa only [List.length_map] using hr)

private theorem copy_high_geometry (w : WordVersion) (p : Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (turn : Fin 4)
    (hL : 2 ≤ w.bits.length) (a : StringMove)
    (ha : a ∈ (SourcePiece.copy w p j mu).moves turn) (hy : 16 ≤ a.1 1) :
    NativeGeometry w.bits.length p (fun c => w.bits[c.val]) (fun c => w.bits[c.val])
      (un7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1)) := by
  rcases copy_position_cases w p j mu turn hL a ha with ⟨c,e,he,heq⟩ | hr
  · have hey : 16 ≤ e.c.2.1 := by change 16 ≤ (Tile.Construction.Passes.Lift.Lift1J.P3 a.1).2.1
                                      at hy;rw [heq] at hy;exact hy
    obtain ⟨z,hz,hze⟩ := List.mem_map.mp (positive_station_high_unsheared p _ _ e he hey)
    exact Or.inl ⟨c,z,hz,by rw [heq,un7_sx,←hze]⟩
  · exact Or.inr (Tile.Construction.Passes.Tdm.ShearBoundaryConsistent.copy_route_high_unshift _ hL
      _ hr hy)

private theorem copy_low_geometry (w : WordVersion) (p : Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (turn : Fin 4)
    (hL : 2 ≤ w.bits.length) (a : StringMove)
    (ha : a ∈ (SourcePiece.copy w p j mu).moves turn) (hy : a.1 1 ≤ 8) :
    NativeGeometry w.bits.length p (fun c => w.bits[c.val]) (fun c => w.bits[c.val])
      (Tile.Construction.Passes.Lift.Lift1J.P3 a.1) := by
  rcases copy_position_cases w p j mu turn hL a ha with ⟨c,e,he,heq⟩ | hr
  · have hey : e.c.2.1 ≤ 8 := by change (Tile.Construction.Passes.Lift.Lift1J.P3 a.1).2.1 ≤
                                  8 at hy;rw [heq] at hy;exact hy
    obtain ⟨z,hz,hze⟩ := List.mem_map.mp (copy_station_low_unsheared p _ e he hey)
    exact Or.inl ⟨c,z,hz,by rw [heq,←hze]⟩
  · exact Or.inr (copy_route_low_unsheared _ hL _ hr hy)

/-- The nonidentity LIFT1 output is the actual per-column writer. -/
private theorem lift_output_get (bits : List Bool) (c : Nat) (hc : c<bits.length) :
    (Engine.output .lift1 bits)[c]'(by
        rw [Tile.Construction.Passes.Delay.Generation.output_length];exact hc) =
      Tile.Construction.Passes.Lift.Lft1Control.written (Engine.stateAt .lift1 bits c) bits[c] := by
  have h := Tile.Construction.Travel.AdjacentConsistent.bitRun_output_get? (Engine.delta .lift1)
    bits (Engine.initial .lift1) c
  change (Engine.output .lift1 bits)[c]? =
    bits[c]?.map (fun b => Tile.Construction.Passes.Lift.Lft1Control.written
        (Engine.stateAt .lift1 bits c) b) at h
  have ho : c<(Engine.output .lift1 bits).length := by
    rw [Tile.Construction.Passes.Delay.Generation.output_length];exact hc
  simpa only [List.getElem?_eq_getElem hc,List.getElem?_eq_getElem ho,
    Option.map_some,Option.some.injEq] using h

/-- Original LIFT1 and its actual output COPY, at the source frame step. -/
theorem lift_copy_bits_local_ne (w w' : WordVersion) (p : Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 w.bits)=some key)
    (turn : Fin 4) (hL : 2 ≤ w.bits.length) (hbits : w'.bits=Engine.output .lift1 w.bits)
    (a b : StringMove) (ha : a ∈ (SourcePiece.lift1 w p key live).moves turn)
    (hb : b ∈ (SourcePiece.copy w' p.flip 0 false).moves turn) :
    a.1 ≠ pos 0 17 7+b.1 := by
  have hL' : 2 ≤ w'.bits.length := by
      rw [hbits,Tile.Construction.Passes.Delay.Generation.output_length];exact hL
  have hlo := (Tile.Construction.Transport.PieceBoxStations.copy_box w' p.flip 0 false (by omega)
      turn hb).2.2.1
  have hhi := (Tile.Construction.Transport.PieceBoxStations.lift1_box w p key live (by omega) turn
      ha).2.2.2.1
  change -1 ≤ b.1 1 at hlo
  change a.1 1 ≤ 25 at hhi
  intro he
  have hy := congrFun he (1:Fin 3)
  change a.1 1=17+b.1 1 at hy
  have hay : 16 ≤ a.1 1 := by omega
  have hby : b.1 1 ≤ 8 := by omega
  have hpt : un7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1)=up17
      (Tile.Construction.Passes.Lift.Lift1J.P3 b.1) := by
    have hh := congrArg (fun q => un7 (Tile.Construction.Passes.Lift.Lift1J.P3 q)) he
    simpa [un7,Tile.Construction.Passes.Lift.Lift1J.P3,pos,Pi.add_apply,up17] using hh
  have hga := lift_high_geometry w p key live turn hL a ha hay
  have hgb := copy_low_geometry w' p.flip 0 false turn hL' b hb hby
  rcases hga with ⟨c,x,hx,hax⟩ | haR <;> rcases hgb with ⟨d,z,hz,hbz⟩ | hbR
  · have hc : c.val=d.val → w'.bits[d.val]=
        Tile.Construction.Passes.Lift.Lft1Control.written (Engine.stateAt .lift1 w.bits c.val)
            w.bits[c.val] := by
      intro hcd
      simpa only [hbits,←hcd] using lift_output_get w.bits c.val c.isLt
    rw [hax,hbz] at hpt
    exact Tile.Construction.Travel.AdjacentConsistent.station_pair_positions_ne p _ _ _ _ x z hx hz
        _ _ hc hpt
  · have hr : Tile.Construction.Passes.Lift.Lift1J.P3 b.1 ∈ trvCells (w.bits.length-1) := by
      simpa only [hbits,Tile.Construction.Passes.Delay.Generation.output_length] using hbR
    rw [hax] at hpt
    exact Tile.Construction.Travel.AdjacentConsistent.travel_SR _ hL p _ _ c.val c.isLt x hx _ hr
        hpt
  · have hd : d.val<w.bits.length := by simpa only [hbits,
                                          Tile.Construction.Passes.Delay.Generation.output_length]
                                          using d.isLt
    rw [hbz] at hpt
    exact Tile.Construction.Travel.AdjacentConsistent.travel_RS _ hL p.flip _ _ d.val hd z hz _ haR
        hpt
  · have hr : Tile.Construction.Passes.Lift.Lift1J.P3 b.1 ∈ trvCells (w.bits.length-1) := by
      simpa only [hbits,Tile.Construction.Passes.Delay.Generation.output_length] using hbR
    exact Tile.Construction.Travel.AdjacentConsistent.travel_RR _ hL _ _ haR hr hpt

/-- Original identity COPY0 and COPY1; metadata equality is unnecessary. -/
theorem copy_copy_bits_local_ne (w w' : WordVersion) (p : Parity) (turn : Fin 4)
    (hL : 2 ≤ w.bits.length) (hbits : w'.bits=w.bits)
    (a b : StringMove) (ha : a ∈ (SourcePiece.copy w p 0 false).moves turn)
    (hb : b ∈ (SourcePiece.copy w' p.flip 1 false).moves turn) :
    a.1 ≠ pos 0 17 7+b.1 := by
  have hL' : 2 ≤ w'.bits.length := by rw [hbits];exact hL
  have hlo := (Tile.Construction.Transport.PieceBoxStations.copy_box w' p.flip 1 false (by omega)
      turn hb).2.2.1
  have hhi := (Tile.Construction.Transport.PieceBoxStations.copy_box w p 0 false (by omega) turn
      ha).2.2.2.1
  change -1 ≤ b.1 1 at hlo
  change a.1 1 ≤ 25 at hhi
  intro he
  have hy := congrFun he (1:Fin 3)
  change a.1 1=17+b.1 1 at hy
  have hpt : un7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1)=up17
      (Tile.Construction.Passes.Lift.Lift1J.P3 b.1) := by
    have hh := congrArg (fun q => un7 (Tile.Construction.Passes.Lift.Lift1J.P3 q)) he
    simpa [un7,Tile.Construction.Passes.Lift.Lift1J.P3,pos,Pi.add_apply,up17] using hh
  have hga := copy_high_geometry w p 0 false turn hL a ha (by omega)
  have hgb := copy_low_geometry w' p.flip 1 false turn hL' b hb (by omega)
  rcases hga with ⟨c,x,hx,hax⟩ | haR <;> rcases hgb with ⟨d,z,hz,hbz⟩ | hbR
  · have hc : c.val=d.val → w'.bits[d.val]=w.bits[c.val] := by intro hcd;simp only [hbits,hcd]
    rw [hax,hbz] at hpt
    exact Tile.Construction.Travel.AdjacentConsistent.station_pair_positions_ne p _ _ _ _ x z hx hz
        _ _ hc hpt
  · rw [hbits] at hbR
    rw [hax] at hpt
    exact Tile.Construction.Travel.AdjacentConsistent.travel_SR _ hL p _ _ c.val c.isLt x hx _ hbR
        hpt
  · have hd : d.val<w.bits.length := by rw [←hbits];exact d.isLt
    rw [hbz] at hpt
    exact Tile.Construction.Travel.AdjacentConsistent.travel_RS _ hL p.flip _ _ d.val hd z hz _ haR
        hpt
  · rw [hbits] at hbR
    exact Tile.Construction.Travel.AdjacentConsistent.travel_RR _ hL _ _ haR hbR hpt


open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr phi cK mk0)
open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt)

private theorem place_inj (f : NativeFrame) : Function.Injective f.place := by
  intro a b h
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel h

private theorem sameleg_frame {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {delta : Int}
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s idx (i+1) Q.context g)
    (hdz : (legAt n bay idx).dz=delta) : g=f.shift (pos 0 17 delta) := by
  rw [Tile.Construction.Arm.Consistent.at_frame_eq hA,
      Tile.Construction.Arm.Consistent.at_frame_eq hB]
  exact (Tile.Construction.Passes.Out.OutgoingEnvelope.fr_succ n root bay s idx i hdz).symm

private theorem sameleg_parity {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} (p p' : Parity)
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s idx (i+1) Q.context g)
    (hp : Tile.Construction.Passes.Out.OutgoingParity.runBit P.context.kind=p.toBool)
    (hp' : Tile.Construction.Passes.Out.OutgoingParity.runBit Q.context.kind=p'.toBool)
    (hphi : phi n bay idx (i+1)=phi n bay idx i+1) : p'=p.flip := by
  have hpa := hA.2.2.2.1
  have hpb := hB.2.2.2.1
  rw [hp] at hpa
  rw [hp',hphi] at hpb
  have h := hpb.trans (Tile.Construction.Passes.Out.OutgoingEnvelope.bit_flip hpa).symm
  rw [←Tile.Construction.Passes.Out.OutgoingEnvelope.toBool_flip'] at h
  cases p <;> cases p' <;> cases h <;> rfl

private theorem copy_source_move (P : SourcePiece) (p : Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (hk : P.context.kind=.copy p j mu) (turn : Fin 4) (a : StringMove)
    (ha : a ∈ P.moves turn) : a ∈ (SourcePiece.copy P.context.word p j mu).moves turn := by
  cases P
  case copy word p' j' mu' =>
    simp only [SourcePiece.context,Tile.Construction.Passes.Out.OutgoingSource.RunKind.copy.injEq]
        at hk
    obtain ⟨rfl,rfl,rfl⟩ := hk
    exact ha
  all_goals simp [SourcePiece.context] at hk

private theorem lift_source_move (P : SourcePiece) (p : Parity)
    (hk : P.context.kind=.lift1 p) (turn : Fin 4) (a : StringMove) (ha : a ∈ P.moves turn) :
    ∃ key live, a ∈ (SourcePiece.lift1 P.context.word p key live).moves turn := by
  cases P
  case lift1 word p' key live =>
    simp only [SourcePiece.context,Tile.Construction.Passes.Out.OutgoingSource.RunKind.lift1.injEq]
        at hk
    subst p'
    exact ⟨key,live,ha⟩
  all_goals simp [SourcePiece.context] at hk

/-- Both original same-leg LIFT interfaces: the nonidentity LIFT1 writer
feeds COPY0, and COPY0 feeds COPY1. Actual At supplies all coupling. -/
theorem lift_adjacent_at_positions_ne
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hseg : segAt bay idx=.lift)
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s idx (i+1) Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) : f.place a.1 ≠ g.place b.1 := by
  obtain ⟨_,_,hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.lift_leg n bay hA.1 hseg
  have hf := sameleg_frame hA hB hdz
  have ht : g.turn=f.turn := by rw [hf];rfl
  have hphi : phi n bay idx (i+1)=phi n bay idx i+1 := by
    simp only [Tile.Construction.Passes.Out.OutgoingEnvelope.phi,hseg,
        Tile.Construction.Passes.Out.OutgoingEnvelope.passFlips,Nat.add_assoc]
  have hca := hA.2.2.2.2
  have hcb := hB.2.2.2.2
  rw [hseg] at hca hcb
  have hL : 2 ≤ P.context.word.bits.length := by
    rw [hA.2.2.1];exact Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L n
  intro hworld
  rw [hf,Tile.Construction.Tower.PredSeams.frame_shift_place] at hworld
  have he := place_inj f hworld
  rcases hca.2 with ⟨hi,⟨p,hkind⟩,hbits⟩ | ⟨hi,⟨p,hkind⟩,hbits⟩ | ⟨hi,_,_⟩
  · subst i
    have hkb : (∃ p', Q.context.kind=.copy p' 0 false) ∧
        Q.context.word.bits=Tile.Construction.Passes.Out.OutgoingEnvelope.wLift root bay := by
      rcases hcb.2 with ⟨hj,_,_⟩ | ⟨_,hk,hb⟩ | ⟨hj,_,_⟩
      · omega
      · exact ⟨hk,hb⟩
      · omega
    obtain ⟨⟨p',hk'⟩,hbits'⟩ := hkb
    have hp : p'=p.flip := sameleg_parity p p' hA hB
      (by rw [hkind];rfl) (by rw [hk'];rfl) hphi
    subst p'
    obtain ⟨key,live,ha'⟩ := lift_source_move P p hkind f.turn a ha
    have hb' := copy_source_move Q p.flip 0 false hk' f.turn b (by simpa only [ht] using hb)
    have ho := Tile.Construction.Passes.Out.OutgoingEnvelope.lift1Output (cK root bay)
        (mk0 root bay)
      (Tile.Construction.Passes.Out.OutgoingEnvelope.framed_cK root bay) rfl
          (Tile.Construction.Passes.Out.OutgoingEnvelope.dig3 root bay)
    rw [Tile.Construction.Passes.Out.OutgoingEnvelope.digVal_cK] at ho
    have hc : Q.context.word.bits=Engine.output .lift1 P.context.word.bits := by
      rw [hbits,hbits']
      exact ho.symm
    exact lift_copy_bits_local_ne P.context.word Q.context.word p key live f.turn hL hc a b ha' hb'
        he
  · have hkb : (∃ p', Q.context.kind=.copy p' 1 false) ∧
        Q.context.word.bits=Tile.Construction.Passes.Out.OutgoingEnvelope.wLift root bay := by
      rcases hcb.2 with ⟨hj,_,_⟩ | ⟨hj,_,_⟩ | ⟨_,hk,hb⟩
      · omega
      · omega
      · exact ⟨hk,hb⟩
    obtain ⟨⟨p',hk'⟩,hbits'⟩ := hkb
    have hp : p'=p.flip := sameleg_parity p p' hA hB
      (by rw [hkind];rfl) (by rw [hk'];rfl) hphi
    subst p'
    have ha' := copy_source_move P p 0 false hkind f.turn a ha
    have hb' := copy_source_move Q p.flip 1 false hk' f.turn b (by simpa only [ht] using hb)
    have hc : Q.context.word.bits=P.context.word.bits := hbits'.trans hbits.symm
    exact copy_copy_bits_local_ne P.context.word Q.context.word p f.turn hL hc a b ha' hb' he
  · rcases hcb.2 with ⟨hj,_,_⟩ | ⟨hj,_,_⟩ | ⟨hj,_,_⟩ <;> omega

#check lift_adjacent_at_positions_ne
#print axioms lift_adjacent_at_positions_ne
#check lift_copy_bits_local_ne
#check copy_copy_bits_local_ne
#print axioms lift_copy_bits_local_ne
#print axioms copy_copy_bits_local_ne
#check positive_station_high_unsheared
#check copy_station_low_unsheared
#check copy_route_low_unsheared
#print axioms positive_station_high_unsheared
#print axioms copy_station_low_unsheared
#print axioms copy_route_low_unsheared

attribute [local irreducible] Tile.Construction.Travel.J.entsT
    Tile.Construction.Passes.Tdn.StructJ.entsN

private def plus7 (q : Pt) : Pt := (q.1,q.2.1,q.2.2+7)
private theorem plus7_sx (d : Int) (q : Pt) : plus7 (sx d q)=sx d (plus7 q) := rfl

private def NegativeKind (p : Bool) (kind : Tile.Construction.Passes.Out.OutgoingSource.RunKind) :
    Prop :=
  (∃ j mu,kind=.tdm j mu p) ∨ (∃ j,kind=.tdn j p)

private theorem negative_station_geometry (w : WordVersion) (p : Bool)
    (c : Fin w.bits.length) (q : Position 3)
    (hq : q ∈ (Tile.Construction.Passes.Tdn.StructJ.entsN p w.bits[c.val]).map
      (fun e => P (sx (32*(c.val:Int)) e.c))) :
    (16 ≤ q 1 → NativeGeometry w.bits.length (Tile.Construction.Passes.Tdn.StructJ.par p)
      (fun c => w.bits[c.val]) (fun c => w.bits[c.val]) (plus7
          (Tile.Construction.Passes.Lift.Lift1J.P3 q))) ∧
    (q 1 ≤ 8 → NativeGeometry w.bits.length (Tile.Construction.Passes.Tdn.StructJ.par p)
      (fun c => w.bits[c.val]) (fun c => w.bits[c.val]) (Tile.Construction.Passes.Lift.Lift1J.P3
          q)) := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
  constructor
  · intro hy
    have hey : 16 ≤ e.c.2.1 := hy
    have hm := Tile.Construction.Passes.Delay.LegCrossConsistent.tdm_station_high_unsheared p
        (w.bits[c.val]) e he hey
    obtain ⟨z,hz,hze⟩ := List.mem_map.mp hm
    change z.c=plus7 e.c at hze
    exact Or.inl ⟨c,z,hz,by change plus7 (sx _ e.c)=_;rw [plus7_sx,←hze]⟩
  · intro hy
    have hey : e.c.2.1 ≤ 8 := hy
    obtain ⟨z,hz,hze⟩ := List.mem_map.mp
      (Tile.Construction.Passes.Tdm.ShearBoundaryConsistent.negative_station_low_unsheared p _ e he
          hey)
    exact Or.inl ⟨c,z,hz,by change sx _ e.c=_;rw [←hze]⟩

/-- Both original negative source families retain their actual row index,
spelling and full tiles until the position projection into a native band. -/
private theorem negative_piece_geometry (piece : SourcePiece) (p : Bool)
    (hkind : NegativeKind p piece.context.kind) (turn : Fin 4)
    (hL : 2 ≤ piece.context.word.bits.length) (a : StringMove)
    (ha : a ∈ piece.moves turn) :
    (16 ≤ a.1 1 → NativeGeometry piece.context.word.bits.length
        (Tile.Construction.Passes.Tdn.StructJ.par p)
      (fun c => piece.context.word.bits[c.val]) (fun c => piece.context.word.bits[c.val])
      (plus7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1))) ∧
    (a.1 1 ≤ 8 → NativeGeometry piece.context.word.bits.length
        (Tile.Construction.Passes.Tdn.StructJ.par p)
      (fun c => piece.context.word.bits[c.val]) (fun c => piece.context.word.bits[c.val])
      (Tile.Construction.Passes.Lift.Lift1J.P3 a.1)) := by
  cases piece
  case tdmStation w j mu p' c =>
    have hp : p'=p := by simpa [NegativeKind,SourcePiece.context] using hkind
    subst p'
    have hq := List.mem_map_of_mem (f := Prod.fst) ha
    rw [Tile.Construction.Passes.Tdm.TdnConsistent.tdmStation_positions] at hq
    exact negative_station_geometry w p c a.1 hq
  case tdnStation w j p' c =>
    have hp : p'=p := by simpa [NegativeKind,SourcePiece.context] using hkind
    subst p'
    have hq := List.mem_map_of_mem (f := Prod.fst) ha
    rw [Tile.Construction.Passes.Tdm.TdnConsistent.tdnStation_positions] at hq
    exact negative_station_geometry w p c a.1 hq
  case tdmRoute w j mu p' =>
    have hp : p'=p := by simpa [NegativeKind,SourcePiece.context] using hkind
    subst p'
    simp only [SourcePiece.moves,List.mem_map] at ha
    obtain ⟨m,hm,rfl⟩ := ha
    constructor
    · intro hy
      right
      exact Tile.Construction.Passes.Delay.LegCrossConsistent.tdm_route_high_unsheared _ hL _ m hm
          hy
    · intro hy
      exact Or.inr
          (Tile.Construction.Passes.Tdm.ShearBoundaryConsistent.negative_route_low_unsheared _ hL _
          m hm hy)
  case tdnRoute w j p' =>
    have hp : p'=p := by simpa [NegativeKind,SourcePiece.context] using hkind
    subst p'
    simp only [SourcePiece.moves,List.mem_map] at ha
    obtain ⟨m,hm,rfl⟩ := ha
    constructor
    · intro hy
      right
      exact Tile.Construction.Passes.Delay.LegCrossConsistent.tdm_route_high_unsheared _ hL _ m hm
          hy
    · intro hy
      exact Or.inr
          (Tile.Construction.Passes.Tdm.ShearBoundaryConsistent.negative_route_low_unsheared _ hL _
          m hm hy)
  all_goals simp [NegativeKind,SourcePiece.context] at hkind

private theorem par_flip (p : Bool) : Tile.Construction.Passes.Tdn.StructJ.par
    (!p)=(Tile.Construction.Passes.Tdn.StructJ.par p).flip := by
  cases p <;> rfl

/-- The native four-case comparison for the actual negative source
families. Word metadata and the next source pass name remain independent. -/
private theorem negative_bits_bands_ne (piece nextPiece : SourcePiece) (p : Bool)
    (hkind : NegativeKind p piece.context.kind)
    (hkind' : NegativeKind (!p) nextPiece.context.kind)
    (turn : Fin 4) (hL : 2 ≤ piece.context.word.bits.length)
    (hbits : nextPiece.context.word.bits=piece.context.word.bits)
    (a b : StringMove) (ha : a ∈ piece.moves turn) (hb : b ∈ nextPiece.moves turn)
    (hay : 16 ≤ a.1 1) (hby : b.1 1 ≤ 8) : a.1 ≠ pos 0 17 (-7)+b.1 := by
  intro he
  have hpt : plus7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1)=up17
      (Tile.Construction.Passes.Lift.Lift1J.P3 b.1) := by
    have hh := congrArg (fun q => plus7 (Tile.Construction.Passes.Lift.Lift1J.P3 q)) he
    simpa [plus7,Tile.Construction.Passes.Lift.Lift1J.P3,pos,Pi.add_apply,up17] using hh
  have hL' : 2 ≤ nextPiece.context.word.bits.length := by rw [hbits];exact hL
  have hga := (negative_piece_geometry piece p hkind turn hL a ha).1 hay
  have hgb := (negative_piece_geometry nextPiece (!p) hkind' turn hL' b hb).2 hby
  rw [par_flip] at hgb
  rcases hga with ⟨c,x,hx,hax⟩ | haR <;> rcases hgb with ⟨d,z,hz,hbz⟩ | hbR
  · have hc : c.val=d.val → nextPiece.context.word.bits[d.val]=piece.context.word.bits[c.val] := by
      intro hcd;simp only [hbits,hcd]
    rw [hax,hbz] at hpt
    exact Tile.Construction.Travel.AdjacentConsistent.station_pair_positions_ne
        (Tile.Construction.Passes.Tdn.StructJ.par p)
      _ _ _ _ x z hx hz _ _ hc hpt
  · rw [hbits] at hbR
    rw [hax] at hpt
    exact Tile.Construction.Travel.AdjacentConsistent.travel_SR _ hL
        (Tile.Construction.Passes.Tdn.StructJ.par p)
      _ _ c.val c.isLt x hx _ hbR hpt
  · have hd : d.val<piece.context.word.bits.length := by rw [←hbits];exact d.isLt
    rw [hbz] at hpt
    exact Tile.Construction.Travel.AdjacentConsistent.travel_RS _ hL
        (Tile.Construction.Passes.Tdn.StructJ.par p).flip
      _ _ d.val hd z hz _ haR hpt
  · rw [hbits] at hbR
    exact Tile.Construction.Travel.AdjacentConsistent.travel_RR _ hL _ _ haR hbR hpt

private theorem negative_adjacent_at_ne
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s idx (i+1) Q.context g)
    (hdz : (legAt n bay idx).dz = -7)
    (hphi : phi n bay idx (i+1)=phi n bay idx i+1)
    (hstdA : Tile.Construction.Chain.Footprint.stdBox n
        (Tile.Construction.Passes.Out.OutgoingFrames.ptOf a.1))
    (hstdB : Tile.Construction.Chain.Footprint.stdBox n
        (Tile.Construction.Passes.Out.OutgoingFrames.ptOf b.1))
    (p p' : Bool) (hk : NegativeKind p P.context.kind)
    (hk' : NegativeKind p' Q.context.kind)
    (hbits : Q.context.word.bits=P.context.word.bits)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by
  have hpa : Tile.Construction.Passes.Out.OutgoingParity.runBit P.context.kind=p := by
    rcases hk with ⟨j,mu,hk⟩ | ⟨j,hk⟩ <;> rw [hk] <;> rfl
  have hpb : Tile.Construction.Passes.Out.OutgoingParity.runBit Q.context.kind=p' := by
    rcases hk' with ⟨j,mu,hk⟩ | ⟨j,hk⟩ <;> rw [hk] <;> rfl
  have hparA := hA.2.2.2.1
  have hparB := hB.2.2.2.1
  rw [hpa] at hparA
  rw [hpb,hphi] at hparB
  have hp : p'=!p := hparB.trans (Tile.Construction.Passes.Out.OutgoingEnvelope.bit_flip hparA).symm
  rw [hp] at hk'
  have hf := sameleg_frame hA hB hdz
  have ht : g.turn=f.turn := by rw [hf];rfl
  have hL : 2 ≤ P.context.word.bits.length := by
    rw [hA.2.2.1];exact Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L n
  intro he
  rw [hf,Tile.Construction.Tower.PredSeams.frame_shift_place] at he
  have he' := place_inj f he
  have hay : a.1 1 ≤ 25 := hstdA.2.2.2.1
  have hby : -1 ≤ b.1 1 := hstdB.2.2.1
  have hy := congrFun he' (1:Fin 3)
  change a.1 1=17+b.1 1 at hy
  exact negative_bits_bands_ne P Q p hk hk' f.turn hL hbits a b ha
    (by simpa only [ht] using hb) (by omega) (by omega) he'

/-- Both original TDM same-leg boundaries, with word, parity, pass and
frame coupling obtained from the two actual occurrences. -/
theorem tdm_adjacent_at_positions_ne
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i stage : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hseg : segAt bay idx=.tdm stage)
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s idx (i+1) Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) : f.place a.1 ≠ g.place b.1 := by
  have hca := hA.2.2.2.2
  have hcb := hB.2.2.2.2
  rw [hseg] at hca hcb
  obtain ⟨_,hi,p,hk,hbits⟩ := hca
  obtain ⟨_,hj,p',hk',hbits'⟩ := hcb
  have hstdA := (Tile.Construction.Arm.Consistent.at_source_local_box hA ha).2
  have hstdB := (Tile.Construction.Arm.Consistent.at_source_local_box hB hb).2
  rw [hseg] at hstdA hstdB
  exact negative_adjacent_at_ne hA hB
    (Tile.Construction.Passes.Out.OutgoingLegs.tdm_leg n bay hA.1 hseg).2
    (by simp only [Tile.Construction.Passes.Out.OutgoingEnvelope.phi,hseg,
        Tile.Construction.Passes.Out.OutgoingEnvelope.passFlips,Nat.add_assoc])
    hstdA hstdB p p' (Or.inl ⟨_,_,hk⟩) (Or.inl ⟨_,_,hk'⟩)
    (hbits'.trans hbits.symm) ha hb

/-- Every original adjacent TDN source pass, including the bay-dependent
source offset. No independent read bit or source-pass premise is needed. -/
theorem tdn_adjacent_at_positions_ne
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hseg : segAt bay idx=.tdn)
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s idx (i+1) Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) : f.place a.1 ≠ g.place b.1 := by
  have hca := hA.2.2.2.2
  have hcb := hB.2.2.2.2
  rw [hseg] at hca hcb
  obtain ⟨_,hi,p,hk,hbits⟩ := hca
  obtain ⟨_,hj,p',hk',hbits'⟩ := hcb
  have hstdA := (Tile.Construction.Arm.Consistent.at_source_local_box hA ha).2
  have hstdB := (Tile.Construction.Arm.Consistent.at_source_local_box hB hb).2
  rw [hseg] at hstdA hstdB
  exact negative_adjacent_at_ne hA hB
    (Tile.Construction.Passes.Out.OutgoingLegs.tdn_leg n bay hA.1 hseg).2.2
    (by simp only [Tile.Construction.Passes.Out.OutgoingEnvelope.phi,hseg,
        Tile.Construction.Passes.Out.OutgoingEnvelope.passFlips,Nat.add_assoc])
    hstdA hstdB p p' (Or.inr ⟨_,hk⟩) (Or.inr ⟨_,hk'⟩)
    (hbits'.trans hbits.symm) ha hb

#check tdm_adjacent_at_positions_ne
#check tdn_adjacent_at_positions_ne
#print axioms tdm_adjacent_at_positions_ne
#print axioms tdn_adjacent_at_positions_ne

end Tile.Construction.Passes.Tdm.ShearedSameLegConsistent
