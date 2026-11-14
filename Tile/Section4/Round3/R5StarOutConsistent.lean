/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarCbpLevel
import Tile.Section4.Round3.R5StarOutLiftConsistent
import Tile.Section4.Round3.R5StarColoredOneStep

/-! Internal positional uniqueness of the original OUT pass.
The four grid components are the actual CBP station sites, real extra,
BTERM tail/first/middle and emitted headPiece. No reference LU is emitted.
the source analysis supplies the source-specific grid decomposition; all word lengths
remain symbolic, and full source tiles are retained before projection. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarOutConsistent
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open R5StarOutgoingSource
open R5OutBtermLiftJ (Pt P sh tailC segC headPiece segsC segsM bodyM)
open R5StarGridNodup (Bits X fam LevelData)
open R5Lift1J (P3)
noncomputable section

private def localStation (side : Fin 4) (odd b bp : Bool) : List Pt :=
  ((cbpData side odd).slots b bp).map (fun sl => P3 sl.1)
private def eastLocal : List Pt :=
  (tailC ++ segC .first).map (fun q => q + ((31,0,0) : Pt))
private def middleLocal : List Pt :=
  (segC .middle).map (fun q => q + ((31,0,0) : Pt))
private def westLocal : List Pt :=
  (headPiece.map Prod.fst).map (fun q => q + ((-1,0,0) : Pt))

/-- These are precisely the four original source components. The variant
index is only a geometry placeholder, never a replacement for a row. -/
private def outGrid (side : Fin 4) (odd : Bool) : LevelData where
  dom := [(false,false,0),(false,true,0),(true,false,0),(true,true,0)]
  S := fun bb => localStation side odd bb.1 bb.2.1
  Lst := ((31,2,0) : Pt) :: eastLocal
  NL := middleLocal
  Fst := westLocal

/-- The already checked CBP level is exactly this original OUT geometry.
Side independence changes only the projected positions, never a full tile. -/
private theorem outGrid_eq (side : Fin 4) (odd : Bool) :
    outGrid side odd = R5StarCbpLevel.cbpLevel odd := by
  have hS : (fun bb : Bits => localStation side odd bb.1 bb.2.1) =
      (fun bb : Bits => R5StarCbpLevel.slotPts 0 odd bb.1 bb.2.1) := by
    funext bb
    change R5StarCbpLevel.slotPts side odd bb.1 bb.2.1 = _
    exact R5StarCbpLevel.slotPts_side side odd bb.1 bb.2.1
  unfold outGrid R5StarCbpLevel.cbpLevel
  rw [hS]
  simp only [eastLocal,middleLocal,westLocal,R5StarCbpLevel.cbpDom,
    R5StarCbpLevel.cbpLst,R5StarCbpLevel.cbpNL,R5StarCbpLevel.cbpFst,
    R5StarCbpLevel.retShift,List.map_append]

/-- Reuse the checked original-source geometry, with no new finite check. -/
theorem outGrid_ok (side : Fin 4) (odd : Bool) : (outGrid side odd).OK := by
  rw [outGrid_eq]
  exact R5StarCbpLevel.cbpLevel_ok odd

private def beta {w : WordVersion} {side : Fin 4} {odd : Bool}
    (ex : OutExit w side odd) (i : Nat) : Bits :=
  if h : i < w.bits.length then
    let tr := R5StarArmPasses.outTrace ex ⟨i,h⟩
    (tr.row.b,tr.row.bp,0)
  else (false,false,0)
private theorem beta_in_dom {w : WordVersion} {side : Fin 4} {odd : Bool}
    (ex : OutExit w side odd) : ∀ i, beta ex i ∈ (outGrid side odd).dom := by
  intro i
  by_cases hi : i < w.bits.length
  · simp only [beta,dif_pos hi,outGrid]
    cases (R5StarArmPasses.outTrace ex ⟨i,hi⟩).row.b <;>
      cases (R5StarArmPasses.outTrace ex ⟨i,hi⟩).row.bp <;> simp
  · simp [beta,hi,outGrid]

private def outMoves (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (turn : Fin 4) : List StringMove :=
  ((List.finRange w.bits.length).flatMap fun c =>
    (SourcePiece.outStation w side odd c (R5StarArmPasses.outTrace ex c)).moves turn) ++
  (SourcePiece.outExtra w side odd ex).moves turn ++
  (SourcePiece.bterm w side odd ex).moves turn

/-- Position projection is polymorphic in the untouched tile payload. -/
private def cells {K : Type}
    (moves : List (Tile.Checker.FiniteSingletonTrace.PhysicalMove 3 K)) : List Pt :=
  moves.map (fun m => P3 m.1)

private theorem origin_cell (side : Fin 4) (odd : Bool)
    (L c : Nat) (hc : c < L) (q : Position 3) :
    P3 (Position.translate (cbpStationOrigin side odd L c) q) = P3 q + X c := by
  rw [cbpStationOrigin_eq,R5StarDispatchCube.columnOrigin_coords L c hc]
  apply Prod.ext
  · simp [P3,X,Position.translate_apply,add_comm]
  · apply Prod.ext <;> simp [P3,X,Position.translate_apply,add_comm]

private theorem station_cells (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (c : Fin w.bits.length) (turn : Fin 4) :
    cells ((SourcePiece.outStation w side odd c (R5StarArmPasses.outTrace ex c)).moves turn) =
      ((outGrid side odd).S (beta ex c.val)).map (· + X c.val) := by
  have hb : beta ex c.val =
      ((R5StarArmPasses.outTrace ex c).row.b,
       (R5StarArmPasses.outTrace ex c).row.bp,(0 : Fin 3)) := by
    simp [beta,dif_pos c.isLt]
  rw [hb]
  simp only [cells,SourcePiece.moves,outGrid,localStation,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro sl hsl
  exact origin_cell side odd w.bits.length c.val c.isLt sl.1

private theorem extra_cells (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (turn : Fin 4) :
    cells ((SourcePiece.outExtra w side odd ex).moves turn) =
      [((31,2,0) : Pt) + X (w.bits.length-1)] := by
  have hlast : w.bits.length-1 < w.bits.length := by have := ex.column.isLt; omega
  simp only [cells,SourcePiece.moves,List.map_singleton]
  rw [R5StarDispatchCube.columnOrigin_coords _ _ hlast]
  congr 1
  apply Prod.ext
  · simp [P3,X,Position.translate_apply,add_comm]
  · apply Prod.ext <;> simp [P3,X,Position.translate_apply,add_comm]

private theorem shift_last (q : Pt) (m : Nat) :
    q + sh (m+1) = (q + ((31,0,0) : Pt)) + X m := by
  rcases q with ⟨x,y,z⟩
  simp [sh,X,Prod.mk_add_mk]
  omega

private theorem middle_cells : ∀ m : Nat,
    segsC m = fam (List.range m).reverse (fun _ => middleLocal)
  | 0 => rfl
  | m+1 => by
    rw [R5OutBtermLiftJ.segsC,middle_cells m]
    simp only [fam,List.range_succ,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.flatMap_cons]
    congr 1
    · simp only [middleLocal,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro q hq
      exact shift_last q m

/-- Reuse the checked exact body projection; the reference LU stays absent. -/
private theorem body_cells (m : Nat) :
    cells (bodyM m) = eastLocal.map (· + X m) ++
      (fam (List.range m).reverse (fun _ => middleLocal) ++ westLocal) := by
  rw [show cells (bodyM m) = R5StarOutLiftConsistent.BtermStations.bodyCells m from
    R5StarOutLiftConsistent.BtermStations.bodyM_positions m]
  simp only [R5StarOutLiftConsistent.BtermStations.bodyCells,middle_cells,
    eastLocal,westLocal,List.map_append,List.map_map,Function.comp_def]
  simp only [shift_last,show sh 0 = ((-1,0,0) : Pt) from rfl,List.append_assoc]


private theorem finRange_flatMap {K : Type} : ∀ (L : Nat) (F : Nat → List K),
    (List.finRange L).flatMap (fun i => F i.val) = (List.range L).flatMap F
  | 0, F => by simp
  | L+1, F => by
    rw [List.finRange_succ,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_cons,
      List.flatMap_map,List.flatMap_map]
    exact congrArg (F 0 ++ ·) (finRange_flatMap L (fun k => F (k+1)))

private theorem station_family_cells (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (turn : Fin 4) :
    cells ((List.finRange w.bits.length).flatMap fun c =>
      (SourcePiece.outStation w side odd c (R5StarArmPasses.outTrace ex c)).moves turn) =
      fam (List.range w.bits.length) (fun a => (outGrid side odd).S (beta ex a)) := by
  simp only [cells,List.map_flatMap]
  change (List.finRange w.bits.length).flatMap (fun c =>
    cells ((SourcePiece.outStation w side odd c (R5StarArmPasses.outTrace ex c)).moves turn)) = _
  simp_rw [station_cells]
  exact finRange_flatMap w.bits.length
    (fun a => ((outGrid side odd).S (beta ex a)).map (· + X a))

private theorem bterm_cells (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (turn : Fin 4) :
    cells ((SourcePiece.bterm w side odd ex).moves turn) =
      eastLocal.map (· + X (w.bits.length-1)) ++
        (fam (List.range (w.bits.length-1)).reverse (fun _ => middleLocal) ++ westLocal) := by
  simpa only [cells,SourcePiece.moves,List.map_map,Function.comp_def] using
    body_cells (w.bits.length-1)

private theorem cells_append {K : Type}
    (xs ys : List (Tile.Checker.FiniteSingletonTrace.PhysicalMove 3 K)) :
    cells (xs ++ ys) = cells xs ++ cells ys := List.map_append

/-- Exact original source order, with its one selected exit and all full
String tiles retained until position projection. No reference LU appears. -/
theorem outMoves_cells (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (turn : Fin 4) :
    cells (outMoves w side odd ex turn) =
      (outGrid side odd).cells (beta ex) w.bits.length := by
  rw [outMoves,cells_append,cells_append,station_family_cells,extra_cells,bterm_cells]
  simp only [LevelData.cells,outGrid,List.map_cons,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]

/-- Uniqueness for the actual full OUT list using its single chosen exit.
The arbitrary-length induction is the existing checked grid theorem. -/
theorem actual_out_positions_nodup (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (turn : Fin 4) :
    ((outMoves w side odd ex turn).map Prod.fst).Nodup := by
  have hc : (cells (outMoves w side odd ex turn)).Nodup := by
    rw [outMoves_cells]
    exact LevelData.cells_nodup (outGrid_ok side odd) (beta_in_dom ex) w.bits.length
  have hp : (((outMoves w side odd ex turn).map Prod.fst).map P3).Nodup := by
    simpa only [cells,List.map_map,Function.comp_def] using hc
  exact hp.of_map

/-- The original outPieces either chooses exactly one exit for all source
parts or is empty. No independently chosen row sequence is introduced. -/
theorem original_out_pass_positions_nodup (w : WordVersion) (side : Fin 4)
    (odd : Bool) (turn : Fin 4) :
    (((R5StarArmPasses.outPieces w side odd).flatMap fun P => P.moves turn).map Prod.fst).Nodup := by
  classical
  by_cases h : Nonempty (OutExit w side odd)
  · have hh := actual_out_positions_nodup w side odd (Classical.choice h) turn
    simpa only [R5StarArmPasses.outPieces,dif_pos h,List.flatMap_append,List.flatMap_map,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,outMoves,List.append_assoc] using hh
  · simp [R5StarArmPasses.outPieces,h]

/-- Native-frame transport retains the actual complete physical tiles. -/
theorem out_pass_placed_positions_nodup (w : WordVersion) (side : Fin 4)
    (odd : Bool) (f : NativeFrame) :
    (((R5StarArmPasses.passPieces ⟨w,.out side odd⟩).flatMap fun P =>
      R5StarDeliveryMoves.placed f (P.moves f.turn)).map Prod.fst).Nodup := by
  rw [R5StarArmPasses.passPieces]
  have h := original_out_pass_positions_nodup w side odd f.turn
  have hp := R5StarLiftCopyConsistent.placed_positions_nodup f
    ((R5StarArmPasses.outPieces w side odd).flatMap fun P => P.moves f.turn) h
  simpa only [R5StarDeliveryMoves.placed,List.flatMap_map,List.map_flatMap,
    List.map_map,Function.comp_def] using hp

private theorem siteConsistent_of_nodup :
    ∀ l : List R5StarDeliveryLinks.Move, (l.map Prod.fst).Nodup →
      R5StarColoredOneStep.SiteConsistent l
  | [], _ => by intro a ha; cases ha
  | x :: xs, h => by
    have hh := List.nodup_cons.mp h
    intro a ha b hb he
    rcases List.mem_cons.mp ha with ha | ha
    · subst a
      rcases List.mem_cons.mp hb with hb | hb
      · subst b; rfl
      · exfalso
        apply hh.1
        have hm : b.1 ∈ xs.map Prod.fst := List.mem_map_of_mem hb
        simpa only [←he] using hm
    · rcases List.mem_cons.mp hb with hb | hb
      · subst b
        exfalso
        apply hh.1
        have hm : a.1 ∈ xs.map Prod.fst := List.mem_map_of_mem ha
        simpa only [he] using hm
      · exact siteConsistent_of_nodup xs hh.2 a ha b hb he

/-- Unconditional internal consistency of the entire original OUT pass.
In particular this applies to every actual scheduled OUT context, without
an extra liveness, canonical-word or geometry hypothesis. -/
theorem out_pass_siteConsistent (w : WordVersion) (side : Fin 4)
    (odd : Bool) (f : NativeFrame) :
    R5StarColoredOneStep.SiteConsistent
      ((R5StarArmPasses.passPieces ⟨w,.out side odd⟩).flatMap fun P =>
        R5StarDeliveryMoves.placed f (P.moves f.turn)) :=
  siteConsistent_of_nodup _ (out_pass_placed_positions_nodup w side odd f)

#check @outMoves_cells
#print axioms outMoves_cells
#check @actual_out_positions_nodup
#print axioms actual_out_positions_nodup
#check @original_out_pass_positions_nodup
#print axioms original_out_pass_positions_nodup
#check @out_pass_placed_positions_nodup
#print axioms out_pass_placed_positions_nodup
#check @out_pass_siteConsistent
#print axioms out_pass_siteConsistent

#check @outGrid_ok
#print axioms outGrid_ok
#print axioms station_cells
#print axioms extra_cells
#print axioms middle_cells
#print axioms body_cells
end
end Tile.Section4.Round3.R5StarOutConsistent
