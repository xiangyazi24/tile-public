/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Cbp.Level
import Tile.Construction.Progress.ColoredOneStep
import Tile.Construction.Passes.Out.LiftConsistent
import Tile.Construction.Intake.DeliveryMoves
import Tile.Construction.Passes.Out.Consistent

/-! Intrinsic consistency of the actual SELECT continuation.  Arbitrary
original station rows project to the already checked CBP level.  The actual
TAKE suffix is a membership subset; no ambient/history compatibility is used. -/
set_option autoImplicit false
namespace Tile.Construction.Select.ContinuationConsistent
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit)
open Tile.Construction.Intake.DeliveryMoves
open Tile.Construction.Passes.Out.BtermLiftJ (Pt sh tailC segC headPiece segsC bodyM)
open Tile.Construction.Passes.Cbp.GridNodup (Bits X fam LevelData)
open Tile.Construction.Passes.Lift.Lift1J (P3)
noncomputable section

/-- Position projection, polymorphic in the unchanged source payload. -/
def cells {K : Type} (ms : List (Tile.Checker.FiniteSingletonTrace.PhysicalMove 3 K)) : List Pt :=
    ms.map (fun m => P3 m.1)
private def eastLocal : List Pt := (tailC ++ segC .first).map (· + ((31,0,0) : Pt))

/-- The original full row, retaining every actual tile and the chosen exit. -/
def fullRow {w : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (rows : Fin w.bits.length → Tile.Construction.Select.Select.Row)
        (ex : CbpExit w side odd start) :
    List StringMove :=
  ((List.finRange w.bits.length).flatMap fun c =>
    stationRaw side odd w.bits.length c.val (rows c)) ++
      (ex.extraMoves ++ ex.returnMoves)

/-- Read/write bits of the actual rows, padded outside the word length. -/
def beta {L : Nat} (rows : Fin L → Tile.Construction.Select.Select.Row) (i : Nat) : Bits :=
  if h : i < L then ((rows ⟨i,h⟩).b,(rows ⟨i,h⟩).bp,0) else (false,false,0)

theorem beta_dom {L : Nat} (rows : Fin L → Tile.Construction.Select.Select.Row) :
    ∀ i, beta rows i ∈ (Tile.Construction.Passes.Cbp.Level.cbpLevel false).dom := by
  intro i
  by_cases hi : i < L
  · simp only [beta,dif_pos hi,Tile.Construction.Passes.Cbp.Level.cbpLevel,
      Tile.Construction.Passes.Cbp.Level.cbpDom]
    cases (rows ⟨i,hi⟩).b <;> cases (rows ⟨i,hi⟩).bp <;> simp
  · simp [beta,hi,Tile.Construction.Passes.Cbp.Level.cbpLevel,
      Tile.Construction.Passes.Cbp.Level.cbpDom]

private theorem origin_cell (side : Fin 4) (odd : Bool)
    (L c : Nat) (hc : c < L) (q : Position 3) :
    P3 (Position.translate (cbpStationOrigin side odd L c) q) = P3 q + X c := by
  rw [cbpStationOrigin_eq,Tile.Construction.Dispatch.Cube.columnOrigin_coords L c hc]
  apply Prod.ext
  · simp [P3,X,Position.translate_apply,add_comm]
  · apply Prod.ext <;> simp [P3,X,Position.translate_apply,add_comm]

private theorem station_cells {L : Nat} (side : Fin 4) (odd : Bool)
    (rows : Fin L → Tile.Construction.Select.Select.Row) (c : Fin L) :
    cells (stationRaw side odd L c.val (rows c)) =
      ((Tile.Construction.Passes.Cbp.Level.cbpLevel odd).S (beta rows c.val)).map
          (· + X c.val) := by
  have hb : beta rows c.val = ((rows c).b,(rows c).bp,(0 : Fin 3)) := by
    simp [beta,dif_pos c.isLt]
  rw [hb]
  change cells (stationRaw side odd L c.val (rows c)) =
    (Tile.Construction.Passes.Cbp.Level.slotPts 0 odd (rows c).b (rows c).bp).map (· + X c.val)
  rw [← Tile.Construction.Passes.Cbp.Level.slotPts_side side odd (rows c).b (rows c).bp]
  simp only [cells,stationRaw,Tile.Construction.Passes.Cbp.Level.slotPts,
      Tile.Construction.Passes.Cbp.Level.toPt,
    List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro sl hsl
  exact origin_cell side odd L c.val c.isLt sl.1

private theorem finRange_flatMap {K : Type} : ∀ (L : Nat) (F : Nat → List K),
    (List.finRange L).flatMap (fun i => F i.val) = (List.range L).flatMap F
  | 0, F => by simp
  | L+1, F => by
    rw [List.finRange_succ,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_cons,
      List.flatMap_map,List.flatMap_map]
    exact congrArg (F 0 ++ ·) (finRange_flatMap L (fun k => F (k+1)))

private theorem stations_cells {L : Nat} (side : Fin 4) (odd : Bool)
    (rows : Fin L → Tile.Construction.Select.Select.Row) :
    cells ((List.finRange L).flatMap fun c => stationRaw side odd L c.val (rows c)) =
      fam (List.range L) (fun a => (Tile.Construction.Passes.Cbp.Level.cbpLevel odd).S
          (beta rows a)) := by
  simp only [cells,List.map_flatMap]
  change (List.finRange L).flatMap (fun c => cells (stationRaw side odd L c.val (rows c))) = _
  simp_rw [station_cells]
  exact finRange_flatMap L
    (fun a => ((Tile.Construction.Passes.Cbp.Level.cbpLevel odd).S (beta rows a)).map (· + X a))

private theorem shift_last (q : Pt) (m : Nat) :
    q + sh (m+1) = (q + ((31,0,0) : Pt)) + X m := by
  rcases q with ⟨x,y,z⟩
  simp [sh,X,Prod.mk_add_mk]
  omega

private theorem middle_cells : ∀ m : Nat,
    segsC m = fam (List.range m).reverse (fun _ => Tile.Construction.Passes.Cbp.Level.cbpNL)
  | 0 => rfl
  | m+1 => by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.segsC,middle_cells m]
    simp only [fam,List.range_succ,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.flatMap_cons]
    congr 1
    · simp only [Tile.Construction.Passes.Cbp.Level.cbpNL,
        Tile.Construction.Passes.Cbp.Level.retShift,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro q hq
      exact shift_last q m

/-- Only list/translation algebra is added to the existing exact body projection. -/
private theorem body_cells (m : Nat) :
    cells (bodyM m) = eastLocal.map (· + X m) ++
      (fam (List.range m).reverse (fun _ => Tile.Construction.Passes.Cbp.Level.cbpNL) ++
        Tile.Construction.Passes.Cbp.Level.cbpFst) := by
  rw [show cells (bodyM m) = Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells m
      from
    Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyM_positions m]
  simp only [Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,middle_cells,
      eastLocal,
    Tile.Construction.Passes.Cbp.Level.cbpFst,List.map_append,List.map_map,Function.comp_def]
  simp only [shift_last,show sh 0 = ((-1,0,0) : Pt) from rfl,List.append_assoc]

private theorem extra_cells {w : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (ex : CbpExit w side odd start) :
    cells ex.extraMoves = [((31,2,0) : Pt) + X (w.bits.length-1)] := by
  have hlast : w.bits.length-1 < w.bits.length := by have := ex.column.isLt; omega
  have hcol : ex.column.val = w.bits.length-1 := by have := ex.final; omega
  simp only [cells,CbpExit.extraMoves,List.map_singleton]
  rw [hcol,cbpStationOrigin_eq,Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hlast]
  congr 1
  apply Prod.ext
  · simp [P3,X,Position.translate_apply,add_comm]
  · apply Prod.ext <;> simp [P3,X,Position.translate_apply,add_comm]

/-- The arbitrary actual row list uses precisely the existing CBP level. -/
theorem fullRow_cells {w : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (rows : Fin w.bits.length → Tile.Construction.Select.Select.Row)
        (ex : CbpExit w side odd start) :
    cells (fullRow rows ex) = (Tile.Construction.Passes.Cbp.Level.cbpLevel odd).cells (beta rows)
        w.bits.length := by
  have hr : cells ex.returnMoves = cells (bodyM (w.bits.length-1)) := by
    simp only [cells,CbpExit.returnMoves,List.map_map,Function.comp_def]
  simp only [fullRow,cells,List.map_append]
  change cells ((List.finRange w.bits.length).flatMap fun c =>
    stationRaw side odd w.bits.length c.val (rows c)) ++
      (cells ex.extraMoves ++ cells ex.returnMoves) = _
  rw [stations_cells,extra_cells,hr,body_cells]
  simp only [LevelData.cells,Tile.Construction.Passes.Cbp.Level.cbpLevel,
      Tile.Construction.Passes.Cbp.Level.cbpLst,
    Tile.Construction.Passes.Cbp.Level.retShift,eastLocal,List.map_append,List.map_cons,
    List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {G : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
      {alpha : (code.system hcode).State}
  {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}
open Tile.Construction.Intake.SourceSelection

/-- The original TAKE row at its column and original exit-derived rows elsewhere. -/
def selectedRows (sel : SourceSelection cert x u) (c : Fin sel.role.word.bits.length) :
    Tile.Construction.Select.Select.Row :=
  if c.val = sel.role.column.val then sel.role.trace.row
  else (Tile.Construction.Select.Tail.colTrace sel.exit c.val c.isLt).row

/-- Every selected station still reads its original source-word bit. -/
theorem selectedRows_b (sel : SourceSelection cert x u)
    (c : Fin sel.role.word.bits.length) :
    (selectedRows sel c).b = sel.role.word.bits[c.val]'c.isLt := by
  unfold selectedRows
  split_ifs with hc
  · have heq : c = sel.role.column := Fin.ext hc
    subst c
    exact sel.role.trace.read_eq
  · exact (Tile.Construction.Select.Tail.colTrace sel.exit c.val c.isLt).read_eq

/-- Written bits agree with the original exit output, including the actual TAKE column. -/
theorem selectedRows_bp (sel : SourceSelection cert x u)
    (c : Fin sel.role.word.bits.length) :
    (selectedRows sel c).bp = sel.exit.output[c.val]'(by
      rw [Tile.Construction.Select.Tail.output_length]; exact c.isLt) := by
  unfold selectedRows
  split_ifs with hc
  · have heq : c = sel.role.column := Fin.ext hc
    subst c
    have hlen : sel.role.trace.writtenPrefix.length = sel.role.column.val := by
      rw [sel.role.trace.path.length,List.length_take]
      exact Nat.min_eq_left (Nat.le_of_lt sel.role.column.isLt)
    have hp := congrArg (fun bits : List Bool => bits[sel.role.column.val]?)
      (Tile.Construction.Select.Tail.take_prefix sel)
    rw [List.getElem?_append_right (by omega),hlen,Nat.sub_self] at hp
    simp only [List.getElem?_cons_zero] at hp
    rw [List.getElem?_take_of_lt (Nat.lt_succ_self _),
      List.getElem?_eq_getElem (by
        rw [Tile.Construction.Select.Tail.output_length]; exact sel.role.column.isLt)] at hp
    exact Option.some.inj hp
  · exact Tile.Construction.Select.Tail.colTrace_bp sel.exit c.val c.isLt

/-- The selected exit and actual dispatch root retain the same original word length. -/
theorem selected_root_length (sel : SourceSelection cert x u) :
    sel.root.word.bits.length = sel.role.word.bits.length := by
  rw [sel.root_word,Tile.Construction.Select.Tail.output_length]

/-- Root-word coupling uses the existing root output identity, with no extra hypothesis. -/
theorem selectedRows_bp_root (sel : SourceSelection cert x u)
    (c : Fin sel.role.word.bits.length) :
    (selectedRows sel c).bp = sel.root.word.bits.getD c.val false := by
  rw [sel.root_word,List.getD_eq_getElem _ _ (by
    rw [Tile.Construction.Select.Tail.output_length]; exact c.isLt)]
  exact selectedRows_bp sel c

/-- The level-zero bits are the actual input/read and root/output/write column bits. -/
theorem selected_beta_column (sel : SourceSelection cert x u)
    (c : Fin sel.role.word.bits.length) :
    beta (selectedRows sel) c.val =
      (sel.role.word.bits[c.val]'c.isLt,sel.root.word.bits.getD c.val false,0) := by
  simp only [beta,dif_pos c.isLt]
  rw [selectedRows_b,selectedRows_bp_root]

/-- Original SELECT full-row projection, ready for symbolic level composition. -/
theorem selected_fullRow_cells (sel : SourceSelection cert x u) :
    cells (fullRow (selectedRows sel) sel.exit) =
      (Tile.Construction.Passes.Cbp.Level.cbpLevel sel.role.odd).cells
        (beta (selectedRows sel)) sel.role.word.bits.length :=
  fullRow_cells (selectedRows sel) sel.exit

/-- Every actual continuation move belongs to the placed original full row. -/
theorem continuation_subset (sel : SourceSelection cert x u) :
    ∀ m ∈ selectContinuation sel,
      m ∈ placed sel.role.frame (fullRow (selectedRows sel) sel.exit) := by
  have station_mem (c : Fin sel.role.word.bits.length)
      (m : Tile.Construction.Intake.DeliveryLinks.Move)
      (hm : m ∈ placed sel.role.frame
        (stationRaw sel.role.side sel.role.odd sel.role.word.bits.length c.val
            (selectedRows sel c))) :
      m ∈ placed sel.role.frame (fullRow (selectedRows sel) sel.exit) := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    apply List.mem_map.mpr
    refine ⟨a,List.mem_append_left _ ?_,rfl⟩
    exact List.mem_flatMap.mpr ⟨c,List.mem_finRange c,ha⟩
  intro m hm
  have hm' : m ∈ takeRest sel ∨ m ∈ laterStations sel ∨
      m ∈ placed sel.role.frame sel.exit.extraMoves ∨
      m ∈ placed sel.role.frame sel.exit.returnMoves := by
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  rcases hm' with ht | hl | he | hr
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    apply station_mem sel.role.column
    apply List.mem_map.mpr
    refine ⟨a,?_,rfl⟩
    simpa only [selectedRows,if_pos rfl,if_true] using List.mem_of_mem_drop ha
  · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hl
    have hlt : sel.role.column.val < c.val := of_decide_eq_true (List.mem_filter.mp hc).2
    apply station_mem c
    simpa only [selectedRows,if_neg (by omega : ¬ c.val = sel.role.column.val)] using hm
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    apply List.mem_map.mpr
    exact ⟨a,List.mem_append_right _ (List.mem_append_left _ ha),rfl⟩
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    apply List.mem_map.mpr
    exact ⟨a,List.mem_append_right _ (List.mem_append_right _ ha),rfl⟩

end

#check @cells
#print axioms cells
#check @beta
#print axioms beta
#check @fullRow
#print axioms fullRow
#check @fullRow_cells
#print axioms fullRow_cells
#check @selectedRows
#print axioms selectedRows
#check @selectedRows_b
#print axioms selectedRows_b
#check @selectedRows_bp
#print axioms selectedRows_bp
#check @selected_root_length
#print axioms selected_root_length
#check @selectedRows_bp_root
#print axioms selectedRows_bp_root
#check @selected_beta_column
#print axioms selected_beta_column
#check @selected_fullRow_cells
#print axioms selected_fullRow_cells
#check @continuation_subset
#print axioms continuation_subset
end Tile.Construction.Select.ContinuationConsistent
