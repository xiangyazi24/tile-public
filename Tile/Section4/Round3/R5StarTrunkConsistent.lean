/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarSelectContinuationConsistent
import Tile.Section4.Round3.R5StarFupConsistent
import Tile.Section4.Round3.R5StarFanConsistent

/-! Intrinsic consistency of the original SELECT continuation and complete
CBP/FUP/FAN dispatch delivery. Existing checked row and adjacent-row geometry
is coupled by actual source words, frames and table scans; full tiles remain
unchanged throughout the original-list membership argument. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarTrunkConsistent
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open R5StarOutgoingSource
open R5StarOutgoingSource.Dispatch (Root SourcePiece)
open R5StarDeliveryMoves R5StarSelectContinuationConsistent
noncomputable section

/-- Rows of the original root's actual CBP phase. -/
def phaseRows (root : Root) (phase : Fin (root.content.n+1))
    (c : Fin (root.phaseWord phase.val).bits.length) : PassDriverSelect.Row :=
  (R5StarTrunkTraces.phaseTrace root phase c).row

/-- Read/write bits of those exact rows, with the accepted padding convention. -/
def phaseBeta (root : Root) (phase : Fin (root.content.n+1)) : Nat → R5StarGridNodup.Bits :=
  beta (phaseRows root phase)

/-- The source list is exactly one placed original full row, including all tiles. -/
theorem phaseMoves_eq (root : Root) (phase : Fin (root.content.n+1)) :
    phaseMoves root phase = placed (root.phaseFrame phase.val)
      (fullRow (phaseRows root phase) (R5StarTrunkTraces.phaseExit root phase)) := by
  simp only [phaseMoves,pieceMoves,Dispatch.SourcePiece.frame,Dispatch.SourcePiece.moves,
    fullRow,phaseRows,stationRaw,placed,List.map_append,List.map_flatMap,List.append_assoc]

/-- Original unplaced phase geometry is the already checked CBP level. -/
theorem phaseRow_cells (root : Root) (phase : Fin (root.content.n+1)) :
    cells (fullRow (phaseRows root phase) (R5StarTrunkTraces.phaseExit root phase)) =
      (R5StarCbpLevel.cbpLevel (root.phaseParity phase.val)).cells
        (phaseBeta root phase) (root.phaseWord phase.val).bits.length :=
  fullRow_cells _ _

/-- Each original complete CBP phase has distinct placed positions. -/
theorem phaseMoves_positions_nodup (root : Root) (phase : Fin (root.content.n+1)) :
    ((phaseMoves root phase).map Prod.fst).Nodup := by
  rw [phaseMoves_eq]
  exact R5StarLiftCopyConsistent.placed_positions_nodup _ _ (fullRow_positions_nodup _ _)

/-- Full-tile consistency of each original phase, without ambient assumptions. -/
theorem phaseMoves_siteConsistent (root : Root) (phase : Fin (root.content.n+1)) :
    R5StarColoredOneStep.SiteConsistent (phaseMoves root phase) := by
  intro a ha b hb hpos
  exact congrArg Prod.snd
    (List.inj_on_of_nodup_map (phaseMoves_positions_nodup root phase) ha hb hpos)

/-- The actual phase row reads its original input word. -/
theorem phaseRows_b (root : Root) (phase : Fin (root.content.n+1))
    (c : Fin (root.phaseWord phase.val).bits.length) :
    (phaseRows root phase c).b = (root.phaseWord phase.val).bits[c.val]'c.isLt :=
  (R5StarTrunkTraces.phaseTrace root phase c).read_eq

/-- Prefix/suffix scan composition identifies the actual emitted bit at a column. -/
private theorem scanColumn_get {side : Fin 4} {odd : Bool} {D : PassDriverSelect.Data}
    (hM : OutPrefixEffect.SameMachine (cbpData side odd) D) (start : Nat)
    (word : List Bool) (h : R5StarTrunkTraces.ScanRun D start word) (c : Fin word.length) :
    (D.tableScan start (OutPrefixEffect.lift word)).2[c.val]? =
      some (R5StarTrunkTraces.scanColumn hM start word h c).row.bp := by
  let tr := R5StarTrunkTraces.scanColumn hM start word h c
  have hlen : tr.writtenPrefix.length = c.val := by
    rw [tr.path.length,List.length_take]
    exact Nat.min_eq_left (Nat.le_of_lt c.isLt)
  have hp := congrArg Prod.snd
    (D.tableScan_append start (OutPrefixEffect.lift (word.take (c.val+1)))
      (OutPrefixEffect.lift (word.drop (c.val+1))))
  rw [← OutPrefixEffect.lift_append,List.take_append_drop] at hp
  simp only [R5StarTrunkTraces.scan_take_succ] at hp
  change (D.tableScan start (OutPrefixEffect.lift word)).2 =
    (tr.writtenPrefix ++ [tr.row.bp]) ++ _ at hp
  rw [hp,List.getElem?_append_left (by simp [hlen]),
    List.getElem?_append_right (by omega),hlen,Nat.sub_self]
  rfl

/-- Each actual phase write is the corresponding original exit-output bit. -/
theorem phaseRows_bp (root : Root) (phase : Fin (root.content.n+1))
    (c : Fin (root.phaseWord phase.val).bits.length) :
    (phaseRows root phase c).bp = (R5StarTrunkTraces.phaseExit root phase).output[c.val]'(by
      rw [R5StarSelectTail.output_length]; exact c.isLt) := by
  have hp := scanColumn_get
    (R5StarTrunkTraces.sideTable_machine root.side (root.phaseParity phase.val))
    (root.phaseStart phase.val) (root.phaseWord phase.val).bits
    (R5StarTrunkTraces.phase_run root phase) c
  have hout := R5StarTrunkTraces.scanExit_output
    (R5StarTrunkTraces.sideTable_machine root.side (root.phaseParity phase.val))
    (root.phaseStart phase.val) (root.phaseWord phase.val)
    (R5StarTrunkTraces.phase_run root phase)
    (R5StarTrunkTraces.phaseWord_pos root phase.val) (root.phaseKey phase.val)
    (R5StarTrunkTraces.phase_facts root phase).2
  change (R5StarTrunkTraces.phaseExit root phase).output = _ at hout
  rw [← hout,List.getElem?_eq_getElem (by
    rw [R5StarSelectTail.output_length]; exact c.isLt)] at hp
  exact Option.some.inj hp.symm

/-- Consecutive original phase words have the same column domain. -/
theorem phase_word_length_next (root : Root) (phase next : Fin (root.content.n+1))
    (hstep : next.val = phase.val+1) :
    (root.phaseWord next.val).bits.length = (root.phaseWord phase.val).bits.length := by
  rw [← R5StarTrunkTraces.phaseExit_output_next root phase next hstep,
    R5StarSelectTail.output_length]

/-- Existing phase-exit output supplies next-phase read/write coupling. -/
theorem phaseRows_bp_next (root : Root) (phase next : Fin (root.content.n+1))
    (hstep : next.val = phase.val+1) (c : Fin (root.phaseWord phase.val).bits.length) :
    (phaseRows root phase c).bp = (root.phaseWord next.val).bits.getD c.val false := by
  rw [← R5StarTrunkTraces.phaseExit_output_next root phase next hstep,
    List.getD_eq_getElem _ _ (by rw [R5StarSelectTail.output_length]; exact c.isLt)]
  exact phaseRows_bp root phase c

/-- Actual finite-column bits, ready for the existing grid pair coupling. -/
theorem phaseBeta_column (root : Root) (phase next : Fin (root.content.n+1))
    (hstep : next.val = phase.val+1) (c : Fin (root.phaseWord phase.val).bits.length) :
    phaseBeta root phase c.val = ((root.phaseWord phase.val).bits[c.val]'c.isLt,
      (root.phaseWord next.val).bits.getD c.val false,0) := by
  simp only [phaseBeta,beta,dif_pos c.isLt]
  rw [phaseRows_b,phaseRows_bp_next root phase next hstep]
 

open R5StarGridNodup R5StarSourceSelection

/-- All installed CBP phases preserve the original root word length. -/
theorem phase_word_length (root : Root) (phase : Fin (root.content.n+1)) :
    (root.phaseWord phase.val).bits.length = root.word.bits.length := by
  have all : ∀ i, i < root.content.n+1 →
      (root.phaseWord i).bits.length = root.word.bits.length := by
    intro i
    induction i with
    | zero => intro _; exact congrArg List.length root.word_eq.symm
    | succ i ih =>
      intro hi
      exact (phase_word_length_next root ⟨i,by omega⟩ ⟨i+1,hi⟩ rfl).trans (ih (by omega))
  exact all phase.val phase.isLt

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {G : (R5StarHistory.simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : R5StarAdm0.LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

/-- Original SELECT full row followed by the original CBP rows, before placement. -/
def rowMoves (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+2)) : List StringMove :=
  if h : k.val = 0 then fullRow (selectedRows sel) sel.exit
  else fullRow (phaseRows sel.root ⟨k.val-1,by omega⟩)
    (R5StarTrunkTraces.phaseExit sel.root ⟨k.val-1,by omega⟩)

def rowOdd (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+2)) : Bool :=
  if k.val = 0 then sel.role.odd else sel.root.phaseParity (k.val-1)

def rowBeta (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+2)) : Nat → Bits :=
  if h : k.val = 0 then beta (selectedRows sel)
  else phaseBeta sel.root ⟨k.val-1,by omega⟩

private theorem rowCells (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+2)) :
    cells (rowMoves sel k) = (R5StarCbpLevel.cbpLevel (rowOdd sel k)).cells
      (rowBeta sel k) sel.role.word.bits.length := by
  by_cases h : k.val = 0
  · simp only [rowMoves,rowOdd,rowBeta,dif_pos h,if_pos h]; exact selected_fullRow_cells sel
  · simp only [rowMoves,rowOdd,rowBeta,dif_neg h,if_neg h]
    rw [phaseRow_cells,phase_word_length,selected_root_length]

private theorem rowBeta_dom (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+2)) :
    ∀ a, rowBeta sel k a ∈ (R5StarCbpLevel.cbpLevel (rowOdd sel k)).dom := by
  by_cases h : k.val = 0
  · simpa only [rowBeta,rowOdd,dif_pos h,if_pos h,R5StarCbpLevel.cbpLevel] using beta_dom (selectedRows sel)
  · simpa only [rowBeta,rowOdd,dif_neg h,if_neg h,phaseBeta,R5StarCbpLevel.cbpLevel] using
      beta_dom (phaseRows sel.root ⟨k.val-1,by omega⟩)

private theorem rowOdd_next (sel : SourceSelection cert x u)
    (k l : Fin (sel.root.content.n+2)) (h : l.val = k.val+1) : rowOdd sel l = !(rowOdd sel k) := by
  by_cases hk : k.val = 0
  · have hl : l.val = 1 := by omega
    simp only [rowOdd,hl,hk,if_pos,show (1:Nat) ≠ 0 by omega,if_neg,if_false,Nat.sub_self]
    change (!sel.root.parity) = (!sel.role.odd)
    rw [sel.root_parity]
  · have hl : l.val ≠ 0 := by omega
    simp only [rowOdd,if_neg hk,if_neg hl]
    have he : l.val-1 = (k.val-1)+1 := by omega
    rw [he,Root.phaseParity,R5AlignPaceJ.passParity_succ]
    rfl

private theorem rowCouple (sel : SourceSelection cert x u)
    (k l : Fin (sel.root.content.n+2)) (h : l.val = k.val+1) :
    ∀ a, R5StarCbpLevel.writeRead (rowBeta sel k a) (rowBeta sel l a) = true := by
  intro a
  have hl : l.val ≠ 0 := by omega
  have lenl : (sel.root.phaseWord (l.val-1)).bits.length = sel.role.word.bits.length :=
    (phase_word_length sel.root ⟨l.val-1,by omega⟩).trans (selected_root_length sel)
  by_cases ha : a < sel.role.word.bits.length
  · have hal : a < (sel.root.phaseWord (l.val-1)).bits.length := by omega
    by_cases hk : k.val = 0
    · have he : l.val-1 = 0 := by omega
      simp only [rowBeta,dif_pos hk,dif_neg hl]
      rw [selected_beta_column sel ⟨a,ha⟩]
      simp only [phaseBeta,beta,dif_pos hal,R5StarCbpLevel.writeRead]
      rw [phaseRows_b]
      have hw : (sel.root.phaseWord (l.val-1)).bits = sel.root.word.bits := by
        rw [he]; exact sel.root.word_eq.symm
      simp only [hw]
      rw [List.getD_eq_getElem _ _ (by rw [selected_root_length]; exact ha)]
      simp
    · have lenk : (sel.root.phaseWord (k.val-1)).bits.length = sel.role.word.bits.length :=
        (phase_word_length sel.root ⟨k.val-1,by omega⟩).trans (selected_root_length sel)
      have hak : a < (sel.root.phaseWord (k.val-1)).bits.length := by omega
      have he : l.val-1 = (k.val-1)+1 := by omega
      simp only [rowBeta,dif_neg hk,dif_neg hl,phaseBeta,beta,dif_pos hak,dif_pos hal,
        R5StarCbpLevel.writeRead]
      rw [phaseRows_bp_next sel.root ⟨k.val-1,by omega⟩ ⟨l.val-1,by omega⟩ he,
        phaseRows_b,List.getD_eq_getElem _ _ hal]
      simp
  · by_cases hk : k.val = 0
    · have hal : ¬a < (sel.root.phaseWord (l.val-1)).bits.length := by omega
      simp [rowBeta,hk,hl,beta,phaseBeta,ha,hal,R5StarCbpLevel.writeRead]
    · have lenk : (sel.root.phaseWord (k.val-1)).bits.length = sel.role.word.bits.length :=
        (phase_word_length sel.root ⟨k.val-1,by omega⟩).trans (selected_root_length sel)
      have hak : ¬a < (sel.root.phaseWord (k.val-1)).bits.length := by omega
      have hal : ¬a < (sel.root.phaseWord (l.val-1)).bits.length := by omega
      simp [rowBeta,hk,hl,beta,phaseBeta,hak,hal,R5StarCbpLevel.writeRead]

/-- Original rows translated into the single SELECT frame; all tile payloads are retained. -/
def levelMoves (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+2)) : List StringMove :=
  (rowMoves sel k).map fun m =>
    (Position.translate (PassDriverSelect.pos 0 (17*(k.val:Int)) 0) m.1,m.2)

private theorem levelCells (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+2)) :
    cells (levelMoves sel k) = (cells (rowMoves sel k)).map
      (· + ((0,17*(k.val:Int),0) : Pt)) := by
  simp only [levelMoves,cells,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro m _
  apply Prod.ext
  · simp [R5Lift1J.P3,Position.translate,PassDriverSelect.pos,add_comm]
  · apply Prod.ext <;> simp [R5Lift1J.P3,Position.translate,PassDriverSelect.pos,add_comm]

private theorem levels_nodup (sel : SourceSelection cert x u) :
    ((List.finRange (sel.root.content.n+2)).flatMap fun k => cells (levelMoves sel k)).Nodup := by
  let ls := (List.finRange (sel.root.content.n+2)).map fun k => (k.val,cells (levelMoves sel k))
  have each : ∀ v ∈ ls, v.2.Nodup ∧ ∀ p ∈ v.2, InLevel v.1 p := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
    rw [levelCells,rowCells]
    refine ⟨(LevelData.cells_nodup (R5StarCbpLevel.cbpLevel_ok _) (rowBeta_dom sel k) sel.role.word.bits.length).map ?_,?_⟩
    · intro a b hab
      exact add_right_cancel hab
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      have hL : 1 ≤ sel.role.word.bits.length := by have := sel.role.column.isLt; omega
      obtain ⟨a,ha,r,hr,rfl⟩ := LevelData.cells_box (R5StarCbpLevel.cbpLevel_ok _)
        (rowBeta_dom sel k) hL hq
      rcases hr with ⟨_,_,hylo,hyhi,_⟩
      change 17*(k.val:Int)-1 ≤ (r.2.1+0) + 17*(k.val:Int) ∧
        (r.2.1+0) + 17*(k.val:Int) ≤ 17*(k.val:Int)+25
      constructor <;> omega
  have chain : List.IsChain (fun v w => w.1 = v.1+1 ∧ List.Disjoint v.2 w.2) ls := by
    refine List.isChain_iff_getElem.mpr fun i hi => ?_
    simp only [ls,List.length_map,List.length_finRange] at hi
    simp only [ls,List.getElem_map,List.getElem_finRange,Fin.val_mk]
    refine ⟨rfl,?_⟩
    let k : Fin (sel.root.content.n+2) := ⟨i,by omega⟩
    let l : Fin (sel.root.content.n+2) := ⟨i+1,hi⟩
    change List.Disjoint (cells (levelMoves sel k)) (cells (levelMoves sel l))
    rw [levelCells,levelCells,rowCells,rowCells]
    have dis := pair_disjoint (R5StarCbpLevel.cbp_cbp_ok (rowOdd sel k))
      (R5StarCbpLevel.cbpLevel_ok (rowOdd sel k)) (R5StarCbpLevel.cbpLevel_ok (!(rowOdd sel k)))
      (rowBeta_dom sel k) (by simpa only [rowOdd_next sel k l rfl] using rowBeta_dom sel l)
      (rowCouple sel k l rfl) sel.role.word.bits.length
    intro p hp hp'
    obtain ⟨a,ha,ea⟩ := List.mem_map.mp hp
    obtain ⟨b,hb,eb⟩ := List.mem_map.mp hp'
    apply dis ha
    apply List.mem_map.mpr
    refine ⟨b,?_,?_⟩
    · simpa only [rowOdd_next sel k l rfl] using hb
    · have e : b + (up 0) = a := by
        apply Prod.ext
        · have := congrArg Prod.fst (ea.trans eb.symm); simp [up,k,l] at *; omega
        · apply Prod.ext
          · have := congrArg (fun p : Pt => p.2.1) (ea.trans eb.symm); simp [up,k,l] at *; omega
          · have := congrArg (fun p : Pt => p.2.2) (ea.trans eb.symm); simp [up,k,l] at *; omega
      exact e
  simpa only [ls,List.flatMap_map,Function.comp_def] using (nodup_levels ls each chain).1

/-- The full original SELECT row and every CBP phase have distinct positions. -/
theorem select_phases_full_positions_nodup (sel : SourceSelection cert x u) :
    ((placed sel.role.frame ((List.finRange (sel.root.content.n+2)).flatMap
      (levelMoves sel))).map Prod.fst).Nodup := by
  apply R5StarLiftCopyConsistent.placed_positions_nodup
  have h := levels_nodup sel
  have hc : (cells ((List.finRange (sel.root.content.n+2)).flatMap (levelMoves sel))).Nodup := by
    simpa only [cells,List.map_flatMap] using h
  have hp : ((((List.finRange (sel.root.content.n+2)).flatMap (levelMoves sel)).map Prod.fst).map
      R5Lift1J.P3).Nodup := by simpa only [cells,List.map_map,Function.comp_def] using hc
  exact hp.of_map

/-- Every actual SELECT-continuation or CBP-phase move is in the original full-row chain. -/
theorem select_phases_subset (sel : SourceSelection cert x u) :
    ∀ m ∈ selectContinuation sel ++
      (List.finRange (sel.root.content.n+1)).flatMap (phaseMoves sel.root),
    m ∈ placed sel.role.frame ((List.finRange (sel.root.content.n+2)).flatMap (levelMoves sel)) := by
  intro m hm
  rcases List.mem_append.mp hm with hs | hp
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (continuation_subset sel m hs)
    apply List.mem_map.mpr
    refine ⟨q, List.mem_flatMap.mpr ⟨0,List.mem_finRange _,?_⟩,rfl⟩
    simp only [levelMoves]
    apply List.mem_map.mpr
    refine ⟨q,by simpa [rowMoves] using hq,?_⟩
    apply Prod.ext
    · funext axis
      fin_cases axis <;> simp [Position.translate,PassDriverSelect.pos]
    · rfl
  · obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hp
    rw [phaseMoves_eq] at hm
    obtain ⟨q,hq,heq⟩ := List.mem_map.mp hm
    let k : Fin (sel.root.content.n+2) := ⟨p.val+1,by have := p.isLt; omega⟩
    apply List.mem_map.mpr
    refine ⟨(Position.translate (PassDriverSelect.pos 0 (17*(k.val:Int)) 0) q.1,q.2),
      List.mem_flatMap.mpr ⟨k,List.mem_finRange _,?_⟩,?_⟩
    · apply List.mem_map.mpr
      refine ⟨q,?_,rfl⟩
      simpa [rowMoves,k] using hq
    · rw [← heq]
      apply Prod.ext
      · simp only [Root.phaseFrame,R5StarPredSeams.frame_shift_place,sel.root_frame,k]
        rfl
      · rfl

/-- Intrinsic consistency of the actual SELECT continuation and all original CBP phases. -/
theorem select_phases_siteConsistent (sel : SourceSelection cert x u) :
    R5StarColoredOneStep.SiteConsistent (selectContinuation sel ++
      (List.finRange (sel.root.content.n+1)).flatMap (phaseMoves sel.root)) := by
  intro a ha b hb hpos
  exact congrArg Prod.snd (List.inj_on_of_nodup_map (select_phases_full_positions_nodup sel)
    (select_phases_subset sel a ha) (select_phases_subset sel b hb) hpos)
open R5StarFupConsistent R5StarFupLevel


open R5StarFupConsistent

private theorem parAt_succ (p : Bool) : ∀ j : Nat,
    PassDriverFupStage.parAt p (j+1) = !(PassDriverFupStage.parAt p j) := by
  intro j
  induction j generalizing p with
  | zero => rfl
  | succ j ih => simpa only [PassDriverFupStage.parAt] using ih (!p)

private theorem passParity_parAt (p : Bool) : ∀ j : Nat,
    R5AlignPaceJ.passParity p j = PassDriverFupStage.parAt p (j+1)
  | 0 => rfl
  | j+1 => by rw [R5AlignPaceJ.passParity_succ,parAt_succ,passParity_parAt p j]

/-- Every original FUP pass retains the common column domain of the root. -/
theorem fup_word_length (root : Root) (j : Fin 9) :
    (root.fupWord j).bits.length = root.word.bits.length := by
  have ho := R5StarTrunkTraces.phaseExit_output_fup root ⟨root.content.n,by omega⟩ rfl
  have hl := congrArg List.length ho
  rw [R5StarSelectTail.output_length,phase_word_length] at hl
  exact hl.symm

private theorem cbp_fup_parity (root : Root) :
    root.fupParity 0 = !(root.phaseParity root.content.n) := by
  change PassDriverFupStage.parAt root.parity (root.content.n+2) =
    !(R5AlignPaceJ.passParity root.parity root.content.n)
  rw [passParity_parAt,show root.content.n+2 = (root.content.n+1)+1 from rfl,parAt_succ]

private theorem fup_pair_parity (root : Root) (j j' : Fin 9) (h : j'.val = j.val+1) :
    root.fupParity j' = !(root.fupParity j) := by
  simp only [Root.fupParity,h,parAt_succ]

private theorem cbp_fup_couple (root : Root) : ∀ a,
    R5StarCbpLevel.writeRead (phaseBeta root ⟨root.content.n,by omega⟩ a)
      (fupBeta root 0 a) = true := by
  intro a
  have hl : (root.phaseWord root.content.n).bits.length = (root.fupWord 0).bits.length :=
    (phase_word_length root ⟨root.content.n,by omega⟩).trans (fup_word_length root 0).symm
  by_cases ha : a < (root.phaseWord root.content.n).bits.length
  · have hb : a < (root.fupWord 0).bits.length := by omega
    simp only [phaseBeta,beta,dif_pos ha,fupBeta,R5StarCbpLevel.writeRead]
    rw [phaseRows_bp,List.getD_eq_getElem _ _ hb]
    have he := R5StarTrunkTraces.phaseExit_output_fup root ⟨root.content.n,by omega⟩ rfl
    simp only [he]
    simp
  · have hb : ¬a < (root.fupWord 0).bits.length := by omega
    simp only [phaseBeta,beta,dif_neg ha,fupBeta,R5StarCbpLevel.writeRead]
    rw [List.getD_eq_default _ false (Nat.le_of_not_gt hb)]
    rfl

private theorem cbp_fup_disjoint (sel : SourceSelection cert x u) :
    List.Disjoint
      ((R5StarCbpLevel.cbpLevel (sel.root.phaseParity sel.root.content.n)).cells
        (phaseBeta sel.root ⟨sel.root.content.n,by omega⟩) sel.role.word.bits.length)
      (((fupLevel 0 (sel.root.fupParity 0)).cells (fupBeta sel.root 0)
        sel.role.word.bits.length).map (· + up 0)) := by
  rw [cbp_fup_parity]
  exact pair_disjoint (β := phaseBeta sel.root ⟨sel.root.content.n,by omega⟩)
    (β' := fupBeta sel.root 0) (cbp_fup_ok _) (R5StarCbpLevel.cbpLevel_ok _) (fupLevel_ok _ _)
    (by simpa only [phaseBeta,R5StarCbpLevel.cbpLevel] using
      beta_dom (phaseRows sel.root ⟨sel.root.content.n,by omega⟩))
    (by simpa only [cbp_fup_parity] using fupBeta_dom sel.root 0)
    (cbp_fup_couple (code := code) sel.root) _

private theorem fup_pair_disjoint (sel : SourceSelection cert x u)
    (j j' : Fin 9) (h : j'.val = j.val+1) :
    List.Disjoint ((fupLevel j (sel.root.fupParity j)).cells (fupBeta sel.root j)
        sel.role.word.bits.length)
      (((fupLevel j' (sel.root.fupParity j')).cells (fupBeta sel.root j')
        sel.role.word.bits.length).map (· + up 7)) := by
  have hj : j.val < 8 := by have := j'.isLt; omega
  have he : j' = j+1 := by
    apply Fin.ext
    change j'.val = (j.val+1)%9
    omega
  rw [fup_pair_parity sel.root j j' h,he]
  exact pair_disjoint (fup_fup_ok j hj _) (fupLevel_ok _ _) (fupLevel_ok _ _)
    (fupBeta_dom sel.root j)
    (by simpa only [← he,← fup_pair_parity sel.root j j' h] using fupBeta_dom sel.root j')
    (by intro a; change (_ == _) = true; simp only [fupBeta,Root.fupWord]; simp) _

private theorem ofsAt_eq (v : Position 3) : ∀ j : Nat,
    PassDriverFupStage.ofsAt v j =
      Position.translate (PassDriverSelect.pos 0 (17*(j:Int)) (7*(j:Int))) v := by
  intro j
  induction j generalizing v with
  | zero => funext axis; fin_cases axis <;> simp [PassDriverFupStage.ofsAt,Position.translate,PassDriverSelect.pos]
  | succ j ih =>
    rw [PassDriverFupStage.ofsAt,ih]
    funext axis
    fin_cases axis <;> simp [Position.translate,PassDriverSelect.pos,PassDriverFupSeam.V,
      PassDriverFUPPieceGenerated.pos,Tile.Checker.TreeStock.pos,Matrix.vecHead,Matrix.vecTail] <;> omega

/-- Exact placement of original FUP passes in the original SELECT/root frame. -/
theorem fup_frame_place (root : Root) (j : Fin 9) (q : Position 3) :
    (root.fupFrame j).place q = root.frame.place
      (Position.translate (PassDriverSelect.pos 0 (17*((root.content.n+2+j.val:Nat):Int))
        (7*(j.val:Int))) q) := by
  simp only [Root.fupFrame,Root.fupFirstFrame,R5StarPredSeams.frame_shift_place,ofsAt_eq]
  apply congrArg root.frame.place
  funext axis
  fin_cases axis <;> simp [Position.translate,PassDriverSelect.pos,Tile.Checker.TreeStock.pos,Matrix.vecHead,Matrix.vecTail] <;> omega

/-- Original full SELECT/CBP rows followed by the original nine FUP source rows. -/
def allRows (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+11)) : List StringMove :=
  if h : k.val < sel.root.content.n+2 then rowMoves sel ⟨k.val,h⟩
  else R5StarFupConsistent.sourceRow sel.root ⟨k.val-(sel.root.content.n+2),by omega⟩

def allData (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+11)) : LevelData :=
  if h : k.val < sel.root.content.n+2 then R5StarCbpLevel.cbpLevel (rowOdd sel ⟨k.val,h⟩)
  else fupLevel ⟨k.val-(sel.root.content.n+2),by omega⟩
    (sel.root.fupParity ⟨k.val-(sel.root.content.n+2),by omega⟩)

def allBeta (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+11)) : Nat → Bits :=
  if h : k.val < sel.root.content.n+2 then rowBeta sel ⟨k.val,h⟩
  else fupBeta sel.root ⟨k.val-(sel.root.content.n+2),by omega⟩

def allOffset (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+11)) : Pt :=
  (0,17*(k.val:Int),7*((k.val-(sel.root.content.n+2):Nat):Int))

def allLevelMoves (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+11)) : List StringMove :=
  (allRows sel k).map fun m =>
    (Position.translate (PassDriverSelect.pos 0 (17*(k.val:Int))
      (7*((k.val-(sel.root.content.n+2):Nat):Int))) m.1,m.2)

private theorem allData_ok (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+11)) :
    (allData sel k).OK := by
  unfold allData
  split
  · exact R5StarCbpLevel.cbpLevel_ok _
  · exact fupLevel_ok _ _

private theorem allBeta_dom (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+11)) :
    ∀ a, allBeta sel k a ∈ (allData sel k).dom := by
  unfold allBeta allData
  split
  · exact rowBeta_dom sel _
  · exact fupBeta_dom sel.root _

private theorem allCells (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+11)) :
    cells (allLevelMoves sel k) = ((allData sel k).cells (allBeta sel k)
      sel.role.word.bits.length).map (· + allOffset sel k) := by
  have ht : cells (allLevelMoves sel k) = (cells (allRows sel k)).map (· + allOffset sel k) := by
    simp only [allLevelMoves,cells,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro m _
    apply Prod.ext
    · simp [R5Lift1J.P3,allOffset,Position.translate,PassDriverSelect.pos,add_comm]
    · apply Prod.ext <;> simp [R5Lift1J.P3,allOffset,Position.translate,PassDriverSelect.pos,add_comm]
  rw [ht]
  congr 1
  by_cases h : k.val < sel.root.content.n+2
  · simp only [allRows,allData,allBeta,dif_pos h]; exact rowCells sel _
  · simp only [allRows,allData,allBeta,dif_neg h]
    rw [R5StarFupConsistent.sourceRow_cells,fup_word_length,selected_root_length]

private theorem shifted_disjoint {A B : List Pt} {v w : Pt} {dz : Int}
    (h : List.Disjoint A (B.map (· + up dz))) (hw : w = v + up dz) :
    List.Disjoint (A.map (· + v)) (B.map (· + w)) := by
  intro p hp hp'
  obtain ⟨a,ha,ea⟩ := List.mem_map.mp hp
  obtain ⟨b,hb,eb⟩ := List.mem_map.mp hp'
  apply h ha
  apply List.mem_map.mpr
  refine ⟨b,hb,?_⟩
  have ee : (b+up dz)+v = a+v := by
    calc (b+up dz)+v = b+w := by rw [hw]; abel
         _ = a+v := eb.trans ea.symm
  exact add_right_cancel ee

private theorem allPair (sel : SourceSelection cert x u)
    (k l : Fin (sel.root.content.n+11)) (hs : l.val = k.val+1) :
    List.Disjoint (cells (allLevelMoves sel k)) (cells (allLevelMoves sel l)) := by
  rw [allCells,allCells]
  by_cases hl : l.val < sel.root.content.n+2
  · have hk : k.val < sel.root.content.n+2 := by omega
    apply shifted_disjoint (dz := 0)
    · simp only [allData,allBeta,dif_pos hk,dif_pos hl]
      have dis := pair_disjoint (R5StarCbpLevel.cbp_cbp_ok (rowOdd sel ⟨k.val,hk⟩))
        (R5StarCbpLevel.cbpLevel_ok _) (R5StarCbpLevel.cbpLevel_ok _)
        (rowBeta_dom sel ⟨k.val,hk⟩)
        (by simpa only [rowOdd_next sel ⟨k.val,hk⟩ ⟨l.val,hl⟩ hs] using rowBeta_dom sel ⟨l.val,hl⟩)
        (rowCouple sel ⟨k.val,hk⟩ ⟨l.val,hl⟩ hs) sel.role.word.bits.length
      simpa only [rowOdd_next sel ⟨k.val,hk⟩ ⟨l.val,hl⟩ hs] using dis
    · apply Prod.ext
      · rfl
      · apply Prod.ext <;> simp [allOffset,up] <;> omega
  · by_cases hk : k.val < sel.root.content.n+2
    · have hk' : k.val = sel.root.content.n+1 := by omega
      have hl' : l.val = sel.root.content.n+2 := by omega
      apply shifted_disjoint (dz := 0)
      · simpa [allData,allBeta,rowOdd,rowBeta,hk',hl'] using cbp_fup_disjoint sel
      · apply Prod.ext
        · rfl
        · apply Prod.ext <;> simp [allOffset,up] <;> omega
    · let j : Fin 9 := ⟨k.val-(sel.root.content.n+2),by omega⟩
      let j' : Fin 9 := ⟨l.val-(sel.root.content.n+2),by omega⟩
      have hj : j'.val = j.val+1 := by dsimp [j,j']; omega
      apply shifted_disjoint (dz := 7)
      · simpa only [allData,allBeta,dif_neg hk,dif_neg hl] using fup_pair_disjoint sel j j' hj
      · apply Prod.ext
        · rfl
        · apply Prod.ext <;> simp [allOffset,up] <;> omega

private theorem all_levels_nodup (sel : SourceSelection cert x u) :
    ((List.finRange (sel.root.content.n+11)).flatMap fun k => cells (allLevelMoves sel k)).Nodup := by
  let ls := (List.finRange (sel.root.content.n+11)).map fun k => (k.val,cells (allLevelMoves sel k))
  have each : ∀ v ∈ ls, v.2.Nodup ∧ ∀ p ∈ v.2, InLevel v.1 p := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
    rw [allCells]
    refine ⟨(LevelData.cells_nodup (allData_ok sel k) (allBeta_dom sel k) _).map ?_,?_⟩
    · intro a b hab; exact add_right_cancel hab
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      have hL : 1 ≤ sel.role.word.bits.length := by have := sel.role.column.isLt; omega
      obtain ⟨a,ha,r,hr,rfl⟩ := LevelData.cells_box (allData_ok sel k) (allBeta_dom sel k) hL hq
      rcases hr with ⟨_,_,hylo,hyhi,_⟩
      change 17*(k.val:Int)-1 ≤ (r.2.1+0)+17*(k.val:Int) ∧
        (r.2.1+0)+17*(k.val:Int) ≤ 17*(k.val:Int)+25
      constructor <;> omega
  have chain : List.IsChain (fun v w => w.1=v.1+1 ∧ List.Disjoint v.2 w.2) ls := by
    refine List.isChain_iff_getElem.mpr fun i hi => ?_
    simp only [ls,List.length_map,List.length_finRange] at hi
    simp only [ls,List.getElem_map,List.getElem_finRange]
    exact ⟨rfl,allPair sel ⟨i,by omega⟩ ⟨i+1,hi⟩ rfl⟩
  simpa only [ls,List.flatMap_map,Function.comp_def] using (nodup_levels ls each chain).1

/-- Original SELECT/CBP/FUP full rows have distinct placed positions. -/
theorem select_cbp_fup_full_positions_nodup (sel : SourceSelection cert x u) :
    ((placed sel.role.frame ((List.finRange (sel.root.content.n+11)).flatMap
      (allLevelMoves sel))).map Prod.fst).Nodup := by
  apply R5StarLiftCopyConsistent.placed_positions_nodup
  have hc : (cells ((List.finRange (sel.root.content.n+11)).flatMap (allLevelMoves sel))).Nodup := by
    simpa only [cells,List.map_flatMap] using all_levels_nodup sel
  have hp : ((((List.finRange (sel.root.content.n+11)).flatMap (allLevelMoves sel)).map Prod.fst).map
      R5Lift1J.P3).Nodup := by simpa only [cells,List.map_map,Function.comp_def] using hc
  exact hp.of_map

/-- Actual original SELECT/CBP/FUP moves lie in the same full-row chain. -/
theorem select_cbp_fup_subset (sel : SourceSelection cert x u) :
    ∀ m ∈ (selectContinuation sel ++
      (List.finRange (sel.root.content.n+1)).flatMap (phaseMoves sel.root)) ++
      (List.finRange 9).flatMap (R5StarDeliveryMoves.fupMoves sel.root),
    m ∈ placed sel.role.frame ((List.finRange (sel.root.content.n+11)).flatMap (allLevelMoves sel)) := by
  intro m hm
  rcases List.mem_append.mp hm with hcbp | hfup
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (select_phases_subset sel m hcbp)
    obtain ⟨k,hk,hq⟩ := List.mem_flatMap.mp hq
    apply List.mem_map.mpr
    refine ⟨q,List.mem_flatMap.mpr ⟨⟨k.val,by have := k.isLt; omega⟩,List.mem_finRange _,?_⟩,rfl⟩
    have hk' : k.val < sel.root.content.n+2 := k.isLt
    have hz : k.val-(sel.root.content.n+2) = 0 := by omega
    simpa only [allLevelMoves,allRows,dif_pos hk',hz,Nat.cast_zero,mul_zero,levelMoves] using hq
  · obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp hfup
    rw [R5StarFupConsistent.fupMoves_eq] at hm
    obtain ⟨q,hq,heq⟩ := List.mem_map.mp hm
    let k : Fin (sel.root.content.n+11) := ⟨sel.root.content.n+2+j.val,by have := j.isLt; omega⟩
    have hk : ¬k.val < sel.root.content.n+2 := by dsimp [k]; omega
    have hjk : k.val-(sel.root.content.n+2) = j.val := by dsimp [k]; omega
    apply List.mem_map.mpr
    refine ⟨(Position.translate (PassDriverSelect.pos 0 (17*(k.val:Int)) (7*(j.val:Int))) q.1,q.2),
      List.mem_flatMap.mpr ⟨k,List.mem_finRange _,?_⟩,?_⟩
    · simp only [allLevelMoves,allRows,dif_neg hk,hjk]
      apply List.mem_map.mpr
      exact ⟨q,hq,rfl⟩
    · rw [← heq]
      apply Prod.ext
      · rw [fup_frame_place,sel.root_frame]
      · rfl

/-- Intrinsic consistency through all nine original FUP passes, with no FAN claim. -/
theorem select_cbp_fup_siteConsistent (sel : SourceSelection cert x u) :
    R5StarColoredOneStep.SiteConsistent ((selectContinuation sel ++
      (List.finRange (sel.root.content.n+1)).flatMap (phaseMoves sel.root)) ++
      (List.finRange 9).flatMap (R5StarDeliveryMoves.fupMoves sel.root)) := by
  intro a ha b hb heq
  exact congrArg Prod.snd (List.inj_on_of_nodup_map (select_cbp_fup_full_positions_nodup sel)
    (select_cbp_fup_subset sel a ha) (select_cbp_fup_subset sel b hb) heq)


open R5StarFanLevel

private theorem fan_word_length (root : Root) : root.fanWord.bits.length = root.word.bits.length :=
  fup_word_length root 8

private theorem fan_frame_place (root : Root) (q : Position 3) :
    root.fanFrame.place q = root.frame.place
      (Position.translate (PassDriverSelect.pos 0 (17*((root.content.n+11:Nat):Int)) 63) q) := by
  simp only [Root.fanFrame,Root.fupFirstFrame,R5StarPredSeams.frame_shift_place,ofsAt_eq]
  apply congrArg root.frame.place
  funext axis
  fin_cases axis <;> simp [Position.translate,PassDriverSelect.pos,Tile.Checker.TreeStock.pos,
    Matrix.vecHead,Matrix.vecTail] <;> omega

private theorem fan_parity (root : Root) : root.fanParity = !(root.fupParity 8) := by
  change PassDriverFupStage.parAt root.fupFirstParity 9 =
    !(PassDriverFupStage.parAt root.fupFirstParity 8)
  exact parAt_succ _ 8

private theorem fup_fan_couple (root : Root) : ∀ a,
    R5StarFupLevel.readRead (fupBeta root 8 a) (R5StarFanConsistent.fanBeta root a) = true := by
  intro a
  by_cases ha : a < root.fanWord.bits.length
  · simp only [R5StarFupLevel.readRead,fupBeta,R5StarFanConsistent.fanBeta,dif_pos ha]
    have hb : a < (root.fupWord 8).bits.length := ha
    rw [List.getD_eq_getElem _ _ hb]
    simp only [Root.fupWord,Root.fanWord,beq_self_eq_true]
  · simp only [R5StarFupLevel.readRead,fupBeta,R5StarFanConsistent.fanBeta,dif_neg ha]
    have hb : ¬a < (root.fupWord 8).bits.length := ha
    rw [List.getD_eq_default _ false (Nat.le_of_not_gt hb)]
    rfl

private theorem fup_fan_disjoint (sel : SourceSelection cert x u) (bay : Fin 3) :
    List.Disjoint ((fupLevel 8 (sel.root.fupParity 8)).cells (fupBeta sel.root 8)
      sel.role.word.bits.length)
      (((fanLevel sel.root.fanParity bay).cells (R5StarFanConsistent.fanBeta sel.root)
        sel.role.word.bits.length).map (· + up 7)) := by
  rw [fan_parity]
  exact pair_disjoint (β := fupBeta sel.root 8) (β' := R5StarFanConsistent.fanBeta sel.root)
    (fup_fan_ok _ bay) (fupLevel_ok _ _) (fanLevel_ok _ _)
    (fupBeta_dom sel.root 8)
    (by simpa only [fan_parity] using R5StarFanConsistent.fanBeta_dom sel.root bay)
    (fup_fan_couple sel.root) _

/-- The already fixed full original rows, with the actual FAN row appended once. -/
def deliveryLevelMoves (sel : SourceSelection cert x u) (bay : Fin 3)
    (k : Fin (sel.root.content.n+12)) : List StringMove :=
  if h : k.val < sel.root.content.n+11 then allLevelMoves sel ⟨k.val,h⟩
  else (R5StarFanConsistent.sourceRow sel.root bay).map fun m =>
    (Position.translate (PassDriverSelect.pos 0 (17*(k.val:Int)) 63) m.1,m.2)

private def deliveryData (sel : SourceSelection cert x u) (bay : Fin 3)
    (k : Fin (sel.root.content.n+12)) : LevelData :=
  if h : k.val < sel.root.content.n+11 then allData sel ⟨k.val,h⟩ else fanLevel sel.root.fanParity bay

private def deliveryBeta (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+12)) : Nat → Bits :=
  if h : k.val < sel.root.content.n+11 then allBeta sel ⟨k.val,h⟩ else R5StarFanConsistent.fanBeta sel.root

private def deliveryOffset (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+12)) : Pt :=
  if h : k.val < sel.root.content.n+11 then allOffset sel ⟨k.val,h⟩ else (0,17*(k.val:Int),63)

private theorem deliveryData_ok (sel : SourceSelection cert x u) (bay : Fin 3)
    (k : Fin (sel.root.content.n+12)) : (deliveryData sel bay k).OK := by
  unfold deliveryData
  split
  · exact allData_ok sel _
  · exact fanLevel_ok _ _

private theorem deliveryBeta_dom (sel : SourceSelection cert x u) (bay : Fin 3)
    (k : Fin (sel.root.content.n+12)) :
    ∀ a, deliveryBeta sel k a ∈ (deliveryData sel bay k).dom := by
  unfold deliveryBeta deliveryData
  split
  · exact allBeta_dom sel _
  · exact R5StarFanConsistent.fanBeta_dom sel.root bay

private theorem deliveryCells (sel : SourceSelection cert x u) (bay : Fin 3)
    (k : Fin (sel.root.content.n+12)) :
    cells (deliveryLevelMoves sel bay k) =
      ((deliveryData sel bay k).cells (deliveryBeta sel k) sel.role.word.bits.length).map
        (· + deliveryOffset sel k) := by
  by_cases h : k.val < sel.root.content.n+11
  · simp only [deliveryLevelMoves,deliveryData,deliveryBeta,deliveryOffset,dif_pos h]
    exact allCells sel _
  · simp only [deliveryLevelMoves,deliveryData,deliveryBeta,deliveryOffset,dif_neg h]
    have ht : cells ((R5StarFanConsistent.sourceRow sel.root bay).map fun m =>
        (Position.translate (PassDriverSelect.pos 0 (17*(k.val:Int)) 63) m.1,m.2)) =
        (cells (R5StarFanConsistent.sourceRow sel.root bay)).map (· + ((0,17*(k.val:Int),63):Pt)) := by
      simp only [cells,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro m _
      apply Prod.ext
      · simp [R5Lift1J.P3,Position.translate,PassDriverSelect.pos,add_comm]
      · apply Prod.ext <;> simp [R5Lift1J.P3,Position.translate,PassDriverSelect.pos,add_comm]
    rw [ht,R5StarFanConsistent.sourceRow_cells,fan_word_length,selected_root_length]

private theorem deliveryPair (sel : SourceSelection cert x u) (bay : Fin 3)
    (k l : Fin (sel.root.content.n+12)) (hs : l.val=k.val+1) :
    List.Disjoint (cells (deliveryLevelMoves sel bay k)) (cells (deliveryLevelMoves sel bay l)) := by
  by_cases hl : l.val < sel.root.content.n+11
  · have hk : k.val < sel.root.content.n+11 := by omega
    simp only [deliveryLevelMoves,dif_pos hk,dif_pos hl]
    exact allPair sel _ _ hs
  · have hk : k.val < sel.root.content.n+11 := by have := l.isLt; omega
    have hk' : k.val = sel.root.content.n+10 := by have := l.isLt; omega
    have hl' : l.val = sel.root.content.n+11 := by have := l.isLt; omega
    rw [deliveryCells,deliveryCells]
    apply shifted_disjoint (dz := 7)
    · simpa [deliveryData,deliveryBeta,allData,allBeta,hk',hl'] using fup_fan_disjoint sel bay
    · apply Prod.ext
      · simp [deliveryOffset,hk,hl,allOffset,up]
      · apply Prod.ext <;> simp [deliveryOffset,hk,hl,allOffset,up] <;> omega

private theorem delivery_levels_nodup (sel : SourceSelection cert x u) (bay : Fin 3) :
    ((List.finRange (sel.root.content.n+12)).flatMap fun k => cells (deliveryLevelMoves sel bay k)).Nodup := by
  let ls := (List.finRange (sel.root.content.n+12)).map fun k => (k.val,cells (deliveryLevelMoves sel bay k))
  have each : ∀ v ∈ ls, v.2.Nodup ∧ ∀ p ∈ v.2, InLevel v.1 p := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
    rw [deliveryCells]
    refine ⟨(LevelData.cells_nodup (deliveryData_ok sel bay k) (deliveryBeta_dom sel bay k) _).map ?_,?_⟩
    · intro a b hab; exact add_right_cancel hab
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      have hL : 1 ≤ sel.role.word.bits.length := by have := sel.role.column.isLt; omega
      obtain ⟨a,ha,r,hr,rfl⟩ := LevelData.cells_box (deliveryData_ok sel bay k)
        (deliveryBeta_dom sel bay k) hL hq
      rcases hr with ⟨_,_,hylo,hyhi,_⟩
      by_cases hh : k.val < sel.root.content.n+11
      · simp only [InLevel,deliveryOffset,dif_pos hh,allOffset,X]
        dsimp
        omega
      · simp only [InLevel,deliveryOffset,dif_neg hh,X]
        dsimp
        omega
  have chain : List.IsChain (fun v w => w.1=v.1+1 ∧ List.Disjoint v.2 w.2) ls := by
    refine List.isChain_iff_getElem.mpr fun i hi => ?_
    simp only [ls,List.length_map,List.length_finRange] at hi
    simp only [ls,List.getElem_map,List.getElem_finRange]
    exact ⟨rfl,deliveryPair sel bay ⟨i,by omega⟩ ⟨i+1,hi⟩ rfl⟩
  simpa only [ls,List.flatMap_map,Function.comp_def] using (nodup_levels ls each chain).1

/-- The original full SELECT and dispatch row chain toward a bay has distinct positions. -/
theorem delivery_full_positions_nodup (sel : SourceSelection cert x u) (bay : Fin 3) :
    ((placed sel.role.frame ((List.finRange (sel.root.content.n+12)).flatMap
      (deliveryLevelMoves sel bay))).map Prod.fst).Nodup := by
  apply R5StarLiftCopyConsistent.placed_positions_nodup
  have hc : (cells ((List.finRange (sel.root.content.n+12)).flatMap (deliveryLevelMoves sel bay))).Nodup := by
    simpa only [cells,List.map_flatMap] using delivery_levels_nodup sel bay
  have hp : ((((List.finRange (sel.root.content.n+12)).flatMap (deliveryLevelMoves sel bay)).map Prod.fst).map
      R5Lift1J.P3).Nodup := by simpa only [cells,List.map_map,Function.comp_def] using hc
  exact hp.of_map

/-- Every move of the actual original delivery belongs to that unchanged full-tile chain. -/
theorem delivery_subset (sel : SourceSelection cert x u) (bay : Fin 3) :
    ∀ m ∈ delivery sel bay,
    m ∈ placed sel.role.frame ((List.finRange (sel.root.content.n+12)).flatMap (deliveryLevelMoves sel bay)) := by
  intro m hm
  have hm' : m ∈ (selectContinuation sel ++
      (List.finRange (sel.root.content.n+1)).flatMap (phaseMoves sel.root)) ++
      (List.finRange 9).flatMap (R5StarDeliveryMoves.fupMoves sel.root) ∨
      m ∈ R5StarDeliveryMoves.fanMoves sel.root bay := by
    simpa only [delivery,trunkMoves,List.mem_append,or_assoc] using hm
  rcases hm' with hbefore | hfan
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (select_cbp_fup_subset sel m hbefore)
    obtain ⟨k,hk,hq⟩ := List.mem_flatMap.mp hq
    apply List.mem_map.mpr
    refine ⟨q,List.mem_flatMap.mpr ⟨⟨k.val,by have := k.isLt; omega⟩,List.mem_finRange _,?_⟩,rfl⟩
    simpa only [deliveryLevelMoves,dif_pos k.isLt] using hq
  · rw [R5StarFanConsistent.fanMoves_eq] at hfan
    obtain ⟨q,hq,heq⟩ := List.mem_map.mp hfan
    let k : Fin (sel.root.content.n+12) := ⟨sel.root.content.n+11,by omega⟩
    have hk : ¬k.val < sel.root.content.n+11 := by dsimp [k]; omega
    apply List.mem_map.mpr
    refine ⟨(Position.translate (PassDriverSelect.pos 0 (17*(k.val:Int)) 63) q.1,q.2),
      List.mem_flatMap.mpr ⟨k,List.mem_finRange _,?_⟩,?_⟩
    · simp only [deliveryLevelMoves,dif_neg hk]
      apply List.mem_map.mpr
      exact ⟨q,hq,rfl⟩
    · rw [← heq]
      apply Prod.ext
      · rw [fan_frame_place,sel.root_frame]
      · rfl

/-- Intrinsic full-tile consistency of the entire original SELECT/dispatch delivery. -/
theorem delivery_siteConsistent (sel : SourceSelection cert x u) (bay : Fin 3) :
    R5StarColoredOneStep.SiteConsistent (delivery sel bay) := by
  intro a ha b hb heq
  exact congrArg Prod.snd (List.inj_on_of_nodup_map (delivery_full_positions_nodup sel bay)
    (delivery_subset sel bay a ha) (delivery_subset sel bay b hb) heq)

end
#check @phaseRows
#print axioms phaseRows
#check @phaseBeta
#print axioms phaseBeta
#check @phaseMoves_eq
#print axioms phaseMoves_eq
#check @phaseRow_cells
#print axioms phaseRow_cells
#check @phaseMoves_positions_nodup
#print axioms phaseMoves_positions_nodup
#check @phaseMoves_siteConsistent
#print axioms phaseMoves_siteConsistent
#check @phaseRows_b
#print axioms phaseRows_b
#check @phaseRows_bp
#print axioms phaseRows_bp
#check @phase_word_length_next
#print axioms phase_word_length_next
#check @phaseRows_bp_next
#print axioms phaseRows_bp_next
#check @phaseBeta_column
#print axioms phaseBeta_column
#check @phase_word_length
#print axioms phase_word_length
#check @rowMoves
#print axioms rowMoves
#check @rowOdd
#print axioms rowOdd
#check @rowBeta
#print axioms rowBeta
#check @levelMoves
#print axioms levelMoves
#check @select_phases_full_positions_nodup
#print axioms select_phases_full_positions_nodup
#check @select_phases_subset
#print axioms select_phases_subset
#check @select_phases_siteConsistent
#print axioms select_phases_siteConsistent
#check @cbp_fup_couple
#print axioms cbp_fup_couple
#check @fup_word_length
#print axioms fup_word_length
#check @fup_frame_place
#print axioms fup_frame_place
#check @allRows
#print axioms allRows
#check @allData
#print axioms allData
#check @allBeta
#print axioms allBeta
#check @allOffset
#print axioms allOffset
#check @allLevelMoves
#print axioms allLevelMoves
#check @select_cbp_fup_full_positions_nodup
#print axioms select_cbp_fup_full_positions_nodup
#check @select_cbp_fup_subset
#print axioms select_cbp_fup_subset
#check @select_cbp_fup_siteConsistent
#print axioms select_cbp_fup_siteConsistent
#check @deliveryLevelMoves
#print axioms deliveryLevelMoves
#check @delivery_full_positions_nodup
#print axioms delivery_full_positions_nodup
#check @delivery_subset
#print axioms delivery_subset
#check @delivery_siteConsistent
#print axioms delivery_siteConsistent
end Tile.Section4.Round3.R5StarTrunkConsistent
