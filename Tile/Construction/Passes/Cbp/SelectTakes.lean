/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Cbp.InstalledClosure
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData

@[expose] public section


/-! C5 existence on the installed CBP arrays: each of the four semantic TAKE
pairs is an actual named edge reachable from H.sel, on every side and both
parities. The witness inputs are the actual SELECT word prefix of the
residue module's taken body (header bit, digits, separators, the fifteen
counter fields), followed either by a LIVE segment directly (first-record bit
clear) or by its two records and LIVE segment (first-record bit set), and
then the first four bits of a flag. The prefixes are placed at their codes by
the certified SELECT symbol theorem (`Data.table_bodyF`); only the flag bits
and the four literal TAKE rows are point rows. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Cbp.SelectTakes
open Tile.Construction.Select.Select
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Passes.Out.OutgoingSource (cbpData)
open Tile.Construction.Platform.StaticContracts
open Tile.Construction.Passes.Cbp.Residue
open Tile.Construction.Passes.Cbp.InstalledClosure
open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- Header bit and a symbol prefix, read with the plain act. -/
def headPairs (pre : List Sym) : List (Bool × Bool) :=
  (true,false) :: actBitsF (fun _ => Act.skip) Data.q0 pre

/-- Counter prefix and a LIVE segment, with no record read yet. -/
def preClear : List Sym := takenBody.take 33 ++ [Sym.SEG true]

/-- Counter prefix, the two records and the LIVE segment. -/
def preSet : List Sym := takenBody.take 36

def clearState : SState := ⟨Data.q0.b0,true,true,0,Data.q0.taken⟩
def setState : SState := ⟨true,true,true,0,Data.q0.taken⟩

theorem phRun_left : ∀ (p : Ph) (u v : List Sym), PhRun p (u ++ v) → PhRun p u
  | _, [], _, _ => trivial
  | p, s :: u, v, h => ⟨h.1,phRun_left _ u v h.2⟩

theorem preSet_grammar : PhRun ph0 preSet := by
  have h := taken_grammar.1
  rw [← List.take_append_drop 36 takenBody] at h
  exact phRun_left _ _ _ h

theorem preClear_grammar : PhRun ph0 preClear := by
  have h := taken_grammar.1
  rw [← List.take_append_drop 33 takenBody] at h
  have hf : (takenBody.take 33).foldl phStep ph0 = (3,0,false) := by decide
  refine phRun_append ph0 _ _ (phRun_left _ _ _ h) ?_
  rw [hf]
  exact ⟨by decide,trivial⟩

theorem preClear_alphabet : ∀ s ∈ preClear, s ∈ selAlphabetF := by decide
theorem preSet_alphabet : ∀ s ∈ preSet, s ∈ selAlphabetF := by decide

theorem preClear_source :
    ∃ out, scanO (selectStep (fun _ => Act.skip)) Data.q0 preClear = some (out,clearState) :=
  ⟨_,rfl⟩

theorem preSet_source :
    ∃ out, scanO (selectStep (fun _ => Act.skip)) Data.q0 preSet = some (out,setState) :=
  ⟨_,rfl⟩

theorem preClear_code (side : Fin 4) (odd : Bool) :
    lookupCode (parityTable side odd).selCode (preClear.foldl phStep ph0,sig clearState) =
      some 2774 := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem preSet_code (side : Fin 4) (odd : Bool) :
    lookupCode (parityTable side odd).selCode (preSet.foldl phStep ph0,sig setState) =
      some 1817 := by
  fin_cases side <;> cases odd <;> decide +kernel

/-- The certified SELECT symbol theorem places a prefix at its code. -/
theorem prefix_scan (side : Fin 4) (odd : Bool) (pre : List Sym) (qf : SState) (code : Nat)
    (alphabet : ∀ s ∈ pre, s ∈ selAlphabetF) (grammar : PhRun ph0 pre)
    (source : ∃ out, scanO (selectStep (fun _ => Act.skip)) Data.q0 pre = some (out,qf))
    (hcode : lookupCode (parityTable side odd).selCode (pre.foldl phStep ph0,sig qf) = some code) :
    ((parityTable side odd).base.data.tableScan 3 (headPairs pre)).1 = code := by
  let T := parityTable side odd
  obtain ⟨out,hsource⟩ := source
  obtain ⟨start,hstart,hheader,_⟩ := T.selHeaderRun (actBitsF (fun _ => Act.skip) Data.q0 pre)
  obtain ⟨finish,hfinish,hscan⟩ := Data.table_bodyF T.sel_scan
    (fun _ => Act.skip) pre ph0 Data.q0 start out qf alphabet grammar hstart hsource
  have heq : finish = code := Option.some.inj (hfinish.symm.trans hcode)
  subst finish
  have hst : T.selStart = 3 := parityTable_start side odd
  rw [hst,hscan] at hheader
  simpa only [headPairs] using congrArg Prod.fst hheader

/-- The scanned prefix as an unrestricted installed path from H.sel. -/
theorem prefix_path (side : Fin 4) (odd : Bool) (pairs : List (Bool × Bool)) (state : Nat)
    (scan : ((parityTable side odd).base.data.tableScan 3 pairs).1 = state) :
    ∃ output, InstalledCbp.Path side odd 3 (pairs.map Prod.fst) output state := by
  have hp := parity_scan_path side odd pairs
  rw [scan] at hp
  exact ⟨_,hp⟩

/-! Point rows of the four flag prefixes and TAKE rows, on both parities. -/

theorem row_a0 (side : Fin 4) (odd : Bool) : (cbpData side odd).opts 2774 true = [(true,465)] := by
  fin_cases side <;> cases odd <;> decide +kernel
theorem row_a1 (side : Fin 4) (odd : Bool) : (cbpData side odd).opts 465 true = [(true,604)] := by
  fin_cases side <;> cases odd <;> decide +kernel
theorem row_a2 (side : Fin 4) (odd : Bool) : (cbpData side odd).opts 604 false =
    [(false,1515)] := by
  fin_cases side <;> cases odd <;> decide +kernel
theorem row_a3 (side : Fin 4) (odd : Bool) : (cbpData side odd).opts 1515 false = [(true,4)] := by
  fin_cases side <;> cases odd <;> decide +kernel
theorem row_a2' (side : Fin 4) (odd : Bool) : (cbpData side odd).opts 604 true = [(true,1614)] := by
  fin_cases side <;> cases odd <;> decide +kernel
theorem row_a3' (side : Fin 4) (odd : Bool) : (cbpData side odd).opts 1614 false =
    [(true,745)] := by
  fin_cases side <;> cases odd <;> decide +kernel
theorem row_b0 (side : Fin 4) (odd : Bool) : (cbpData side odd).opts 1817 true = [(true,225)] := by
  fin_cases side <;> cases odd <;> decide +kernel
theorem row_b1 (side : Fin 4) (odd : Bool) : (cbpData side odd).opts 225 true = [(true,406)] := by
  fin_cases side <;> cases odd <;> decide +kernel
theorem row_b2 (side : Fin 4) (odd : Bool) : (cbpData side odd).opts 406 false =
    [(false,2561)] := by
  fin_cases side <;> cases odd <;> decide +kernel
theorem row_b3 (side : Fin 4) (odd : Bool) : (cbpData side odd).opts 2561 false = [(true,5)] := by
  fin_cases side <;> cases odd <;> decide +kernel
theorem row_b2' (side : Fin 4) (odd : Bool) : (cbpData side odd).opts 406 true = [(true,1779)] := by
  fin_cases side <;> cases odd <;> decide +kernel
theorem row_b3' (side : Fin 4) (odd : Bool) : (cbpData side odd).opts 1779 false =
    [(true,1513)] := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem row_take0 (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 4 false = [(false,1737),(true,1430)] := by
  fin_cases side <;> cases odd <;> decide +kernel
theorem row_take1 (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 5 false = [(false,2312),(true,58)] := by
  fin_cases side <;> cases odd <;> decide +kernel
theorem row_take1666 (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 745 false = [(true,1430)] := by
  fin_cases side <;> cases odd <;> decide +kernel
theorem row_take2357 (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 1513 false = [(true,58)] := by
  fin_cases side <;> cases odd <;> decide +kernel

/-- Four actual option edges after a coded state. -/
theorem four_path {side : Fin 4} {odd : Bool} {s0 s1 s2 s3 s4 : Nat}
    {r0 r1 r2 r3 w0 w1 w2 w3 : Bool}
    (e0 : (cbpData side odd).opts s0 r0 = [(w0,s1)]) (e1 : (cbpData side odd).opts s1 r1 =
        [(w1,s2)])
    (e2 : (cbpData side odd).opts s2 r2 = [(w2,s3)]) (e3 : (cbpData side odd).opts s3 r3 =
        [(w3,s4)]) :
    InstalledCbp.Path side odd s0 [r0,r1,r2,r3] [w0,w1,w2,w3] s4 :=
  .cons (next := s1) (by simp only [InstalledCbp.Edge,e0,List.mem_singleton])
    (.cons (next := s2) (by simp only [InstalledCbp.Edge,e1,List.mem_singleton])
      (.cons (next := s3) (by simp only [InstalledCbp.Edge,e2,List.mem_singleton])
        (.cons (next := s4) (by simp only [InstalledCbp.Edge,e3,List.mem_singleton]) (.nil s4))))

theorem reach_join (side : Fin 4) (odd : Bool) (pre : List Sym) (code state : Nat)
    (scan : ((parityTable side odd).base.data.tableScan 3 (headPairs pre)).1 = code)
    (input output : List Bool) (tail : InstalledCbp.Path side odd code input output state) :
    InstalledCbp.Reach side odd .select state := by
  obtain ⟨output0,hp⟩ := prefix_path side odd (headPairs pre) code scan
  exact ⟨_,_,path_append hp tail⟩

theorem reach_q0 (side : Fin 4) (odd : Bool) : InstalledCbp.Reach side odd .select 4 :=
  reach_join side odd preClear 2774 4
    (prefix_scan side odd preClear clearState 2774 preClear_alphabet preClear_grammar
      preClear_source (preClear_code side odd)) _ _
    (four_path (row_a0 side odd) (row_a1 side odd) (row_a2 side odd) (row_a3 side odd))

theorem reach_q1666 (side : Fin 4) (odd : Bool) : InstalledCbp.Reach side odd .select 745 :=
  reach_join side odd preClear 2774 745
    (prefix_scan side odd preClear clearState 2774 preClear_alphabet preClear_grammar
      preClear_source (preClear_code side odd)) _ _
    (four_path (row_a0 side odd) (row_a1 side odd) (row_a2' side odd) (row_a3' side odd))

theorem reach_q1 (side : Fin 4) (odd : Bool) : InstalledCbp.Reach side odd .select 5 :=
  reach_join side odd preSet 1817 5
    (prefix_scan side odd preSet setState 1817 preSet_alphabet preSet_grammar
      preSet_source (preSet_code side odd)) _ _
    (four_path (row_b0 side odd) (row_b1 side odd) (row_b2 side odd) (row_b3 side odd))

theorem reach_q2357 (side : Fin 4) (odd : Bool) : InstalledCbp.Reach side odd .select 1513 :=
  reach_join side odd preSet 1817 1513
    (prefix_scan side odd preSet setState 1817 preSet_alphabet preSet_grammar
      preSet_source (preSet_code side odd)) _ _
    (four_path (row_b0 side odd) (row_b1 side odd) (row_b2' side odd) (row_b3' side odd))

/-- A reachable actual named TAKE row. -/
theorem reachableTake_of (side : Fin 4) (odd : Bool) (state next : Nat)
    (source target : InstalledCbp.Name) (semantic : Tile.Construction.Take.Prime.SemTake source
        target)
    (reach : InstalledCbp.Reach side odd .select state)
    (row : (true,next) ∈ (cbpData side odd).opts state false)
    (hs : InstalledCbp.name state = some source) (ht : InstalledCbp.name next = some target) :
    InstalledCbp.ReachableTake side odd .select source target :=
  ⟨state,next,false,true,reach,row,
    (Tile.Construction.Select.PrefixEffect.namedTakeB_spec state next
        false true source target hs ht).mpr
      ⟨rfl,rfl,semantic⟩,hs,ht⟩

/-- **C5 existence**: all four semantic pairs, every side and parity. -/
theorem selectTakesReachable : SelectTakesReachable := by
  intro side odd source target semantic
  rcases id semantic with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact reachableTake_of side odd 4 1430 _ _ semantic
      (reach_q0 side odd) (by rw [row_take0]; simp)
      Tile.Construction.Passes.Cbp.Headers.name_q0 Tile.Construction.Passes.Cbp.Headers.name_q2282
  · exact reachableTake_of side odd 5 58 _ _ semantic
      (reach_q1 side odd) (by rw [row_take1]; simp)
      Tile.Construction.Passes.Cbp.Headers.name_q1 Tile.Construction.Passes.Cbp.Headers.name_q1046
  · exact reachableTake_of side odd 745 1430 _ _ semantic
      (reach_q1666 side odd) (by rw [row_take1666]; simp)
      Tile.Construction.Passes.Cbp.Headers.name_q1666
          Tile.Construction.Passes.Cbp.Headers.name_q2282
  · exact reachableTake_of side odd 1513 58 _ _ semantic
      (reach_q2357 side odd) (by rw [row_take2357]; simp)
      Tile.Construction.Passes.Cbp.Headers.name_q2357
          Tile.Construction.Passes.Cbp.Headers.name_q1046

end Tile.Construction.Passes.Cbp.SelectTakes

#print axioms Tile.Construction.Passes.Cbp.SelectTakes.reach_q0
#print axioms Tile.Construction.Passes.Cbp.SelectTakes.reach_q1666
#print axioms Tile.Construction.Passes.Cbp.SelectTakes.reach_q1
#print axioms Tile.Construction.Passes.Cbp.SelectTakes.reach_q2357
#print axioms Tile.Construction.Passes.Cbp.SelectTakes.reachableTake_of
#print axioms Tile.Construction.Passes.Cbp.SelectTakes.selectTakesReachable
#check @Tile.Construction.Passes.Cbp.SelectTakes.selectTakesReachable
