/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Cbp.Headers
public import Tile.Construction.Select.BF0oSelect
public import Tile.Construction.Select.BF1oSelect
public import Tile.Construction.Select.BF2oSelect
public import Tile.Construction.Select.BF3oSelect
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


/-! C5 and C6 directly on the installed CBP option arrays, without the raw
compiler layer or its quotient. The consequences that follow from the
existing certified SELECT scans and point rows are proved here for both
parities. The two remaining whole-graph closure statements are named as
installed-table propositions:

* `NonSelectTakeFree`: no named TAKE edge is reachable from H.al/H.pa/H.out;
* `ResiduePostAbsorbed`: the E post-image of the residue-one set of H.sel
  lies in the three named E states.

`SelectTakesReachable` (each semantic pair reachable from H.sel) is the
existence half of C5. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Cbp.InstalledClosure
open Tile.Construction.Select.Select
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Encoding.SelectionAutomaton (Act)
open Tile.Construction.Passes.Out.OutgoingSource (cbpData)
open Tile.Construction.Platform.StaticContracts
open Tile.Construction.Passes.Cbp.Residue

/-- C5 exclusion on the installed arrays: an actual named TAKE edge reachable
from an installed header forces that header to be H.sel. -/
def NonSelectTakeFree : Prop :=
  ∀ (side : Fin 4) (odd : Bool) (header : InstalledCbp.Header) (state next : Nat)
    (read written : Bool),
    InstalledCbp.Reach side odd header state → InstalledCbp.Edge side odd state read written next →
    Tile.Construction.Select.PrefixEffect.namedTakeB state read written
        next = true → header = .select

/-- C5 existence on the installed arrays: each semantic pair occurs at an
actual named edge reachable from H.sel. -/
def SelectTakesReachable : Prop :=
  ∀ (side : Fin 4) (odd : Bool) (source target : InstalledCbp.Name),
    Tile.Construction.Take.Prime.SemTake source target →
        InstalledCbp.ReachableTake side odd .select source target

/-- C6 inclusion on the installed arrays: every actual E post of the
residue-one set of H.sel is a named E state. -/
def ResiduePostAbsorbed : Prop :=
  ∀ (side : Fin 4) (odd : Bool) (finish : Nat), EPost side odd finish → InstalledCbp.EState finish

/-- C5 from the installed closure statements. The SemTake conclusion is the
existing named-edge specification; no raw state is used. -/
theorem headerClosures_of (exclusion : NonSelectTakeFree) (existence : SelectTakesReachable) :
    InstalledCbp.HeaderClosures := by
  intro side odd header source target
  constructor
  · rintro ⟨state,next,read,written,reach,edge,named,hs,ht⟩
    exact ⟨exclusion side odd header state next read written reach edge named,
      ((Tile.Construction.Select.PrefixEffect.namedTakeB_spec state next
          read written source target hs ht).mp
        named).2.2⟩
  · rintro ⟨rfl,semantic⟩
    exact existence side odd source target semantic

/-! ## Certified SELECT scans on either parity -/

/-- The existing SELECT certificate at each odd installed table. -/
def oddTable : Fin 4 → BFSelectTable
  | 0 => BF0o.selTable
  | 1 => BF1o.selTable
  | 2 => BF2o.selTable
  | 3 => BF3o.selTable

/-- The certificate of a parity. -/
def parityTable (side : Fin 4) : Bool → BFSelectTable
  | false => evenTable side
  | true => oddTable side

/-- The odd elbow keeps the certified data's option and key arrays. -/
theorem parityTable_opts (side : Fin 4) (odd : Bool) :
    (parityTable side odd).base.data.opts = (cbpData side odd).opts := by
  cases odd
  · exact congrArg Data.opts (evenTable_data side)
  · funext s b
    fin_cases side <;> rfl

theorem parityTable_keyOf (side : Fin 4) (odd : Bool) :
    (parityTable side odd).base.data.keyOf = (cbpData side odd).keyOf := by
  cases odd
  · exact congrArg Data.keyOf (evenTable_data side)
  · funext s
    fin_cases side <;> rfl

theorem parityTable_n (side : Fin 4) (odd : Bool) :
    (parityTable side odd).base.data.n = 2904 := by
  fin_cases side <;> cases odd <;> rfl

theorem parityTable_start (side : Fin 4) (odd : Bool) :
    (parityTable side odd).selStart = 3 := by
  fin_cases side <;> cases odd <;> rfl

theorem parityTable_untaken (side : Fin 4) (odd : Bool) :
    lookupCode (parityTable side odd).selCode (phFin,sig untaken) = some 1173 := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem parityTable_taken (side : Fin 4) (odd : Bool) :
    lookupCode (parityTable side odd).selCode (phFin,sig takenState) = some 2573 := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem parityTable_keyALIGN (side : Fin 4) (odd : Bool) :
    (parityTable side odd).base.keyALIGN = 0 := by
  fin_cases side <;> cases odd <;> rfl

/-- A deterministic certified scan is an unrestricted installed path. -/
theorem scan_path' (side : Fin 4) (odd : Bool) (D : Data) (hWF : D.WF)
    (hopts : D.opts = (cbpData side odd).opts) :
    ∀ (pairs : List (Bool × Bool)) (s : Nat), s < D.n →
      InstalledCbp.Path side odd s (pairs.map Prod.fst) (D.tableScan s pairs).2
        (D.tableScan s pairs).1 := by
  intro pairs
  induction pairs with
  | nil => intro s _; exact InstalledCbp.Path.nil s
  | cons pair pairs ih =>
    intro s hs
    have edge : InstalledCbp.Edge side odd s pair.1 (D.pick s pair.1 pair.2).1
        (D.pick s pair.1 pair.2).2 := by
      unfold InstalledCbp.Edge
      rw [← hopts]
      exact hWF.pick_mem s hs pair.1 pair.2
    exact InstalledCbp.Path.cons edge (ih _ (hWF.pick_lt s hs pair.1 pair.2))

theorem parity_scan_path (side : Fin 4) (odd : Bool) (pairs : List (Bool × Bool)) :
    InstalledCbp.Path side odd 3 (pairs.map Prod.fst)
      ((parityTable side odd).base.data.tableScan 3 pairs).2
      ((parityTable side odd).base.data.tableScan 3 pairs).1 := by
  have hs := (parityTable side odd).sel_start
  rw [parityTable_start] at hs
  exact scan_path' side odd _ (parityTable side odd).base.wf (parityTable_opts side odd) pairs 3 hs

/-- The untaken minimal SELECT body reaches 1173 on either parity. -/
theorem minimal_scan' (side : Fin 4) (odd : Bool) :
    ∃ output, (parityTable side odd).base.data.tableScan 3 minimalPairs = (1173,output) := by
  let T := parityTable side odd
  obtain ⟨start,hstart,hheader,_⟩ :=
    T.selHeaderRun (actBitsF (fun _ => Act.skip) Data.q0 minimalBody)
  obtain ⟨finish,hfinish,hscan⟩ := Data.table_bodyF T.sel_scan
    (fun _ => Act.skip) minimalBody ph0 Data.q0 start minimalOutput untaken
    minimal_alphabet minimal_grammar.1 hstart minimal_source
  rw [minimal_grammar.2] at hfinish
  have heq : finish = 1173 := Option.some.inj
    (hfinish.symm.trans (parityTable_untaken side odd))
  subst finish
  rw [hscan] at hheader
  refine ⟨true :: minimalOutput.flatMap encF,?_⟩
  have hst : T.selStart = 3 := parityTable_start side odd
  simpa only [hst,minimalPairs] using hheader

theorem minimal_A1' (side : Fin 4) (odd : Bool) : InstalledCbp.A1 side odd 1173 := by
  obtain ⟨output,hscan⟩ := minimal_scan' side odd
  have hp := parity_scan_path side odd minimalPairs
  rw [hscan] at hp
  exact ⟨minimalPairs.map Prod.fst,output,hp,minimal_residue⟩

/-- The single-flag taken SELECT body reaches 2573 on either parity. -/
theorem taken_scan' (side : Fin 4) (odd : Bool) :
    ∃ output, (parityTable side odd).base.data.tableScan 3 takenPairs = (2573,output) := by
  let T := parityTable side odd
  obtain ⟨start,hstart,hheader,_⟩ := T.selHeaderRun
    (actBitsF (fun _ => Act.take) Data.q0 takenBody)
  obtain ⟨finish,hfinish,hscan⟩ := Data.table_bodyF T.sel_scan
    (fun _ => Act.take) takenBody ph0 Data.q0 start takenOutput takenState
    taken_alphabet taken_grammar.1 hstart taken_source
  rw [taken_grammar.2] at hfinish
  have heq : finish = 2573 := Option.some.inj
    (hfinish.symm.trans (parityTable_taken side odd))
  subst finish
  rw [hscan] at hheader
  refine ⟨true :: takenOutput.flatMap encF,?_⟩
  have hst : T.selStart = 3 := parityTable_start side odd
  simpa only [hst,takenPairs] using hheader

theorem taken_A1' (side : Fin 4) (odd : Bool) : InstalledCbp.A1 side odd 2573 := by
  obtain ⟨output,hscan⟩ := taken_scan' side odd
  have hp := parity_scan_path side odd takenPairs
  rw [hscan] at hp
  exact ⟨takenPairs.map Prod.fst,output,hp,taken_residue⟩

/-- The certified SELECT end theorem gives ALIGN after the taken body. -/
theorem taken_end_path' (live : InstalledCbp.LiveKeyTables) (side : Fin 4) (odd : Bool) :
    ∃ output, InstalledCbp.Path side odd 2573 InstalledCbp.endBits output 2852 := by
  let T := parityTable side odd
  let pairs := (encF Sym.E).map fun read => (read,false)
  have hc := parityTable_taken side odd
  obtain ⟨_,key,_⟩ := Data.selFromCode T.sel_scan T.sel_end (fun _ => Act.skip)
    phFin takenState 2573 hc [] (by simp) trivial rfl [Sym.E] takenState rfl
  have hkey : T.base.data.keyOf (T.base.data.tableScan 2573 pairs).1 = T.base.keyALIGN := by
    rw [Data.tableScan_fst]
    exact key rfl
  have hlt : 2573 < T.base.data.n := by rw [parityTable_n]; decide
  have bound : (T.base.data.tableScan 2573 pairs).1 < T.base.data.n :=
    scan_bound T.base.data T.base.wf pairs 2573 hlt
  have finish : (T.base.data.tableScan 2573 pairs).1 = 2852 := by
    have hk : (cbpData side odd).keyOf (T.base.data.tableScan 2573 pairs).1 = 0 := by
      rw [← parityTable_keyOf side odd]
      exact hkey.trans (parityTable_keyALIGN side odd)
    have hb : (T.base.data.tableScan 2573 pairs).1 < (cbpData side odd).n := by
      rw [(live side odd).1,← parityTable_n side odd]
      exact bound
    exact ((live side odd).2.2.2.2.1 _ hb .align).mp hk
  have hp := scan_path' side odd T.base.data T.base.wf (parityTable_opts side odd)
    pairs 2573 hlt
  rw [finish] at hp
  have input_eq : pairs.map Prod.fst = InstalledCbp.endBits := by rfl
  rw [input_eq] at hp
  exact ⟨_,hp⟩

/-! ## Point rows on either parity -/

theorem row_header_bad (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 3 false = [(false,2563)] := by
  fin_cases side <;> cases odd <;> rfl

theorem row_end0 (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 1173 false = [(false,2546)] := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem row_end1 (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 2546 false = [(false,1135)] := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem row_end2 (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 1135 true = [(true,1223)] := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem row_end3 (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 1223 false = [(false,1916)] := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem row_end4 (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 1916 false = [(false,812)] := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem row_end5 (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 812 false = [(false,2370)] := by
  fin_cases side <;> cases odd <;> decide +kernel

/-- The three named E states copy each bit and keep their state. -/
theorem row_copy (side : Fin 4) (odd : Bool) (state : Nat)
    (named : state = 2370 ∨ state = 2563 ∨ state = 2852) (read : Bool) :
    (cbpData side odd).opts state read = [(read,state)] := by
  rcases named with rfl | rfl | rfl <;> revert side odd read <;> decide +kernel

theorem end_path' (side : Fin 4) (odd : Bool) :
    InstalledCbp.Path side odd 1173 InstalledCbp.endBits InstalledCbp.endBits 2370 := by
  refine InstalledCbp.Path.cons (next := 2546)
    (by simp only [InstalledCbp.Edge,row_end0,List.mem_singleton]) ?_
  refine InstalledCbp.Path.cons (next := 1135)
    (by simp only [InstalledCbp.Edge,row_end1,List.mem_singleton]) ?_
  refine InstalledCbp.Path.cons (next := 1223)
    (by simp only [InstalledCbp.Edge,row_end2,List.mem_singleton]) ?_
  refine InstalledCbp.Path.cons (next := 1916)
    (by simp only [InstalledCbp.Edge,row_end3,List.mem_singleton]) ?_
  refine InstalledCbp.Path.cons (next := 812)
    (by simp only [InstalledCbp.Edge,row_end4,List.mem_singleton]) ?_
  refine InstalledCbp.Path.cons (next := 2370)
    (by simp only [InstalledCbp.Edge,row_end5,List.mem_singleton]) ?_
  exact InstalledCbp.Path.nil _

/-- BAD, HALT and ALIGN all occur in the installed E post-image, on both
parities, by actual certified SELECT paths and point rows. -/
theorem eState_post (live : InstalledCbp.LiveKeyTables) (side : Fin 4) (odd : Bool)
    (finish : Nat) (named : InstalledCbp.EState finish) : EPost side odd finish := by
  rcases (eState_iff live finish).mp named with rfl | rfl | rfl
  · exact ⟨1173,InstalledCbp.endBits,minimal_A1' side odd,end_path' side odd⟩
  · have before : InstalledCbp.A1 side odd 2563 :=
      ⟨[false],[false],.cons (by simp only [InstalledCbp.Edge,InstalledCbp.Header.index,
        row_header_bad,List.mem_singleton]) (.nil 2563),by simp⟩
    exact ⟨2563,InstalledCbp.endBits,before,
      copy_path 2563 (row_copy side odd 2563 (Or.inr (Or.inl rfl))) InstalledCbp.endBits⟩
  · obtain ⟨output,ending⟩ := taken_end_path' live side odd
    exact ⟨2573,output,taken_A1' side odd,ending⟩

/-- C6 from the installed inclusion statement and C4's key table. -/
theorem residueAbsorption_of (inclusion : ResiduePostAbsorbed)
    (live : InstalledCbp.LiveKeyTables) : InstalledCbp.ResidueAbsorption := by
  intro side odd
  refine ⟨fun finish => ⟨inclusion side odd finish,eState_post live side odd finish⟩,?_,?_⟩
  · intro state _ named read
    exact row_copy side odd state ((eState_iff live state).mp named) read
  · intro source target named
    rcases named with rfl | rfl | rfl <;> simp [Tile.Construction.Take.Prime.SemTake]

end Tile.Construction.Passes.Cbp.InstalledClosure

#print axioms Tile.Construction.Passes.Cbp.InstalledClosure.headerClosures_of
#print axioms Tile.Construction.Passes.Cbp.InstalledClosure.parityTable_opts
#print axioms Tile.Construction.Passes.Cbp.InstalledClosure.scan_path'
#print axioms Tile.Construction.Passes.Cbp.InstalledClosure.minimal_A1'
#print axioms Tile.Construction.Passes.Cbp.InstalledClosure.taken_A1'
#print axioms Tile.Construction.Passes.Cbp.InstalledClosure.taken_end_path'
#print axioms Tile.Construction.Passes.Cbp.InstalledClosure.row_copy
#print axioms Tile.Construction.Passes.Cbp.InstalledClosure.end_path'
#print axioms Tile.Construction.Passes.Cbp.InstalledClosure.eState_post
#print axioms Tile.Construction.Passes.Cbp.InstalledClosure.residueAbsorption_of
#check @Tile.Construction.Passes.Cbp.InstalledClosure.headerClosures_of
#check @Tile.Construction.Passes.Cbp.InstalledClosure.residueAbsorption_of
