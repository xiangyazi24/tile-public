/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarRawCbp
public import Tile.Section4.Round3.R5StarRawCbpCorrect
public import Tile.Section4.Round3.PassDriverBFSelect
public import Tile.Section4.Round3.PassDriverBF1eSelect
public import Tile.Section4.Round3.PassDriverBF2eSelect
public import Tile.Section4.Round3.PassDriverBF3eSelect
public import Tile.Section4.Round3.SelectPrefixNames
public import Tile.Section4.U4.SelectSpellInj
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Q6EvenLabelData

@[expose] public section


/-! C6 on the installed CBP tables. The two dead receipts are identified by
actual SELECT paths, rather than a global inverse of the minimized key table.
The fixed source names are HALT = q518 and BAD = q692.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarCbpResidue
open Tile.Section4.U4
open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Paper.SelectionAutomaton (Act)
open R5StarOutgoingSource (cbpData)
open R5StarStaticContracts

/-- The existing SELECT certificate at each even installed table. -/
def evenTable : Fin 4 → BFSelectTable
  | 0 => BF.selTable
  | 1 => BF1e.selTable
  | 2 => BF2e.selTable
  | 3 => BF3e.selTable

theorem evenTable_data (side : Fin 4) :
    (evenTable side).base.data = cbpData side false := by
  fin_cases side <;> rfl

theorem evenTable_start (side : Fin 4) : (evenTable side).selStart = 3 := by
  fin_cases side <;> rfl

/-- One actual header edge, on all four even tables. -/
theorem header_bad (side : Fin 4) :
    (cbpData side false).opts 3 false = [(false,2563)] := by
  fin_cases side <;> rfl

/-- Reuse the already certified balanced view of the installed lists. -/
theorem even_treeOK (side : Fin 4) : SelectTraceTable.TreeOK (cbpData side false) := by
  fin_cases side
  · exact SelectTraceTable.treeOK_BF
  · exact SelectTraceTable.treeOK_BF1e
  · exact SelectTraceTable.treeOK_BF2e
  · exact SelectTraceTable.treeOK_BF3e

theorem end_row0 (side : Fin 4) :
    (cbpData side false).opts 1173 false = [(false,2546)] := by
  rw [← SelectTraceTable.optsT_eq _ (even_treeOK side)]
  fin_cases side <;> decide +kernel

theorem end_row1 (side : Fin 4) :
    (cbpData side false).opts 2546 false = [(false,1135)] := by
  rw [← SelectTraceTable.optsT_eq _ (even_treeOK side)]
  fin_cases side <;> decide +kernel

theorem end_row2 (side : Fin 4) :
    (cbpData side false).opts 1135 true = [(true,1223)] := by
  rw [← SelectTraceTable.optsT_eq _ (even_treeOK side)]
  fin_cases side <;> decide +kernel

theorem end_row3 (side : Fin 4) :
    (cbpData side false).opts 1223 false = [(false,1916)] := by
  rw [← SelectTraceTable.optsT_eq _ (even_treeOK side)]
  fin_cases side <;> decide +kernel

theorem end_row4 (side : Fin 4) :
    (cbpData side false).opts 1916 false = [(false,812)] := by
  rw [← SelectTraceTable.optsT_eq _ (even_treeOK side)]
  fin_cases side <;> decide +kernel

theorem end_row5 (side : Fin 4) :
    (cbpData side false).opts 812 false = [(false,2370)] := by
  rw [← SelectTraceTable.optsT_eq _ (even_treeOK side)]
  fin_cases side <;> decide +kernel

/-- A Nat-array point fact is transported before constructing a source name;
no decidable equality on the semantic source-name type is needed. -/
theorem nameFromPositive_some (positive : Array Nat) (state value : Nat)
    (hstate : 5 ≤ state) (hvalue : positive[state-5]? = some value) :
    SelectPrefixNames.nameFromPositive positive state =
      some (R5CommonSelectSourceDecoder.StateName.q (value+1)) := by
  rw [SelectPrefixNames.nameFromPositive,if_neg (by omega),hvalue]
  rfl

/-- The names are point lookups through the already proved source-array getter. -/
theorem halt_name : InstalledCbp.name 2370 = some (.q 518) := by
  rw [InstalledCbp.name, ← SelectPrefixNames.fastName_eq]
  exact nameFromPositive_some FamilySelectSpelling.stationPositiveQOrder 2370 517
    (by decide) (by decide +kernel)

theorem bad_name : InstalledCbp.name 2563 = some (.q 692) := by
  rw [InstalledCbp.name, ← SelectPrefixNames.fastName_eq]
  exact nameFromPositive_some FamilySelectSpelling.stationPositiveQOrder 2563 691
    (by decide) (by decide +kernel)

/-- The six actual E edges, with all read and written bits retained. -/
theorem end_path (side : Fin 4) :
    InstalledCbp.Path side false 1173 InstalledCbp.endBits InstalledCbp.endBits 2370 := by
  refine InstalledCbp.Path.cons (next := 2546) (by simp only [InstalledCbp.Edge,end_row0,List.mem_singleton]) ?_
  refine InstalledCbp.Path.cons (next := 1135) (by simp only [InstalledCbp.Edge,end_row1,List.mem_singleton]) ?_
  refine InstalledCbp.Path.cons (next := 1223) (by simp only [InstalledCbp.Edge,end_row2,List.mem_singleton]) ?_
  refine InstalledCbp.Path.cons (next := 1916) (by simp only [InstalledCbp.Edge,end_row3,List.mem_singleton]) ?_
  refine InstalledCbp.Path.cons (next := 812) (by simp only [InstalledCbp.Edge,end_row4,List.mem_singleton]) ?_
  refine InstalledCbp.Path.cons (next := 2370) (by simp only [InstalledCbp.Edge,end_row5,List.mem_singleton]) ?_
  exact InstalledCbp.Path.nil _

/-- Concatenation keeps the two actual bit histories. -/
theorem path_append {side : Fin 4} {odd : Bool} :
    ∀ {s m t : Nat} {input output input' output' : List Bool},
      InstalledCbp.Path side odd s input output m → InstalledCbp.Path side odd m input' output' t →
      InstalledCbp.Path side odd s (input ++ input') (output ++ output') t := by
  intro s m t input output input' output' h
  induction h with
  | nil => exact fun h' => h'
  | cons edge tail ih => exact fun h' => InstalledCbp.Path.cons edge (ih h')

/-- A deterministic table scan is an unrestricted actual option path. -/
theorem scan_path (D : Data) (hWF : D.WF) :
    ∀ (side : Fin 4) (odd : Bool), D = cbpData side odd →
      ∀ (pairs : List (Bool × Bool)) (s : Nat), s < D.n →
        InstalledCbp.Path side odd s (pairs.map Prod.fst) (D.tableScan s pairs).2
          (D.tableScan s pairs).1 := by
  intro side odd hd pairs
  induction pairs with
  | nil => intro s hs; exact InstalledCbp.Path.nil s
  | cons pair pairs ih =>
    intro s hs
    exact InstalledCbp.Path.cons
      (by simpa only [InstalledCbp.Edge,← hd] using hWF.pick_mem s hs pair.1 pair.2)
      (ih _ (hWF.pick_lt s hs pair.1 pair.2))

/-- A grammar-valid untaken SELECT body: fifteen one-pair counter fields
and one probe bit. The table part is handled by its existing symbol theorem. -/
def minimalContent : Content where
  n := 0
  dig := (false,false)
  cb := List.replicate 15 [(false,false)]
  tab := fun _ _ => []
  probe := [false]

def minimalMarks : Marks := ⟨none,none,none,none,none,none⟩

def minimalBody : List Sym := rowF minimalContent minimalMarks

def minimalOutput : List Sym :=
  rowF minimalContent ⟨none,some 0,none,none,none,none⟩

def untaken : SState := ⟨true,false,false,0,none⟩

def minimalPairs : List (Bool × Bool) :=
  (true,false) :: actBitsF (fun _ => Act.skip) Data.q0 minimalBody

theorem minimal_framed : Framed minimalContent := by
  simp [Framed,minimalContent]

theorem minimal_grammar : PhRun ph0 minimalBody ∧
    minimalBody.foldl phStep ph0 = phFin :=
  render_phRun minimalContent minimal_framed minimalMarks rfl

theorem minimal_alphabet : ∀ s ∈ minimalBody, s ∈ selAlphabetF := by decide

theorem minimal_source :
    scanO (selectStep (fun _ => Act.skip)) Data.q0 minimalBody =
      some (minimalOutput,untaken) := by rfl

/-- A successful semantic scan uses the entire encoding, with its actual
12-bit counter-pair symbols retained. -/
theorem actBitsF_length (acts : Nat → Act) :
    ∀ (body : List Sym) (q : SState) (output : List Sym) (qf : SState),
      scanO (selectStep acts) q body = some (output,qf) →
      (actBitsF acts q body).length = (body.flatMap encF).length := by
  intro body
  induction body with
  | nil => intro q output qf h; rfl
  | cons s body ih =>
    intro q output qf h
    cases hs : selectStep acts q s with
    | none => simp [scanO,hs] at h
    | some pair =>
      cases hr : scanO (selectStep acts) pair.2 body with
      | none => simp [scanO,hs,hr] at h
      | some result =>
        simp only [actBitsF,hs,List.length_append,List.length_map,
          List.flatMap_cons]
        rw [ih pair.2 result.1 result.2 hr]

theorem encoding_mod (body : List Sym) : (body.flatMap encF).length % 6 = 0 := by
  induction body with
  | nil => rfl
  | cons s body ih =>
    have hs : (encF s).length % 6 = 0 := by cases s <;> simp [encF,enc]
    rw [List.flatMap_cons,List.length_append,Nat.add_mod,hs,ih]

theorem minimal_residue : (minimalPairs.map Prod.fst).length % 6 = 1 := by
  have hlen := actBitsF_length (fun _ => Act.skip) minimalBody Data.q0
    minimalOutput untaken minimal_source
  have hmod := encoding_mod minimalBody
  simp only [minimalPairs,List.length_map,List.length_cons]
  rw [hlen]
  omega

theorem untaken_code (side : Fin 4) :
    lookupCode (evenTable side).selCode (phFin,sig untaken) = some 1173 := by
  fin_cases side <;> rfl

/-- The entire body reaches 1173 by the existing checked source-symbol
simulation. Only E itself uses the six point rows above. -/
theorem minimal_scan (side : Fin 4) :
    ∃ output, (cbpData side false).tableScan 3 minimalPairs = (1173,output) := by
  let T := evenTable side
  obtain ⟨start,hstart,hheader,_⟩ :=
    T.selHeaderRun (actBitsF (fun _ => Act.skip) Data.q0 minimalBody)
  obtain ⟨finish,hfinish,hscan⟩ := Data.table_bodyF T.sel_scan
    (fun _ => Act.skip) minimalBody ph0 Data.q0 start minimalOutput untaken
    minimal_alphabet minimal_grammar.1 hstart minimal_source
  rw [minimal_grammar.2] at hfinish
  have heq : finish = 1173 := Option.some.inj
    (hfinish.symm.trans (untaken_code side))
  subst finish
  rw [hscan] at hheader
  refine ⟨true :: minimalOutput.flatMap encF,?_⟩
  simpa only [T,evenTable_data,evenTable_start,minimalPairs] using hheader

/-- A concrete member of the unrestricted residue-one set. -/
theorem minimal_A1 (side : Fin 4) : InstalledCbp.A1 side false 1173 := by
  obtain ⟨output,hscan⟩ := minimal_scan side
  have hp := scan_path (cbpData side false) (evenTable_data side ▸ (evenTable side).base.wf)
    side false rfl minimalPairs 3 (by
      have hs := (evenTable side).sel_start
      rw [evenTable_start] at hs
      simpa only [evenTable_data] using hs)
  rw [hscan] at hp
  exact ⟨minimalPairs.map Prod.fst,output,hp,minimal_residue⟩

/-- Raw paths carry genuine reachable endpoints from any reachable start. -/
theorem rawPath_reach {side : Fin 4} {start finish : R5StarRawCbp.RawState}
    {input output : List Bool} {effects : List R5StarRawCbp.Effect}
    (path : R5StarRawCbp.RawPath side start input output effects finish) :
    R5StarRawCbp.RawReach side start → R5StarRawCbp.RawReach side finish := by
  induction path with
  | nil => exact id
  | cons edge tail ih => exact fun prior => ih (.next prior edge)

/-- Both bit histories survive projection through the same quotient. -/
theorem rawPath_project {side : Fin 4}
    (quotient : R5StarRawCbp.Reachable side → Fin 2904)
    (rows : R5StarRawCbp.RowsAgree side quotient) (odd : Bool)
    {start finish : R5StarRawCbp.RawState} {input output : List Bool}
    {effects : List R5StarRawCbp.Effect}
    (path : R5StarRawCbp.RawPath side start input output effects finish) :
    ∀ prior : R5StarRawCbp.RawReach side start,
      InstalledCbp.Path side odd (quotient ⟨start,prior⟩).val input output
        (quotient ⟨finish,rawPath_reach path prior⟩).val := by
  induction path with
  | nil => intro prior; exact InstalledCbp.Path.nil _
  | @cons start next finish read written effect input output effects edge tail ih =>
    intro prior
    have nextReach : R5StarRawCbp.RawReach side next := .next prior edge
    have installed := (rows odd ⟨start,prior⟩ read written
      (quotient ⟨next,nextReach⟩).val effect).mp ⟨⟨next,nextReach⟩,edge,rfl⟩
    exact InstalledCbp.Path.cons installed.1 (ih nextReach)

/-- Every installed option has a raw lift. BAD and terminal copying edges
are included, with arbitrary finite input and output lists. -/
theorem path_lift {side : Fin 4}
    (quotient : R5StarRawCbp.Reachable side → Fin 2904)
    (rows : R5StarRawCbp.RowsAgree side quotient) (odd : Bool)
    {start finish : Nat} {input output : List Bool}
    (path : InstalledCbp.Path side odd start input output finish) :
    ∀ first : R5StarRawCbp.Reachable side, (quotient first).val = start →
      ∃ (effects : List R5StarRawCbp.Effect) (last : R5StarRawCbp.Reachable side),
        R5StarRawCbp.RawPath side first.val input output effects last.val ∧
        (quotient last).val = finish := by
  induction path with
  | nil => intro first he; exact ⟨[],first,.nil _,he⟩
  | @cons start next finish read written input output edge tail ih =>
    intro first he
    have option : (written,next) ∈ (cbpData side odd).opts (quotient first).val read := by
      simpa only [he,InstalledCbp.Edge] using edge
    obtain ⟨second,rawEdge,hsecond⟩ := (rows odd first read written next
      (R5StarRawCbp.installedEffect (quotient first).val read written next)).mpr ⟨option,rfl⟩
    obtain ⟨effects,last,rawTail,hlast⟩ := ih second hsecond
    exact ⟨_ :: effects,last,.cons rawEdge rawTail,hlast⟩

/-- The BAD class is activated by the actual false SELECT-header edge. -/
def badRef (side : Fin 4) : R5StarRawCbp.Reachable side :=
  ⟨.bad,.next (.header .select) (.headerFalse .select)⟩

theorem bad_image {side : Fin 4}
    (quotient : R5StarRawCbp.Reachable side → Fin 2904)
    (rows : R5StarRawCbp.RowsAgree side quotient)
    (header : (quotient (R5StarRawCbp.headerRef side .select)).val = 3) :
    (quotient (badRef side)).val = 2563 := by
  have installed := (rows false (R5StarRawCbp.headerRef side .select) false false
    (quotient (badRef side)).val .plain).mp
      ⟨badRef side,.headerFalse .select,rfl⟩
  rw [header,header_bad] at installed
  exact congrArg Prod.snd (List.mem_singleton.mp installed.1)

/-- Header ordinal zero is retained. At a live raw Q node, the residue is
one plus the length of its actual already-read symbol prefix. -/
def RawAligned : R5StarRawCbp.RawState → Nat → Prop
  | .header _, n => n = 0
  | .q _ _ seen, n => n % 6 = (seen.input.length + 1) % 6
  | .terminal _ _, _ => True
  | .bad, _ => True

theorem rawEdge_aligned {side : Fin 4} {start finish : R5StarRawCbp.RawState}
    {read written : Bool} {effect : R5StarRawCbp.Effect}
    (edge : R5StarRawCbp.RawEdge side start read written finish effect)
    (ordinal : Nat) (prior : RawAligned start ordinal) :
    RawAligned finish (ordinal+1) := by
  cases edge with
  | headerFalse => trivial
  | headerTrue =>
    change ordinal = 0 at prior
    subst ordinal
    rfl
  | terminal => trivial
  | bad => trivial
  | missing => trivial
  | prefixStep phase seen read input output next effect proper candidate =>
    simp only [RawAligned,R5StarRawCbp.Prefix.extend,List.length_append,
      List.length_singleton] at prior ⊢
    omega
  | complete phase seen read input output next effect last candidate =>
    change ordinal % 6 = (seen.input.length+1) % 6 at prior
    cases next <;> simp only [R5StarRawCbp.boundary,RawAligned,
      R5StarRawCbp.Prefix.empty,List.length_nil] <;> omega

theorem rawPath_aligned {side : Fin 4} {start finish : R5StarRawCbp.RawState}
    {input output : List Bool} {effects : List R5StarRawCbp.Effect}
    (path : R5StarRawCbp.RawPath side start input output effects finish) :
    ∀ ordinal : Nat, RawAligned start ordinal →
      RawAligned finish (ordinal+input.length) := by
  induction path with
  | nil => intro ordinal prior; exact prior
  | cons edge tail ih =>
    intro ordinal prior
    have result := ih (ordinal+1) (rawEdge_aligned edge ordinal prior)
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using result

theorem prefix_empty_of_residue (seen : R5StarRawCbp.Prefix) (ordinal : Nat)
    (aligned : ordinal % 6 = (seen.input.length+1) % 6)
    (residue : ordinal % 6 = 1) : seen = R5StarRawCbp.Prefix.empty := by
  have hshort := seen.short
  have hi : seen.input.length = 0 := by omega
  have ho : seen.output.length = 0 := by rw [← seen.same]; exact hi
  cases seen with
  | mk input output same short =>
    have hin : input = [] := List.eq_nil_of_length_eq_zero hi
    have hout : output = [] := List.eq_nil_of_length_eq_zero ho
    subst input
    subst output
    rfl

/-- The only SELECT terminal receipts, directly from its B controller. -/
def SelectReceipt (key : R5StarRawCbp.FinalKey) : Prop := key = .halt ∨ key = .align

def SelectPhaseReceipt : R5StarRawCbp.Phase .select → Prop
  | .tail key _ => SelectReceipt key
  | .final key => SelectReceipt key
  | _ => True

def SelectNextReceipt : R5StarRawCbp.Next .select → Prop
  | .live phase => SelectPhaseReceipt phase
  | .terminal key => SelectReceipt key

theorem select_b_end_receipt (side : Fin 4)
    (control : R5StarRawCbp.BState .select)
    (output : R5StarSourceBits.Bit6) (key : R5StarRawCbp.FinalKey)
    (member : (output,R5StarRawCbp.BNext.terminal key) ∈
      R5StarRawCbp.bChoices side control R5StarSourceBits.endSymbol) :
    SelectReceipt key := by
  cases control with
  | select first live taken firstFlag =>
    change (output,R5StarRawCbp.BNext.terminal key) ∈
      [(R5StarSourceBits.endSymbol,.terminal (if taken then .align else .halt))] at member
    simp only [List.mem_singleton,Prod.mk.injEq,R5StarRawCbp.BNext.terminal.injEq] at member
    rw [member.2]
    cases taken <;> simp [SelectReceipt]

/-- Parser transitions retain SELECT's receipt restriction without assuming
that the input has a successful future completion. -/
theorem select_choices_receipt (side : Fin 4)
    (phase : R5StarRawCbp.Phase .select) (prior : SelectPhaseReceipt phase)
    (input output : R5StarSourceBits.Bit6) (next : R5StarRawCbp.Next .select)
    (member : (output,next) ∈ R5StarRawCbp.sourceChoices side phase input) :
    SelectNextReceipt next := by
  cases phase with
  | digits control count =>
    by_cases hkind : R5StarSourceBits.travelKind input ≠ .digit
    · simp only [R5StarRawCbp.sourceChoices,if_pos hkind,List.not_mem_nil] at member
    · rw [R5StarRawCbp.sourceChoices,if_neg hkind] at member
      obtain ⟨⟨written,successor⟩,hB,he⟩ := List.mem_filterMap.mp member
      cases successor with
      | terminal key => simp at he
      | state control' =>
        simp only [Option.some.injEq,Prod.mk.injEq] at he
        rw [← he.2]
        simp only [SelectNextReceipt]
        by_cases hcount : count+1 < 2 <;> simp [SelectPhaseReceipt,hcount]
  | counterSep control =>
    simp only [R5StarRawCbp.sourceChoices] at member
    split_ifs at member
    · simp only [List.mem_singleton,Prod.mk.injEq] at member
      rw [member.2]
      trivial
    · simp at member
  | counter control field parity seen =>
    simp only [R5StarRawCbp.sourceChoices] at member
    split_ifs at member <;>
      simp only [List.mem_singleton,Prod.mk.injEq,List.not_mem_nil] at member
    all_goals first
      | contradiction
      | rw [member.2]; trivial
  | body control =>
    simp only [R5StarRawCbp.sourceChoices] at member
    split_ifs at member with hterminal hseparator
    · simp at member
    · obtain ⟨⟨written,successor⟩,hB,he⟩ := List.mem_filterMap.mp member
      cases successor with
      | state control' => simp at he
      | terminal key =>
        simp only [Option.some.injEq,Prod.mk.injEq] at he
        rw [← he.2]
        exact select_b_end_receipt side control written key hB
    · obtain ⟨⟨written,successor⟩,hB,he⟩ := List.mem_filterMap.mp member
      cases successor with
      | terminal key => simp at he
      | state control' =>
        simp only [Option.some.injEq,Prod.mk.injEq] at he
        rw [← he.2]
        trivial
  | tail key seen =>
    simp only [R5StarRawCbp.sourceChoices] at member
    split_ifs at member <;>
      simp only [List.mem_singleton,Prod.mk.injEq,List.not_mem_nil] at member
    all_goals first
      | contradiction
      | rw [member.2]; exact prior
  | final key =>
    simp only [R5StarRawCbp.sourceChoices] at member
    split_ifs at member
    · simp only [List.mem_singleton,Prod.mk.injEq] at member
      rw [member.2]
      exact prior
    · simp at member

theorem select_options_receipt (side : Fin 4)
    (phase : R5StarRawCbp.Phase .select) (prior : SelectPhaseReceipt phase)
    (input output : R5StarSourceBits.Bit6) (next : R5StarRawCbp.Next .select)
    (effect : R5StarRawCbp.Effect)
    (member : (output,next,effect) ∈ R5StarRawCbp.sourceOptions side phase input) :
    SelectNextReceipt next := by
  obtain ⟨⟨written,successor⟩,hchoices,he⟩ := List.mem_map.mp member
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,_⟩ := he
  exact select_choices_receipt side phase prior input written successor hchoices

/-- E is a source transition only in FINAL; all other live parser phases
reject it. This is independent of the counter lengths and B control. -/
theorem select_end_options (side : Fin 4) (phase : R5StarRawCbp.Phase .select) :
    R5StarRawCbp.sourceOptions side phase R5StarSourceBits.endSymbol =
      match phase with
      | .final key => [(R5StarSourceBits.endSymbol,.terminal key,.plain)]
      | _ => [] := by
  have hkind : R5StarSourceBits.travelKind R5StarSourceBits.endSymbol = .terminal := rfl
  have hsep : R5StarSourceBits.endSymbol ≠ R5StarSourceBits.separator false := by decide
  cases phase <;> simp [R5StarRawCbp.sourceOptions,R5StarRawCbp.sourceChoices,
    R5StarRawCbp.sourceEffect,hkind,hsep]

/-- SELECT's stage and receipt restriction, including arbitrary partial
symbol histories and the shared BAD sink. -/
def SelectSafe : R5StarRawCbp.RawState → Prop
  | .header .select => True
  | .q .select phase _ => SelectPhaseReceipt phase
  | .terminal .select key => SelectReceipt key
  | .bad => True
  | _ => False

theorem rawEdge_selectSafe {side : Fin 4} {start finish : R5StarRawCbp.RawState}
    {read written : Bool} {effect : R5StarRawCbp.Effect}
    (edge : R5StarRawCbp.RawEdge side start read written finish effect)
    (prior : SelectSafe start) : SelectSafe finish := by
  cases edge with
  | headerFalse => trivial
  | headerTrue stage =>
    cases stage <;> simp [SelectSafe,SelectPhaseReceipt,R5StarRawCbp.initial] at *
  | terminal => exact prior
  | bad => trivial
  | missing => trivial
  | @prefixStep stage phase seen read input output next effect proper candidate =>
    cases stage <;> simpa only [SelectSafe] using prior
  | @complete stage phase seen read input output next effect last candidate =>
    cases stage <;> simp only [SelectSafe] at prior
    have hnext := select_options_receipt side phase prior input output next effect candidate.2.1
    cases next <;> exact hnext

theorem rawPath_selectSafe {side : Fin 4} {start finish : R5StarRawCbp.RawState}
    {input output : List Bool} {effects : List R5StarRawCbp.Effect}
    (path : R5StarRawCbp.RawPath side start input output effects finish) :
    SelectSafe start → SelectSafe finish := by
  induction path with
  | nil => exact id
  | cons edge tail ih => exact fun prior => ih (rawEdge_selectSafe edge prior)

theorem raw_bad_constant {side : Fin 4} {input output : List Bool}
    {effects : List R5StarRawCbp.Effect} {finish : R5StarRawCbp.RawState}
    (path : R5StarRawCbp.RawPath side .bad input output effects finish) : finish = .bad := by
  induction input generalizing output effects finish with
  | nil => cases path; rfl
  | cons read input ih =>
    cases path with
    | cons edge tail => cases edge; exact ih tail

theorem raw_terminal_constant {side : Fin 4} {key : R5StarRawCbp.FinalKey}
    {input output : List Bool} {effects : List R5StarRawCbp.Effect}
    {finish : R5StarRawCbp.RawState}
    (path : R5StarRawCbp.RawPath side (.terminal .select key) input output effects finish) :
    finish = .terminal .select key := by
  induction input generalizing output effects finish with
  | nil => cases path; rfl
  | cons read input ih =>
    cases path with
    | cons edge tail => cases edge; exact ih tail

def RawAbsorber (finish : R5StarRawCbp.RawState) : Prop :=
  finish = .bad ∨ finish = .terminal .select .halt ∨ finish = .terminal .select .align

/-- At a residue-one node, E either enters BAD or completes SELECT with
one of its two receipts. No successful continuation or final-phase premise
is supplied by the caller. -/
theorem raw_end_classify {side : Fin 4}
    (six : R5StarRawCbp.SixBitCorrect side) (start : R5StarRawCbp.RawState)
    (reachable : R5StarRawCbp.RawReach side start) (safe : SelectSafe start)
    (ordinal : Nat) (aligned : RawAligned start ordinal) (residue : ordinal % 6 = 1)
    {output : List Bool} {effects : List R5StarRawCbp.Effect}
    {finish : R5StarRawCbp.RawState}
    (path : R5StarRawCbp.RawPath side start InstalledCbp.endBits output effects finish) :
    RawAbsorber finish := by
  classical
  by_cases hbad : finish = .bad
  · exact Or.inl hbad
  · cases start with
    | header stage =>
      change ordinal = 0 at aligned
      subst ordinal
      norm_num at residue
    | bad => exact Or.inl (raw_bad_constant path)
    | terminal stage key =>
      cases stage <;> simp only [SelectSafe] at safe
      have hf := raw_terminal_constant path
      rcases safe with rfl | rfl
      · exact Or.inr (Or.inl hf)
      · exact Or.inr (Or.inr hf)
    | q stage phase seen =>
      cases stage <;> simp only [SelectSafe] at safe
      have hempty := prefix_empty_of_residue seen ordinal aligned residue
      subst seen
      obtain ⟨written,next,effect,member,hout,hfinish,heffects⟩ :=
        (six .select phase reachable R5StarSourceBits.endSymbol output effects finish).mp ⟨path,hbad⟩
      rw [select_end_options] at member
      cases phase <;> simp only [List.not_mem_nil] at member
      case final key =>
        simp only [List.mem_singleton,Prod.mk.injEq] at member
        have hf : finish = .terminal .select key := by
          rw [member.2.1] at hfinish
          exact hfinish
        change SelectReceipt key at safe
        rcases safe with rfl | rfl
        · exact Or.inr (Or.inl hf)
        · exact Or.inr (Or.inr hf)

/-- The raw half of C6, from the actual SELECT header and its entire
already-read input, including the leading bit and every copying loop. -/
theorem raw_select_end_classification {side : Fin 4}
    (six : R5StarRawCbp.SixBitCorrect side)
    {input output outputE : List Bool} {effects effectsE : List R5StarRawCbp.Effect}
    {middle finish : R5StarRawCbp.RawState}
    (before : R5StarRawCbp.RawPath side (.header .select) input output effects middle)
    (residue : input.length % 6 = 1)
    (ending : R5StarRawCbp.RawPath side middle InstalledCbp.endBits outputE effectsE finish) :
    RawAbsorber finish := by
  have aligned : RawAligned middle input.length := by
    simpa only [Nat.zero_add] using rawPath_aligned before 0 rfl
  have safe := rawPath_selectSafe before (by trivial)
  exact raw_end_classify six middle (rawPath_reach before (.header .select)) safe
    input.length aligned residue ending


/-- A successful optional array lookup is necessarily in range. -/
theorem array_some_lt {α : Type} (array : Array α) (index : Nat) (value : α)
    (someValue : array[index]? = some value) : index < array.size := by
  by_contra h
  have absent : array[index]? = none := Array.getElem?_eq_none_iff.mpr (by omega)
  rw [absent] at someValue
  cases someValue

/-- C4's exact key-name ABI identifies a reachable ALIGN receipt directly.
No inverse for the two dead key names is required. -/
theorem align_image {side : Fin 4}
    (live : InstalledCbp.LiveKeyTables)
    (quotient : R5StarRawCbp.Reachable side → Fin 2904)
    (keys : R5StarRawCbp.KeysAgree side quotient)
    (state : R5StarRawCbp.Reachable side)
    (stage : InstalledCbp.Header) (receipt : state.val = .terminal stage .align) :
    (quotient state).val = 2852 := by
  obtain ⟨hn,_,_,_,keyIndex,_,keyName⟩ := live side false
  have hk := keys false state
  simp only [receipt,R5StarRawCbp.FinalKey.text] at hk
  have bound := array_some_lt FamilySelectSpelling.keyNames
    ((cbpData side false).keyOf (quotient state).val) "ALIGN" hk
  have hid : (cbpData side false).keyOf (quotient state).val = InstalledCbp.LiveKey.align.id :=
    (keyName .align _ bound).mp hk
  exact (keyIndex (quotient state).val (by rw [hn]; exact (quotient state).isLt) .align).mp hid

/-- The fixed false-header activation identifies every proof presentation
of the one raw BAD state. -/
theorem bad_image_of_eq {side : Fin 4}
    (quotient : R5StarRawCbp.Reachable side → Fin 2904)
    (rows : R5StarRawCbp.RowsAgree side quotient)
    (header : (quotient (R5StarRawCbp.headerRef side .select)).val = 3)
    (state : R5StarRawCbp.Reachable side) (bad : state.val = .bad) :
    (quotient state).val = 2563 := by
  have he : state = badRef side := Subtype.ext bad
  rw [he]
  exact bad_image quotient rows header

/-- The actual minimal SELECT body and its six E rows activate SELECT HALT.
Other source stages' terminal states are never identified with this state. -/
theorem select_halt_activation {side : Fin 4}
    (six : R5StarRawCbp.SixBitCorrect side) (live : InstalledCbp.LiveKeyTables)
    (quotient : R5StarRawCbp.Reachable side → Fin 2904)
    (rows : R5StarRawCbp.RowsAgree side quotient)
    (keys : R5StarRawCbp.KeysAgree side quotient)
    (header : (quotient (R5StarRawCbp.headerRef side .select)).val = 3) :
    ∃ state : R5StarRawCbp.Reachable side,
      state.val = .terminal .select .halt ∧ (quotient state).val = 2370 := by
  obtain ⟨input,output,before,residue⟩ := minimal_A1 side
  obtain ⟨effects,middle,rawBefore,hmiddle⟩ :=
    path_lift quotient rows false before (R5StarRawCbp.headerRef side .select) header
  obtain ⟨effectsE,last,rawEnd,hlast⟩ :=
    path_lift quotient rows false (end_path side) middle hmiddle
  have classified := raw_select_end_classification six rawBefore residue rawEnd
  rcases classified with bad | halt | align
  · have hb := bad_image_of_eq quotient rows header last bad
    omega
  · exact ⟨last,halt,hlast⟩
  · have ha := align_image live quotient keys last .select align
    omega

/-- The SELECT HALT image is fixed by that actual activation, rather than
by a global inverse of the installed halt key. -/
theorem select_halt_image {side : Fin 4}
    (six : R5StarRawCbp.SixBitCorrect side) (live : InstalledCbp.LiveKeyTables)
    (quotient : R5StarRawCbp.Reachable side → Fin 2904)
    (rows : R5StarRawCbp.RowsAgree side quotient)
    (keys : R5StarRawCbp.KeysAgree side quotient)
    (header : (quotient (R5StarRawCbp.headerRef side .select)).val = 3)
    (state : R5StarRawCbp.Reachable side)
    (halt : state.val = .terminal .select .halt) : (quotient state).val = 2370 := by
  obtain ⟨activated,hval,himage⟩ := select_halt_activation six live quotient rows keys header
  have he : state = activated := Subtype.ext (halt.trans hval.symm)
  simpa only [he] using himage

/-- Every raw absorber edge copies the bit and retains its source state. -/
theorem rawAbsorber_edge {side : Fin 4} {state next : R5StarRawCbp.RawState}
    {read written : Bool} {effect : R5StarRawCbp.Effect}
    (absorber : RawAbsorber state)
    (edge : R5StarRawCbp.RawEdge side state read written next effect) :
    written = read ∧ next = state := by
  rcases absorber with rfl | rfl | rfl <;> cases edge <;> exact ⟨rfl,rfl⟩

/-- Elbowing the odd geometry retains the original numeric option lists
and their bounds. Only this part of the existing certificates is needed. -/
theorem installed_opts_cases (side : Fin 4) (odd : Bool) (state : Nat)
    (bound : state < (cbpData side odd).n) (read : Bool) :
    (∃ pair, (cbpData side odd).opts state read = [pair]) ∨
      ∃ left right, (cbpData side odd).opts state read = [left,right] := by
  fin_cases side <;> cases odd
  · exact BF.data_wf.opts_cases state bound read
  · exact BF0o.data_wf.opts_cases state bound read
  · exact BF1e.data_wf.opts_cases state bound read
  · exact BF1o.data_wf.opts_cases state bound read
  · exact BF2e.data_wf.opts_cases state bound read
  · exact BF2o.data_wf.opts_cases state bound read
  · exact BF3e.data_wf.opts_cases state bound read
  · exact BF3o.data_wf.opts_cases state bound read

/-- The odd elbow leaves the distinct-written-bit certificate unchanged. -/
theorem installed_optsFun (side : Fin 4) (odd : Bool) : (cbpData side odd).OptsFun := by
  fin_cases side <;> cases odd
  · exact BF.data_wf.optsFun_prop
  · exact BF0o.data_wf.optsFun_prop
  · exact BF1e.data_wf.optsFun_prop
  · exact BF1o.data_wf.optsFun_prop
  · exact BF2e.data_wf.optsFun_prop
  · exact BF2o.data_wf.optsFun_prop
  · exact BF3e.data_wf.optsFun_prop
  · exact BF3o.data_wf.optsFun_prop

/-- Row correspondence determines option membership; the existing distinct
written-bit certificate also rules out duplicate copies of the same option. -/
theorem rawAbsorber_options {side : Fin 4}
    (quotient : R5StarRawCbp.Reachable side → Fin 2904)
    (rows : R5StarRawCbp.RowsAgree side quotient)
    (state : R5StarRawCbp.Reachable side) (absorber : RawAbsorber state.val)
    (odd read : Bool) :
    (cbpData side odd).opts (quotient state).val read = [(read,(quotient state).val)] := by
  have every : ∀ pair ∈ (cbpData side odd).opts (quotient state).val read,
      pair = (read,(quotient state).val) := by
    rintro ⟨written,target⟩ member
    obtain ⟨next,edge,hnext⟩ := (rows odd state read written target
      (R5StarRawCbp.installedEffect (quotient state).val read written target)).mpr ⟨member,rfl⟩
    obtain ⟨hw,hs⟩ := rawAbsorber_edge absorber edge
    have same : next = state := Subtype.ext hs
    exact Prod.ext hw (hnext.symm.trans (congrArg (fun q => (quotient q).val) same))
  have bound : (quotient state).val < (cbpData side odd).n := by
    fin_cases side <;> cases odd <;> exact (quotient state).isLt
  rcases installed_opts_cases side odd (quotient state).val bound read with ⟨pair,hpair⟩ | ⟨left,right,hpair⟩
  · rw [hpair]
    rw [every pair (by rw [hpair]; simp)]
  · have hl := every left (by rw [hpair]; simp)
    have hr := every right (by rw [hpair]; simp)
    have nodup := installed_optsFun side odd (quotient state).val read
    rw [hpair,hl,hr] at nodup
    simp at nodup

/-- Source-name equality identifies the actual common array index by the
already proved whole-array injectivity theorem. -/
theorem name_index_injective {a b : Nat} {value : InstalledCbp.Name}
    (ha : InstalledCbp.name a = some value) (hb : InstalledCbp.name b = some value) : a = b := by
  have ha' := array_some_lt FamilySelectSpelling.stationStateNames a value ha
  have hb' := array_some_lt FamilySelectSpelling.stationStateNames b value hb
  change FamilySelectSpelling.stationStateNames[a]? = some value at ha
  change FamilySelectSpelling.stationStateNames[b]? = some value at hb
  rw [Array.getElem?_eq_getElem ha'] at ha
  rw [Array.getElem?_eq_getElem hb'] at hb
  have same := Option.some.inj (ha.trans hb.symm)
  apply SelectSpellInj.station_inj a b
    (by simpa only [FamilySelectSpelling.stationNames,Array.size_map] using ha')
    (by simpa only [FamilySelectSpelling.stationNames,Array.size_map] using hb')
  simpa only [FamilySelectSpelling.stationNames,Array.getElem_map] using
    congrArg R5CommonSelectSourceDecoder.StateName.text same

/-- The named E states are exactly the three fixed installed indices. -/
theorem eState_iff (live : InstalledCbp.LiveKeyTables) (state : Nat) :
    InstalledCbp.EState state ↔ state = 2370 ∨ state = 2563 ∨ state = 2852 := by
  have alignName := (live 0 false).2.2.2.2.2.1 InstalledCbp.LiveKey.align
  constructor
  · rintro (halt | bad | align)
    · exact Or.inl (name_index_injective halt halt_name)
    · exact Or.inr (Or.inl (name_index_injective bad bad_name))
    · exact Or.inr (Or.inr (name_index_injective align alignName.1))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl halt_name
    · exact Or.inr (Or.inl bad_name)
    · exact Or.inr (Or.inr alignName.1)


/-- A single forced flag in the one LIVE segment is a genuine SELECT TAKE.
All other segments are inactive, so there is no second TAKE action. -/
def takenContent : Content := { minimalContent with n := 1, tab := fun _ _ => [.f] }
def takenMarks : Marks := selInMarks (1,0)
def takenBody : List Sym := rowF takenContent takenMarks
def takenOutput : List Sym := rowF takenContent (selOutMarks (1,0) (some 0))
def takenState : SState := ⟨true,false,false,0,some 0⟩
def takenPairs : List (Bool × Bool) :=
  (true,false) :: actBitsF (fun _ => Act.take) Data.q0 takenBody

theorem taken_framed : Framed takenContent := by
  simp [Framed,takenContent,minimalContent]

theorem taken_grammar : PhRun ph0 takenBody ∧ takenBody.foldl phStep ph0 = phFin :=
  render_phRun takenContent taken_framed takenMarks rfl

theorem taken_alphabet : ∀ symbol ∈ takenBody, symbol ∈ selAlphabetF := by decide

theorem taken_source :
    scanO (selectStep (fun _ => Act.take)) Data.q0 takenBody =
      some (takenOutput,takenState) := by rfl

theorem taken_code (side : Fin 4) :
    lookupCode (evenTable side).selCode (phFin,sig takenState) = some 2573 := by
  fin_cases side <;> rfl

theorem taken_residue : (takenPairs.map Prod.fst).length % 6 = 1 := by
  have hlen := actBitsF_length (fun _ => Act.take) takenBody Data.q0
    takenOutput takenState taken_source
  have hmod := encoding_mod takenBody
  simp only [takenPairs,List.length_map,List.length_cons]
  rw [hlen]
  omega

theorem taken_scan (side : Fin 4) :
    ∃ output, (cbpData side false).tableScan 3 takenPairs = (2573,output) := by
  let T := evenTable side
  obtain ⟨start,hstart,hheader,_⟩ := T.selHeaderRun
    (actBitsF (fun _ => Act.take) Data.q0 takenBody)
  obtain ⟨finish,hfinish,hscan⟩ := Data.table_bodyF T.sel_scan
    (fun _ => Act.take) takenBody ph0 Data.q0 start takenOutput takenState
    taken_alphabet taken_grammar.1 hstart taken_source
  rw [taken_grammar.2] at hfinish
  have heq : finish = 2573 := Option.some.inj (hfinish.symm.trans (taken_code side))
  subst finish
  rw [hscan] at hheader
  refine ⟨true :: takenOutput.flatMap encF,?_⟩
  simpa only [T,evenTable_data,evenTable_start,takenPairs] using hheader

theorem taken_A1 (side : Fin 4) : InstalledCbp.A1 side false 2573 := by
  obtain ⟨output,hscan⟩ := taken_scan side
  have hp := scan_path (cbpData side false) (evenTable_data side ▸ (evenTable side).base.wf)
    side false rfl takenPairs 3 (by
      have hs := (evenTable side).sel_start
      rw [evenTable_start] at hs
      simpa only [evenTable_data] using hs)
  rw [hscan] at hp
  exact ⟨takenPairs.map Prod.fst,output,hp,taken_residue⟩

/-- A table scan stays in range by its existing option certificate. -/
theorem scan_bound (D : Data) (wf : D.WF) :
    ∀ (pairs : List (Bool × Bool)) (state : Nat), state < D.n →
      (D.tableScan state pairs).1 < D.n := by
  intro pairs
  induction pairs with
  | nil => intro state bound; exact bound
  | cons pair pairs ih =>
    intro state bound
    exact ih _ (wf.pick_lt state bound pair.1 pair.2)

/-- The existing checked SELECT end theorem supplies ALIGN after that
actual taken body; only C4's already fixed live index is used to name it. -/
theorem taken_end_path (live : InstalledCbp.LiveKeyTables) (side : Fin 4) :
    ∃ output, InstalledCbp.Path side false 2573 InstalledCbp.endBits output 2852 := by
  let T := evenTable side
  let pairs := (encF Sym.E).map fun read => (read,false)
  have hc := taken_code side
  obtain ⟨_,key,_⟩ := Data.selFromCode T.sel_scan T.sel_end (fun _ => Act.skip)
    phFin takenState 2573 hc [] (by simp) trivial rfl [Sym.E] takenState rfl
  have hkey : T.base.data.keyOf (T.base.data.tableScan 2573 pairs).1 = T.base.keyALIGN := by
    rw [Data.tableScan_fst]
    exact key rfl
  have keyZero : T.base.keyALIGN = 0 := by fin_cases side <;> rfl
  have bound : (T.base.data.tableScan 2573 pairs).1 < T.base.data.n :=
    scan_bound T.base.data T.base.wf pairs 2573 (by fin_cases side <;> decide)
  have finish : (T.base.data.tableScan 2573 pairs).1 = 2852 := by
    have hk : (cbpData side false).keyOf (T.base.data.tableScan 2573 pairs).1 = 0 := by
      simpa only [T,evenTable_data] using hkey.trans keyZero
    have hb : (T.base.data.tableScan 2573 pairs).1 < (cbpData side false).n := by
      simpa only [T,evenTable_data] using bound
    exact ((live side false).2.2.2.2.1 _ hb .align).mp hk
  have hp := scan_path T.base.data T.base.wf side false (evenTable_data side)
    pairs 2573 (by fin_cases side <;> decide)
  rw [finish] at hp
  have input_eq : pairs.map Prod.fst = InstalledCbp.endBits := by rfl
  rw [input_eq] at hp
  exact ⟨_,hp⟩

/-- The installed E post-image, written exactly as in C6. -/
def EPost (side : Fin 4) (odd : Bool) (finish : Nat) : Prop :=
  ∃ state output, InstalledCbp.A1 side odd state ∧
    InstalledCbp.Path side odd state InstalledCbp.endBits output finish

/-- Both parity tables have the SAME quotient rows, so an actual two-part
SELECT/E path transports with its entire input/output and residue. -/
theorem ePost_parity {side : Fin 4}
    (quotient : R5StarRawCbp.Reachable side → Fin 2904)
    (rows : R5StarRawCbp.RowsAgree side quotient)
    (header : (quotient (R5StarRawCbp.headerRef side .select)).val = 3)
    {finish : Nat} (actual : EPost side false finish) (odd : Bool) : EPost side odd finish := by
  obtain ⟨state,outputE,⟨input,output,before,residue⟩,ending⟩ := actual
  obtain ⟨effects,middle,rawBefore,hmiddle⟩ :=
    path_lift quotient rows false before (R5StarRawCbp.headerRef side .select) header
  obtain ⟨effectsE,last,rawEnding,hlast⟩ :=
    path_lift quotient rows false ending middle hmiddle
  have before' := rawPath_project quotient rows odd rawBefore
    (R5StarRawCbp.RawReach.header .select)
  have ending' := rawPath_project quotient rows odd rawEnding middle.property
  refine ⟨(quotient middle).val,outputE,⟨input,output,?_,residue⟩,?_⟩
  · simpa only [header,InstalledCbp.Header.index] using before'
  · simpa only [hlast] using ending'

/-- An installed copying row yields the entire finite copying path. -/
theorem copy_path {side : Fin 4} {odd : Bool} (state : Nat)
    (copying : ∀ read, (cbpData side odd).opts state read = [(read,state)])
    (input : List Bool) : InstalledCbp.Path side odd state input input state := by
  induction input with
  | nil => exact .nil state
  | cons read input ih =>
    exact .cons (by simp only [InstalledCbp.Edge,copying,List.mem_singleton]) ih

/-- BAD, HALT and ALIGN all occur in the actual installed E post-image. -/
theorem absorber_posts {side : Fin 4} (live : InstalledCbp.LiveKeyTables)
    (quotient : R5StarRawCbp.Reachable side → Fin 2904)
    (rows : R5StarRawCbp.RowsAgree side quotient)
    (header : (quotient (R5StarRawCbp.headerRef side .select)).val = 3) (odd : Bool) :
    EPost side odd 2563 ∧ EPost side odd 2370 ∧ EPost side odd 2852 := by
  have badCopy := rawAbsorber_options quotient rows (badRef side) (by exact Or.inl rfl) false
  rw [bad_image quotient rows header] at badCopy
  have badBefore : InstalledCbp.A1 side false 2563 :=
    ⟨[false],[false],.cons (by simp only [InstalledCbp.Edge,InstalledCbp.Header.index,header_bad,List.mem_singleton])
      (.nil 2563),by decide⟩
  have badPost : EPost side false 2563 :=
    ⟨2563,InstalledCbp.endBits,badBefore,copy_path 2563 badCopy InstalledCbp.endBits⟩
  have haltPost : EPost side false 2370 :=
    ⟨1173,InstalledCbp.endBits,minimal_A1 side,end_path side⟩
  obtain ⟨output,ending⟩ := taken_end_path live side
  have alignPost : EPost side false 2852 := ⟨2573,output,taken_A1 side,ending⟩
  exact ⟨ePost_parity quotient rows header badPost odd,
    ePost_parity quotient rows header haltPost odd,ePost_parity quotient rows header alignPost odd⟩

/-- Actual SELECT/E lifting produces a source absorber with the SAME
installed endpoint. -/
theorem ePost_rawAbsorber {side : Fin 4}
    (six : R5StarRawCbp.SixBitCorrect side)
    (quotient : R5StarRawCbp.Reachable side → Fin 2904)
    (rows : R5StarRawCbp.RowsAgree side quotient)
    (header : (quotient (R5StarRawCbp.headerRef side .select)).val = 3)
    {odd : Bool} {finish : Nat} (actual : EPost side odd finish) :
    ∃ last : R5StarRawCbp.Reachable side, RawAbsorber last.val ∧ (quotient last).val = finish := by
  obtain ⟨state,outputE,⟨input,output,before,residue⟩,ending⟩ := actual
  obtain ⟨effects,middle,rawBefore,hmiddle⟩ :=
    path_lift quotient rows odd before (R5StarRawCbp.headerRef side .select) header
  obtain ⟨effectsE,last,rawEnding,hlast⟩ :=
    path_lift quotient rows odd ending middle hmiddle
  exact ⟨last,raw_select_end_classification six rawBefore residue rawEnding,hlast⟩

/-- The three activated source absorbers have exactly the three named
installed images; no other-stage HALT merging is asserted. -/
theorem rawAbsorber_image {side : Fin 4}
    (six : R5StarRawCbp.SixBitCorrect side) (live : InstalledCbp.LiveKeyTables)
    (quotient : R5StarRawCbp.Reachable side → Fin 2904)
    (rows : R5StarRawCbp.RowsAgree side quotient)
    (keys : R5StarRawCbp.KeysAgree side quotient)
    (header : (quotient (R5StarRawCbp.headerRef side .select)).val = 3)
    (state : R5StarRawCbp.Reachable side) (absorber : RawAbsorber state.val) :
    InstalledCbp.EState (quotient state).val := by
  apply (eState_iff live _).mpr
  rcases absorber with bad | halt | align
  · exact Or.inr (Or.inl (bad_image_of_eq quotient rows header state bad))
  · exact Or.inl (select_halt_image six live quotient rows keys header state halt)
  · exact Or.inr (Or.inr (align_image live quotient keys state .select align))

/-- The paper's complete C6 contract on all installed sides/parities.
Six-bit source correctness is the independently proved closed producer.
Only the existing C2 quotient and C4 key ABI remain hypotheses. -/
theorem residueAbsorption (correspondence : R5StarRawCbp.QuotientCorrespondence)
    (live : InstalledCbp.LiveKeyTables) : InstalledCbp.ResidueAbsorption := by
  intro side odd
  obtain ⟨quotient,_,headers,_,_,rows,keys⟩ := correspondence side
  have header : (quotient (R5StarRawCbp.headerRef side .select)).val = 3 := headers .select
  have six := R5StarRawCbpCorrect.six_bit_correct side
  have posts := absorber_posts live quotient rows header odd
  have namedPost : ∀ finish, InstalledCbp.EState finish → EPost side odd finish := by
    intro finish named
    rcases (eState_iff live finish).mp named with rfl | rfl | rfl
    · exact posts.2.1
    · exact posts.1
    · exact posts.2.2
  refine ⟨?_,?_,?_⟩
  · intro finish
    constructor
    · intro actual
      obtain ⟨last,absorber,himage⟩ := ePost_rawAbsorber six quotient rows header actual
      simpa only [himage] using rawAbsorber_image six live quotient rows keys header last absorber
    · exact namedPost finish
  · intro state _ named read
    obtain ⟨last,absorber,himage⟩ :=
      ePost_rawAbsorber six quotient rows header (namedPost state named)
    simpa only [himage] using rawAbsorber_options quotient rows last absorber odd read
  · intro source target named
    rcases named with rfl | rfl | rfl <;> simp [R5TakePrime.SemTake]

#print axioms evenTable
#print axioms evenTable_data
#print axioms evenTable_start
#print axioms header_bad
#print axioms even_treeOK
#print axioms end_row0
#print axioms end_row1
#print axioms end_row2
#print axioms end_row3
#print axioms end_row4
#print axioms end_row5
#print axioms nameFromPositive_some
#print axioms halt_name
#print axioms bad_name
#print axioms end_path
#print axioms path_append
#print axioms scan_path
#print axioms minimalContent
#print axioms minimalMarks
#print axioms minimalBody
#print axioms minimalOutput
#print axioms untaken
#print axioms minimalPairs
#print axioms minimal_framed
#print axioms minimal_grammar
#print axioms minimal_alphabet
#print axioms minimal_source
#print axioms actBitsF_length
#print axioms encoding_mod
#print axioms minimal_residue
#print axioms untaken_code
#print axioms minimal_scan
#print axioms minimal_A1
#print axioms rawPath_reach
#print axioms rawPath_project
#print axioms path_lift
#print axioms badRef
#print axioms bad_image
#print axioms RawAligned
#print axioms rawEdge_aligned
#print axioms rawPath_aligned
#print axioms prefix_empty_of_residue
#print axioms SelectReceipt
#print axioms SelectPhaseReceipt
#print axioms SelectNextReceipt
#print axioms select_b_end_receipt
#print axioms select_choices_receipt
#print axioms select_options_receipt
#print axioms select_end_options
#print axioms SelectSafe
#print axioms rawEdge_selectSafe
#print axioms rawPath_selectSafe
#print axioms raw_bad_constant
#print axioms raw_terminal_constant
#print axioms RawAbsorber
#print axioms raw_end_classify
#print axioms raw_select_end_classification
#print axioms array_some_lt
#print axioms align_image
#print axioms bad_image_of_eq
#print axioms select_halt_activation
#print axioms select_halt_image
#print axioms rawAbsorber_edge
#print axioms installed_opts_cases
#print axioms installed_optsFun
#print axioms rawAbsorber_options
#print axioms name_index_injective
#print axioms eState_iff
#print axioms takenContent
#print axioms takenMarks
#print axioms takenBody
#print axioms takenOutput
#print axioms takenState
#print axioms takenPairs
#print axioms taken_framed
#print axioms taken_grammar
#print axioms taken_alphabet
#print axioms taken_source
#print axioms taken_code
#print axioms taken_residue
#print axioms taken_scan
#print axioms taken_A1
#print axioms scan_bound
#print axioms taken_end_path
#print axioms EPost
#print axioms ePost_parity
#print axioms copy_path
#print axioms absorber_posts
#print axioms ePost_rawAbsorber
#print axioms rawAbsorber_image
#print axioms residueAbsorption
#check @residueAbsorption
#check @minimal_A1
#check @end_path
end Tile.Section4.Round3.R5StarCbpResidue
