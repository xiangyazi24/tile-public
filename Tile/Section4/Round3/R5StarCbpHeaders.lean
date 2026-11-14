/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarCbpResidue
public import Tile.Section4.Round3.R5TakePrimeRecognition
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


/-! C5 on the installed CBP quotient. Every named TAKE row has a reachable
raw preimage; the actual raw stage/effect forces its origin to be SELECT.
Only four fixed option rows and their six names are inspected. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarCbpHeaders
open Tile.Section4.U4
open Tile.Section4.Round3.PassDriverSelect
open R5StarRawCbp
open R5StarOutgoingSource (cbpData)
open R5StarStaticContracts
open R5StarCbpResidue (even_treeOK nameFromPositive_some rawPath_project path_lift)

/-- The four literal TAKE rows of the common source-name ABI. -/
theorem take_row0 (side : Fin 4) :
    (cbpData side false).opts 4 false = [(false,1737),(true,1430)] := by
  rw [← SelectTraceTable.optsT_eq _ (even_treeOK side)]
  fin_cases side <;> decide +kernel

theorem take_row1 (side : Fin 4) :
    (cbpData side false).opts 5 false = [(false,2312),(true,58)] := by
  rw [← SelectTraceTable.optsT_eq _ (even_treeOK side)]
  fin_cases side <;> decide +kernel

theorem take_row1666 (side : Fin 4) :
    (cbpData side false).opts 745 false = [(true,1430)] := by
  rw [← SelectTraceTable.optsT_eq _ (even_treeOK side)]
  fin_cases side <;> decide +kernel

theorem take_row2357 (side : Fin 4) :
    (cbpData side false).opts 1513 false = [(true,58)] := by
  rw [← SelectTraceTable.optsT_eq _ (even_treeOK side)]
  fin_cases side <;> decide +kernel

/-- These optional names project the existing common array, without
constructing a second state numbering or computing a header closure. -/
theorem name_q0 : InstalledCbp.name 4 = some (.q 0) := by
  rw [InstalledCbp.name,← SelectPrefixNames.fastName_eq]
  rfl

theorem name_q1 : InstalledCbp.name 5 = some (.q 1) := by
  rw [InstalledCbp.name,← SelectPrefixNames.fastName_eq]
  exact nameFromPositive_some FamilySelectSpelling.stationPositiveQOrder 5 0
    (by decide) (by decide +kernel)

theorem name_q1666 : InstalledCbp.name 745 = some (.q 1666) := by
  rw [InstalledCbp.name,← SelectPrefixNames.fastName_eq]
  exact nameFromPositive_some FamilySelectSpelling.stationPositiveQOrder 745 1665
    (by decide) (by decide +kernel)

theorem name_q2357 : InstalledCbp.name 1513 = some (.q 2357) := by
  rw [InstalledCbp.name,← SelectPrefixNames.fastName_eq]
  exact nameFromPositive_some FamilySelectSpelling.stationPositiveQOrder 1513 2356
    (by decide) (by decide +kernel)

theorem name_q2282 : InstalledCbp.name 1430 = some (.q 2282) := by
  rw [InstalledCbp.name,← SelectPrefixNames.fastName_eq]
  exact nameFromPositive_some FamilySelectSpelling.stationPositiveQOrder 1430 2281
    (by decide) (by decide +kernel)

theorem name_q1046 : InstalledCbp.name 58 = some (.q 1046) := by
  rw [InstalledCbp.name,← SelectPrefixNames.fastName_eq]
  exact nameFromPositive_some FamilySelectSpelling.stationPositiveQOrder 58 1045
    (by decide) (by decide +kernel)

/-- Each of the four semantic pairs has an actual installed option.
Header reachability is proved below, rather than assumed here. -/
theorem semTake_row (side : Fin 4) (source target : InstalledCbp.Name)
    (semantic : R5TakePrime.SemTake source target) :
    ∃ state next : Nat, state < 2904 ∧ InstalledCbp.name state = some source ∧
      InstalledCbp.name next = some target ∧
      (true,next) ∈ (cbpData side false).opts state false := by
  rcases semantic with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨4,1430,by decide,name_q0,name_q2282,by rw [take_row0]; simp⟩
  · exact ⟨5,58,by decide,name_q1,name_q1046,by rw [take_row1]; simp⟩
  · exact ⟨745,1430,by decide,name_q1666,name_q2282,by rw [take_row1666]; simp⟩
  · exact ⟨1513,58,by decide,name_q2357,name_q1046,by rw [take_row2357]; simp⟩

/-- The original stage label is retained until a path enters shared BAD.
The BAD case has no TAKE edge and does not acquire a new stage label. -/
def AtStage (origin : InstalledCbp.Header) : RawState → Prop
  | .header stage | .q stage _ _ | .terminal stage _ => stage = origin
  | .bad => True

theorem rawEdge_stage {side : Fin 4} {origin : InstalledCbp.Header}
    {state next : RawState} {read written : Bool} {effect : Effect}
    (edge : RawEdge side state read written next effect) (prior : AtStage origin state) :
    AtStage origin next := by
  cases edge with
  | headerFalse => trivial
  | headerTrue => exact prior
  | terminal => exact prior
  | bad => trivial
  | missing => trivial
  | prefixStep => exact prior
  | @complete stage phase seen read input output next effect last candidate =>
    cases next <;> exact prior

theorem rawPath_stage {side : Fin 4} {origin : InstalledCbp.Header}
    {state finish : RawState} {input output : List Bool} {effects : List Effect}
    (path : RawPath side state input output effects finish) :
    AtStage origin state → AtStage origin finish := by
  induction path with
  | nil => exact id
  | cons edge tail ih => exact fun prior => ih (rawEdge_stage edge prior)

/-- Every raw TAKE edge starts in SELECT. Non-SELECT source options have
plain effects, and headers, terminal loops, missing cases and BAD are plain. -/
theorem rawEdge_take_source {side : Fin 4} {state next : RawState}
    {read written : Bool} {effect : Effect}
    (edge : RawEdge side state read written next effect) (event_eq : effect = .take) :
    ∃ (phase : Phase .select) (seen : Prefix), state = .q .select phase seen := by
  cases edge with
  | headerFalse => cases event_eq
  | headerTrue => cases event_eq
  | terminal => cases event_eq
  | bad => cases event_eq
  | missing => cases event_eq
  | complete => cases event_eq
  | @prefixStep stage phase seen read input output next effect proper candidate =>
    cases stage
    case select => exact ⟨phase,seen,rfl⟩
    all_goals
      have plain := R5StarRawCbpCorrect.sourceOption_effect side phase input output next effect
        candidate.2.1
      simp only [sourceEffect] at plain
      rw [plain] at event_eq
      simp at event_eq

/-- An actual TAKE after a header-origin path identifies that header as
SELECT, without a canonical word, successful completion or state census. -/
theorem raw_take_origin {side : Fin 4} {origin : InstalledCbp.Header}
    {state next : RawState} {input output : List Bool} {effects : List Effect}
    {read written : Bool}
    (before : RawPath side (.header origin) input output effects state)
    (edge : RawEdge side state read written next .take) : origin = .select := by
  have tagged := rawPath_stage before (show AtStage origin (.header origin) from rfl)
  obtain ⟨phase,seen,same⟩ := rawEdge_take_source edge rfl
  rw [same] at tagged
  change InstalledCbp.Header.select = origin at tagged
  exact tagged.symm

/-- Append one observed raw edge, preserving both bit histories and effects. -/
theorem rawPath_snoc {side : Fin 4} {start middle finish : RawState}
    {input output : List Bool} {effects : List Effect} {read written : Bool} {effect : Effect}
    (path : RawPath side start input output effects middle)
    (edge : RawEdge side middle read written finish effect) :
    RawPath side start (input ++ [read]) (output ++ [written]) (effects ++ [effect]) finish := by
  induction path with
  | nil => exact .cons edge (.nil finish)
  | cons first tail ih => exact .cons first (ih edge)

/-- RawReach is generated from actual headers. Its witness retains a
finite header-origin path, rather than only a reachable-state label. -/
theorem rawReach_origin {side : Fin 4} {state : RawState} (reachable : RawReach side state) :
    ∃ (header : InstalledCbp.Header) (input output : List Bool) (effects : List Effect),
      RawPath side (.header header) input output effects state := by
  induction reachable with
  | header stage => exact ⟨stage,[],[],[],.nil _⟩
  | next prior edge ih =>
    obtain ⟨stage,input,output,effects,path⟩ := ih
    exact ⟨stage,_,_,_,rawPath_snoc path edge⟩

/-- An actual named TAKE reachable from any installed header has SELECT
as its header and one of the four exact semantic name pairs. -/
theorem reachableTake_only_select {side : Fin 4}
    (quotient : Reachable side → Fin 2904) (rows : RowsAgree side quotient)
    (headers : ∀ header, (quotient (headerRef side header)).val = header.index)
    (odd : Bool) (header : InstalledCbp.Header) (source target : InstalledCbp.Name)
    (actual : InstalledCbp.ReachableTake side odd header source target) :
    header = .select ∧ R5TakePrime.SemTake source target := by
  obtain ⟨state,next,read,written,⟨input,output,before⟩,edge,named,hs,ht⟩ := actual
  obtain ⟨effects,middle,rawBefore,hmiddle⟩ :=
    path_lift quotient rows odd before (headerRef side header) (headers header)
  have option : (written,next) ∈ (cbpData side odd).opts (quotient middle).val read := by
    simpa only [hmiddle,InstalledCbp.Edge] using edge
  have event : Effect.take = installedEffect (quotient middle).val read written next := by
    simp only [installedEffect,hmiddle,named,if_true]
  obtain ⟨last,rawEdge,_⟩ := (rows odd middle read written next .take).mpr ⟨option,event⟩
  exact ⟨raw_take_origin rawBefore rawEdge,
    ((SelectPrefixEffect.namedTakeB_spec state next read written source target hs ht).mp named).2.2⟩

/-- Surjectivity supplies a reachable preimage of an actual TAKE row.
Its TAKE effect then forces its recovered origin to be SELECT; only AFTER
that argument is its path projected to the requested installed parity. -/
theorem semanticTake_select_reachable {side : Fin 4}
    (quotient : Reachable side → Fin 2904)
    (surjective : ∀ index : Fin 2904, ∃ state, quotient state = index)
    (rows : RowsAgree side quotient)
    (headers : ∀ header, (quotient (headerRef side header)).val = header.index)
    (odd : Bool) (source target : InstalledCbp.Name)
    (semantic : R5TakePrime.SemTake source target) :
    InstalledCbp.ReachableTake side odd .select source target := by
  obtain ⟨state,next,bound,hs,ht,option⟩ := semTake_row side source target semantic
  have named : SelectPrefixEffect.namedTakeB state false true next = true :=
    (SelectPrefixEffect.namedTakeB_spec state next false true source target hs ht).mpr
      ⟨rfl,rfl,semantic⟩
  obtain ⟨middle,hmiddleFin⟩ := surjective ⟨state,bound⟩
  have hmiddle : (quotient middle).val = state := congrArg Fin.val hmiddleFin
  have option' : (true,next) ∈ (cbpData side false).opts (quotient middle).val false := by
    simpa only [hmiddle] using option
  have event : Effect.take = installedEffect (quotient middle).val false true next := by
    simp only [installedEffect,hmiddle,named,if_true]
  obtain ⟨last,rawEdge,hlast⟩ := (rows false middle false true next .take).mpr ⟨option',event⟩
  obtain ⟨origin,input,output,effects,before⟩ := rawReach_origin middle.property
  have origin_eq := raw_take_origin before rawEdge
  subst origin
  have projected := rawPath_project quotient rows odd before (RawReach.header .select)
  change InstalledCbp.Path side odd (quotient (headerRef side .select)).val
    input output (quotient middle).val at projected
  have reachable : InstalledCbp.Reach side odd .select state := by
    refine ⟨input,output,?_⟩
    simpa only [headers .select,InstalledCbp.Header.index,hmiddle] using projected
  have edge := (rows odd middle false true next .take).mp ⟨last,rawEdge,hlast⟩
  refine ⟨state,next,false,true,reachable,?_,named,hs,ht⟩
  simpa only [InstalledCbp.Edge,hmiddle] using edge.1

/-- C5 for all four headers, all sides and both installed parities.
Only the already open fixed C2 quotient consequence is required. -/
theorem headerClosures (correspondence : QuotientCorrespondence) : InstalledCbp.HeaderClosures := by
  intro side odd header source target
  obtain ⟨quotient,surjective,headers,_,_,rows,_⟩ := correspondence side
  constructor
  · exact reachableTake_only_select quotient rows headers odd header source target
  · rintro ⟨rfl,semantic⟩
    exact semanticTake_select_reachable quotient surjective rows headers odd source target semantic

#print axioms take_row0
#print axioms take_row1
#print axioms take_row1666
#print axioms take_row2357
#print axioms name_q0
#print axioms name_q1
#print axioms name_q1666
#print axioms name_q2357
#print axioms name_q2282
#print axioms name_q1046
#print axioms semTake_row
#print axioms AtStage
#print axioms rawEdge_stage
#print axioms rawPath_stage
#print axioms rawEdge_take_source
#print axioms raw_take_origin
#print axioms rawPath_snoc
#print axioms rawReach_origin
#print axioms reachableTake_only_select
#print axioms semanticTake_select_reachable
#print axioms headerClosures
#check @headerClosures
#check @semanticTake_select_reachable
end Tile.Section4.Round3.R5StarCbpHeaders
