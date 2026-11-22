/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.ReadCover
import Tile.Construction.Select.ExitCapCover
import Tile.Construction.Select.StopCover
import Tile.Construction.Select.PhaseZeroParentCover

set_option autoImplicit false
namespace Tile.Construction.Select.EntryRecipeCover
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource
noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length=1}
variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The immediate raw predecessor of an actual SELECT entry is its
literal last CD move; that exact earlier registration is the writer. -/
theorem select_parent_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : SelectStationRole) (choice : Option EntryRef)
    (registered : reg.source=.selectStation after choice)
    (entry : IsEntry reg.source) :
    Nonempty (SourceCover (prevOf T c hc)
      (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)
      ⟨.parent,after.frame.place (pos (-1) 1 0)⟩) := by
  have first : after.column.val=0 ∧ after.slot.val=0 := by
    simpa only [registered,IsEntry] using entry
  cases href : (raw.parent c).atom.ref with
  | seed a =>
    have hi := hedge.2.1 a href
    rw [registered] at hi
    exact (hi : False).elim
  | birth m =>
    obtain ⟨parent,hp,_,edge⟩ := hedge.2.2 m href
    rw [registered] at edge
    generalize hps : (prevOf T c hc parent hp).source=ps at edge
    cases edge with
    | receiverSelect context index _ last word side parity frame column slot =>
      have site : ((context.cdMoves hcode hseed).get index).1 =
          after.frame.place (pos (-1) 1 0) := by
        rw [frame]
        exact Tile.Construction.Tower.PredSeams.cdSelectSeam context index last
      let recipe : Recipe code hcode hseed
          (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)
          ⟨.parent,after.frame.place (pos (-1) 1 0)⟩ :=
        .selectReceiver context _ _ (.cd index) last word side parity frame site
      refine ⟨{recipe := recipe,writer := ?_,auxiliary := ?_}⟩
      · intro source eq
        change some (AuthSource.receiver context (.cd index))=some source at eq
        cases eq
        exact ⟨parent,hp,hps⟩
      · intro source member
        change source∈[] at member
        simp only [List.not_mem_nil] at member
    | selectStation before _ oldChoice newChoice edge choiceStep =>
      obtain ⟨_,_,_,_,advance⟩ := Tile.Construction.Invariant.SourceAncestry.stationEdge_facts edge
      rcases advance with ⟨slot,_⟩ | ⟨_,nextColumn,_⟩ <;> omega

/-- The exact indexed parent need of the unchanged SELECT strip. -/
theorem select_parent_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : SelectStationRole) (choice : Option EntryRef)
    (registered : reg.source=.selectStation after choice)
    (entry : IsEntry reg.source)
    (i : Fin (needs hcode hseed
      (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)).length)
    (kind : ((needs hcode hseed
      (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)).get i).kind=.parent) :
    Nonempty (SourceCover (prevOf T c hc)
      (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)
      ((needs hcode hseed
        (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)).get i)) := by
  have member := List.get_mem (needs hcode hseed
    (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)) i
  have inStrip : (needs hcode hseed
      (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)).get i ∈
        strip after.word after.frame := by simpa only [needs] using member
  rw [Tile.Construction.Select.PhaseZeroParentCover.strip_parent_eq _ _ inStrip kind]
  exact select_parent_cover T c hc reg hedge after choice registered entry

/-- The five original strip tags exclude receiver-cut needs. -/
theorem strip_not_cut (word : WordVersion) (frame : NativeFrame) {need : Need}
    (member : need∈strip word frame) : need.kind≠.cut := by
  intro kind
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column,_,here⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl <;> cases kind
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl <;> cases kind

/-- All five needs of every actual SELECT entry have exact earlier
source recipes, with no writer or completion premise. -/
theorem select_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : SelectStationRole) (choice : Option EntryRef)
    (registered : reg.source=.selectStation after choice)
    (entry : IsEntry reg.source)
    (i : Fin (needs hcode hseed
      (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)).length) :
    Nonempty (SourceCover (prevOf T c hc)
      (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)
      ((needs hcode hseed
        (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)).get i)) := by
  cases kind : ((needs hcode hseed
      (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)).get i).kind with
  | read column bit =>
    exact Tile.Construction.Select.ReadCover.select_read_branch T c hc reg hedge after choice
        registered entry i
      column bit kind
  | exit column final =>
    exact Tile.Construction.Select.ExitCapCover.select_exit_cap_branch T c hc reg hedge after choice
      registered entry i (by rw [kind]; trivial)
  | cap =>
    exact Tile.Construction.Select.ExitCapCover.select_exit_cap_branch T c hc reg hedge after choice
      registered entry i (by rw [kind]; trivial)
  | stop =>
    exact Tile.Construction.Select.StopCover.select_stop_branch T c hc reg hedge after choice
        registered entry i kind
  | parent => exact select_parent_branch T c hc reg hedge after choice registered entry i kind
  | cut =>
    have member := List.get_mem (needs hcode hseed
      (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)) i
    have inStrip : (needs hcode hseed
        (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)).get i ∈
          strip after.word after.frame := by simpa only [needs] using member
    exact False.elim (strip_not_cut _ _ inStrip kind)

/-- The complete SELECT family in the original EntryRecipeCover binders.
The source role is recovered from the actual stage and entry proofs. -/
theorem select_family_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (entry : IsEntry reg.source) (data : SelectStage)
    (hstage : stage reg.source=some (.select data))
    (i : Fin (needs hcode hseed (.select data)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.select data)
      ((needs hcode hseed (.select data)).get i)) := by
  cases registered : reg.source with
  | selectStation after choice =>
    have hd : (⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩ :
        SelectStage)=data := by
      simpa only [registered,stage,Option.some.injEq,Stage.select.injEq] using hstage
    subst data
    exact select_entry_cover T c hc reg hedge after choice registered entry i
  | selectReturn after choice => simp only [registered,IsEntry] at entry
  | receiver context role => cases role <;> simp [registered,stage] at hstage
  | dispatch after =>
    rw [registered,stage_dispatch] at hstage
    cases hs : after.source <;> simp [hs,dStage] at hstage
  | outgoing after => simp [registered,stage] at hstage

#check @select_family_cover
#print axioms select_parent_cover
#print axioms select_parent_branch
#print axioms select_entry_cover
#print axioms select_family_cover

end
end Tile.Construction.Select.EntryRecipeCover
