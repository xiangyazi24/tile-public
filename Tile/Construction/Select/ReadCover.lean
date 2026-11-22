/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Verified by the designated CHECK. Source-derived delta from an earlier draft: result
c90cd63230abb3df7e849e5f428a060e980a39b9. Reuses accepted canonical prerequisite; original embedded
copy is archived, not duplicated. -/
import Tile.Construction.Select.StopCover
import Tile.Construction.Select.OwnClearance
import Tile.Construction.Select.Cube

set_option autoImplicit false

namespace Tile.Construction.Select.Q6IndexedWriters

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The sole edge from Q6 into the later receiver roles is q6Chain,
which retains the actual final column and final source index. -/
theorem receiver_after_q6_step {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (edge : ReceiverEdge before after)
    (past : 1 ≤ (SourceTransport.receiverIndex after).1) :
    (∃ (column : Fin context.original.bits.length)
        (index : Fin (context.q6Moves column).length),
      before = .q6 column index ∧ column.val + 1 = context.original.bits.length ∧
      index.val + 1 = (context.q6Moves column).length) ∨
      1 ≤ (SourceTransport.receiverIndex before).1 := by
  cases edge
  case q6Chain column old current lastColumn last first =>
    exact Or.inl ⟨column, old, rfl, lastColumn, last⟩
  all_goals simp_all [SourceTransport.receiverIndex]

/-- Any actual later receiver role has a real strictly earlier completed
Q6 role of the same whole context. -/
theorem completed_q6_ancestor {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k →
      ∀ (context : ReceiverContext code) (role : ReceiverRole hcode hseed context),
      (T.1 p hp).source = .receiver context role →
      1 ≤ (SourceTransport.receiverIndex role).1 →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
        (column : Fin context.original.bits.length)
        (index : Fin (context.q6Moves column).length),
        (T.1 a (lt_trans ha hp)).source = .receiver context (.q6 column index) ∧
        column.val + 1 = context.original.bits.length ∧
        index.val + 1 = (context.q6Moves column).length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk context role hsource past
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have hi := hseedC a href
      rw [hsource] at hi
      cases role <;> simp only [AuthSource.Initial] at hi
      change (1 : Nat) ≤ 0 at past
      omega
    | birth m =>
      obtain ⟨par, hpp, _, he⟩ := hbirthC m href
      rw [hsource] at he
      generalize hps : (restrict T.1 p hp par hpp).source = ps at he
      cases he with
      | receiver _ before _ edge =>
        rcases receiver_after_q6_step edge past with completed | beforePast
        · obtain ⟨column, index, rfl, lastColumn, last⟩ := completed
          exact ⟨par, hpp, column, index, hps, lastColumn, last⟩
        · obtain ⟨a, ha, column, index, hs, lastColumn, last⟩ :=
            ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl
              context before hps beforePast
          exact ⟨a, lt_trans ha hpp, column, index, hs, lastColumn, last⟩
      | outgoingReceiver =>
        simp_all [SourceTransport.receiverIndex]

/-- Source column/index order is lifted to actual tower registrations,
retaining the exact requested source role rather than only its position. -/
theorem q6_index_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k →
      ∀ (context : ReceiverContext code) (column : Fin context.original.bits.length)
        (index : Fin (context.q6Moves column).length),
      (T.1 p hp).source = .receiver context (.q6 column index) →
      ∀ (targetColumn : Fin context.original.bits.length)
        (targetIndex : Fin (context.q6Moves targetColumn).length),
      (targetColumn.val < column.val ∨
        (targetColumn.val = column.val ∧ targetIndex.val ≤ index.val)) →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p),
        (T.1 a (lt_of_le_of_lt ha hp)).source =
          .receiver context (.q6 targetColumn targetIndex) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk context column index hsource targetColumn targetIndex bound
    by_cases same : targetColumn.val = column.val ∧ targetIndex.val = index.val
    · have equalColumn : targetColumn = column := Fin.ext same.1
      subst targetColumn
      have equalIndex : targetIndex = index := Fin.ext same.2
      subst targetIndex
      exact ⟨p, le_rfl, hsource⟩
    have earlier : targetColumn.val < column.val ∨
        (targetColumn.val = column.val ∧ targetIndex.val < index.val) := by omega
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have hi := hseedC a href
      rw [hsource] at hi
      obtain ⟨_, _, _, _, _, _, _, _, firstColumn, first⟩ := hi
      rcases earlier with before | ⟨sameColumn, before⟩ <;> omega
    | birth m =>
      obtain ⟨par, hpp, _, he⟩ := hbirthC m href
      rw [hsource] at he
      generalize hps : (restrict T.1 p hp par hpp).source = ps at he
      cases he with
      | receiver _ before _ edge =>
        cases edge with
        | q6 col old current next =>
          have previousBound : targetColumn.val < column.val ∨
              (targetColumn.val = column.val ∧ targetIndex.val ≤ old.val) := by omega
          obtain ⟨a, ha, hs⟩ :=
            ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl
              context column old hps targetColumn targetIndex previousBound
          exact ⟨a, le_trans ha (le_of_lt hpp), hs⟩
        | q6Column oldColumn currentColumn old current next last first =>
          have previousBound : targetColumn.val < oldColumn.val ∨
              (targetColumn.val = oldColumn.val ∧ targetIndex.val ≤ old.val) := by
            by_cases less : targetColumn.val < oldColumn.val
            · exact Or.inl less
            · have equal : targetColumn = oldColumn := Fin.ext (by omega)
              subst targetColumn
              exact Or.inr ⟨rfl, by have h := targetIndex.isLt; omega⟩
          obtain ⟨a, ha, hs⟩ :=
            ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl
              context oldColumn old hps targetColumn targetIndex previousBound
          exact ⟨a, le_trans ha (le_of_lt hpp), hs⟩
      | outgoingReceiver gate _ _ _ target last gateRef firstColumn first =>
        rcases earlier with before | ⟨sameColumn, before⟩ <;> omega

/-- Every exact Q6 source role has a genuine earlier registration before
an actual later receiver role, without position injectivity or completion
of a prospective source path. -/
theorem q6_writer_before_receiver {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (context : ReceiverContext code) (role : ReceiverRole hcode hseed context)
    (hsource : (T.1 p hp).source = .receiver context role)
    (past : 1 ≤ (SourceTransport.receiverIndex role).1)
    (targetColumn : Fin context.original.bits.length)
    (targetIndex : Fin (context.q6Moves targetColumn).length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p),
      (T.1 a (lt_trans ha hp)).source =
        .receiver context (.q6 targetColumn targetIndex) := by
  obtain ⟨terminal, ht, column, index, hs, lastColumn, last⟩ :=
    completed_q6_ancestor T _ p hp rfl context role hsource past
  have bound : targetColumn.val < column.val ∨
      (targetColumn.val = column.val ∧ targetIndex.val ≤ index.val) := by
    by_cases less : targetColumn.val < column.val
    · exact Or.inl less
    · have equal : targetColumn = column := Fin.ext (by have h := targetColumn.isLt; omega)
      subst targetColumn
      exact Or.inr ⟨rfl, by have h := targetIndex.isLt; omega⟩
  obtain ⟨a, ha, source⟩ :=
    q6_index_writer T _ terminal (lt_trans ht hp) rfl context column index hs
      targetColumn targetIndex bound
  exact ⟨a, lt_of_le_of_lt ha ht, source⟩

/-- Exact Q6 writers strictly precede the actual CD source retained by a
current SELECT entry. -/
theorem q6_writer_before_cd {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (context : ReceiverContext code) (index : Fin (context.cdMoves hcode hseed).length)
    (hsource : (T.1 p hp).source = .receiver context (.cd index))
    (targetColumn : Fin context.original.bits.length)
    (targetIndex : Fin (context.q6Moves targetColumn).length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p),
      (T.1 a (lt_trans ha hp)).source =
        .receiver context (.q6 targetColumn targetIndex) :=
  q6_writer_before_receiver T p hp context (.cd index) hsource (by change (1 : Nat) ≤ 7; decide)
    targetColumn targetIndex

#check q6_writer_before_cd
#print axioms receiver_after_q6_step
#print axioms completed_q6_ancestor
#print axioms q6_index_writer
#print axioms q6_writer_before_receiver
#print axioms q6_writer_before_cd

end Tile.Construction.Select.Q6IndexedWriters

/-
Verified by the designated CHECK helper fragment. Requires the exact embedded cp20
Tile.Construction.Select.ChainGeometry.select_frame_place prerequisite.
Only existing pinned source APIs and local word/coordinate transport.
-/
namespace Tile.Construction.Select.ReadGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The actual normalization writes one output bit per original bit. -/
theorem workingWord_length (context : ReceiverContext code) :
    context.workingWord.length = context.original.bits.length :=
  Tile.Construction.Select.Cube.q6Run_fst_length .head context.original.bits

theorem selectWord_length_eq_original (context : ReceiverContext code) :
    context.selectWord.bits.length = context.original.bits.length :=
  workingWord_length context

/-- Transport the caller's actual SELECT column, preserving its ordinal. -/
def originalColumn (context : ReceiverContext code)
    (column : Fin context.selectWord.bits.length) : Fin context.original.bits.length :=
  ⟨column.val, by rw [← selectWord_length_eq_original context]; exact column.isLt⟩

/-- The exact normalized read bit is the actual Q6 transition's written bit. -/
theorem selectWord_get (context : ReceiverContext code)
    (column : Fin context.selectWord.bits.length) :
    context.selectWord.bits.get column =
      (Tile.Construction.Prefix.Transition.step (q6StateBefore context.original.bits column.val)
        (context.original.bits.get (originalColumn context column))).1 := by
  have h := Tile.Construction.Select.OwnClearance.q6Run_getD context.original.bits .head
    column.val (originalColumn context column).isLt
  change context.selectWord.bits.getD column.val false =
    (Tile.Construction.Prefix.Transition.step (q6StateBefore context.original.bits column.val)
      (context.original.bits.getD column.val false)).1 at h
  have originalLt : column.val < context.original.bits.length :=
    (originalColumn context column).isLt
  rw [List.getD_eq_getElem _ _ column.isLt,
    List.getD_eq_getElem _ _ originalLt] at h
  simpa only [List.get_eq_getElem, originalColumn] using h

/-- Both actual driver origins recurse with the same literal -32 shift.
This is independent of control, word contents and valid-column arithmetic. -/
theorem q6_driver_origin_eq (n : Nat) :
    Tile.Construction.Prefix.PrefixReader.q6serDriver.origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Position.translate (pos (-32) 0 0)
        (Tile.Construction.Prefix.PrefixReader.q6serDriver.origin n) =
      Position.translate (pos (-32) 0 0)
        ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
    exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem q6_stationOrigin_eq_columnOrigin (length column : Nat) :
    stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver length column =
        columnOrigin length column := by
  simp only [columnOrigin, stationOrigin, q6_driver_origin_eq]

/-- The existing full Q6 store move is at the exact SELECT read-strip site. -/
theorem store_read_site (context : ReceiverContext code)
    (column : Fin context.selectWord.bits.length) :
    (selectStoreMove context (originalColumn context column)).1 =
      (context.selectFrame hcode hseed).place
        (Position.translate (columnOrigin context.selectWord.bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard (context.selectWord.bits.get
              column))) := by
  have origins : stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver
      context.original.bits.length
      (originalColumn context column).val = columnOrigin context.selectWord.bits.length
          column.val := by
    rw [q6_stationOrigin_eq_columnOrigin]
    simpa only [originalColumn] using
      (congrArg (fun length => columnOrigin length column.val)
        (selectWord_length_eq_original context)).symm
  let output : Bool := (Tile.Construction.Prefix.Transition.step
    (q6StateBefore context.original.bits (originalColumn context column).val)
    (context.original.bits.get (originalColumn context column))).1
  have hbit : output = context.selectWord.bits.get column := by
    exact (selectWord_get context column).symm
  calc
    (selectStoreMove context (originalColumn context column)).1 =
        context.place (Position.translate
          (stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver
              context.original.bits.length
            (originalColumn context column).val)
          (pos 2 (if output then 17 else 19) 0)) :=
      selectStoreMove_position context (originalColumn context column)
    _ = context.place (Position.translate
          (columnOrigin context.selectWord.bits.length column.val)
          (pos 2 (if output then 17 else 19) 0)) :=
      congrArg (fun origin : Position 3 => context.place
        (Position.translate origin (pos 2 (if output then 17 else 19) 0))) origins
    _ = context.place (Position.translate
          (columnOrigin context.selectWord.bits.length column.val)
          (pos 2 (if context.selectWord.bits.get column then 17 else 19) 0)) :=
      congrArg (fun bit : Bool => context.place (Position.translate
        (columnOrigin context.selectWord.bits.length column.val)
        (pos 2 (if bit then 17 else 19) 0))) hbit
    _ = (context.selectFrame hcode hseed).place
          (Position.translate (columnOrigin context.selectWord.bits.length column.val)
            (Tile.Construction.Passes.Delay.Driver.readGuard (context.selectWord.bits.get
                column))) := by
      rw [Tile.Construction.Select.ChainGeometry.select_frame_place]
      congr 1
      cases written : context.selectWord.bits.get column <;>
        funext axis <;> fin_cases axis <;>
        simp [Position.translate, Tile.Construction.Passes.Delay.Driver.readGuard, pos,
          Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Merely names the unchanged strip's literal read entry. -/
abbrev readNeed (word : WordVersion) (frame : NativeFrame)
    (column : Fin word.bits.length) : Need :=
  ⟨.read column.val (word.bits.get column),
    frame.place (Position.translate (columnOrigin word.bits.length column.val)
      (Tile.Construction.Passes.Delay.Driver.readGuard (word.bits.get column)))⟩

/-- Exact source index, whole-move lookup and site for that literal SELECT
read. This asserts source membership only; actual earlier registration must
still be supplied by the independent Q6-index chronology theorem. -/
theorem read_source_index (context : ReceiverContext code)
    (column : Fin context.selectWord.bits.length) :
    ∃ index : Fin (context.q6Moves (originalColumn context column)).length,
      selectReceiverWriter (context := context) (hcode := hcode) (hseed := hseed)
        (readNeed context.selectWord (context.selectFrame hcode hseed) column)
        (.q6 (originalColumn context column) index) ∧
      (context.q6Moves (originalColumn context column)).get index =
        selectStoreMove context (originalColumn context column) ∧
      ((context.q6Moves (originalColumn context column)).get index).1 =
        (readNeed context.selectWord (context.selectFrame hcode hseed) column).position := by
  obtain ⟨index, same⟩ := List.mem_iff_get.mp
    (selectStoreMove_mem context (originalColumn context column))
  refine ⟨index, ?_, same, ?_⟩
  · exact ⟨rfl, selectWord_get context column, same⟩
  · rw [same]
    exact store_read_site context column

/-- Assembly-facing form: the exact source column/index with its existing
writer permission and position. Actual earlier registration is not assumed. -/
theorem select_read_source (context : ReceiverContext code)
    (column : Fin context.selectWord.bits.length) :
    ∃ sourceColumn : Fin context.original.bits.length,
      ∃ index : Fin (context.q6Moves sourceColumn).length,
        selectReceiverWriter (context := context) (hcode := hcode) (hseed := hseed)
          (readNeed context.selectWord (context.selectFrame hcode hseed) column)
          (.q6 sourceColumn index) ∧
        ((context.q6Moves sourceColumn).get index).1 =
          (readNeed context.selectWord (context.selectFrame hcode hseed) column).position := by
  obtain ⟨index, allowed, _, site⟩ :=
    read_source_index (hcode := hcode) (hseed := hseed) context column
  exact ⟨originalColumn context column, index, allowed, site⟩

#check read_source_index
#check select_read_source
#print axioms selectWord_get
#print axioms q6_driver_origin_eq
#print axioms store_read_site
#print axioms read_source_index
#print axioms select_read_source

end Tile.Construction.Select.ReadGeometry

/- Verified by the designated CHECK. Actual SELECT read material from its retained CD parent
and the exact earlier Q6 normalized-store column/index registration. -/
namespace Tile.Construction.Select.ReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Select.ReadGeometry

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Transport the literal source lookup by the actual receiverSelect
word/frame equations; no different read site or bit is substituted. -/
theorem select_read_source_transport (context : ReceiverContext code)
    (word : WordVersion) (frame : NativeFrame)
    (word_eq : word = context.selectWord)
    (frame_eq : frame = context.selectFrame hcode hseed)
    (column : Fin word.bits.length) :
    ∃ (sourceColumn : Fin context.original.bits.length)
      (index : Fin (context.q6Moves sourceColumn).length),
      selectReceiverWriter (context := context) (hcode := hcode) (hseed := hseed)
        (readNeed word frame column) (.q6 sourceColumn index) ∧
      ((context.q6Moves sourceColumn).get index).1 = (readNeed word frame column).position := by
  subst word frame
  exact select_read_source (hcode := hcode) (hseed := hseed) context column

/-- Every literal current SELECT read has its exact source store role
registered strictly before the actual CD parent retained by EdgeData. -/
theorem select_read_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : SelectStationRole) (choice : Option EntryRef)
    (registered : reg.source = .selectStation after choice)
    (entry : IsEntry reg.source) (column : Fin after.word.bits.length) :
    Nonempty (SourceCover (prevOf T c hc)
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)
      (readNeed after.word after.frame column)) := by
  have first : after.column.val = 0 ∧ after.slot.val = 0 := by
    simpa only [registered, IsEntry] using entry
  cases href : (raw.parent c).atom.ref with
  | seed a =>
    have hi := edgeData.2.1 a href
    rw [registered] at hi
    exact (hi : False).elim
  | birth m =>
    obtain ⟨parent, hp, _, edge⟩ := edgeData.2.2 m href
    rw [registered] at edge
    generalize hps : (prevOf T c hc parent hp).source = ps at edge
    cases edge with
    | receiverSelect context cdIndex _ last word side parity frame firstColumn firstSlot =>
      obtain ⟨sourceColumn, index, allowed, site⟩ :=
        select_read_source_transport context after.word after.frame word frame column
      obtain ⟨a, ha, hsource⟩ :=
        Tile.Construction.Select.Q6IndexedWriters.q6_writer_before_cd
          T parent (hc ▸ hp) context cdIndex hps sourceColumn index
      have earlier : history.rank a < history.rank c := lt_trans ha hp
      let recipe : Recipe code hcode hseed
          (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)
          (readNeed after.word after.frame column) :=
        .selectReceiver context _ _ (.q6 sourceColumn index) allowed
          word side parity frame site
      refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
      · intro source eq
        change some (AuthSource.receiver context (.q6 sourceColumn index)) = some source at eq
        cases eq
        exact ⟨a, earlier, hsource⟩
      · intro source member
        change source ∈ [] at member
        simp only [List.not_mem_nil] at member
    | selectStation before _ oldChoice newChoice edge choiceStep =>
      obtain ⟨_, _, _, _, advance⟩ := Tile.Construction.Invariant.SourceAncestry.stationEdge_facts
          edge
      rcases advance with ⟨slot, _⟩ | ⟨_, nextColumn, _⟩ <;> omega

/-- A read-tagged member is exactly its literal unchanged strip element. -/
private theorem strip_read_eq (word : WordVersion) (frame : NativeFrame)
    {need : Need} (member : need ∈ strip word frame) (column : Nat) (bit : Bool)
    (kind : need.kind = .read column bit) :
    ∃ sourceColumn : Fin word.bits.length, need = readNeed word frame sourceColumn := by
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨sourceColumn, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact ⟨sourceColumn, rfl⟩
    · cases kind
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> cases kind

/-- The exact requested read-tagged index of the unchanged SELECT needs. -/
theorem select_read_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : SelectStationRole) (choice : Option EntryRef)
    (registered : reg.source = .selectStation after choice)
    (entry : IsEntry reg.source)
    (i : Fin (needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).length)
    (column : Nat) (bit : Bool)
    (kind : ((needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).get i).kind =
      .read column bit) :
    Nonempty (SourceCover (prevOf T c hc)
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)
      ((needs hcode hseed
        (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).get i)) := by
  have member : (needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).get i ∈
      needs hcode hseed
        (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩) :=
    List.mem_iff_get.mpr ⟨i, rfl⟩
  have inStrip : (needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).get i ∈
      strip after.word after.frame := by
    simpa only [needs] using member
  obtain ⟨sourceColumn, same⟩ := strip_read_eq _ _ inStrip column bit kind
  rw [same]
  exact select_read_cover T c hc reg edgeData after choice registered entry sourceColumn

#check @select_read_branch
#print axioms select_read_source_transport
#print axioms select_read_cover
#print axioms select_read_branch

end Tile.Construction.Select.ReadCover
