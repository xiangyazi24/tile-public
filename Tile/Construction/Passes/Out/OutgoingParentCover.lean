/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Actual outgoing entry parent SourceCover from an earlier draft: checkpoint15, source pin6a53cdd60e.
Verified by the designated CHECK: EXIT0, errors0, sorry0,7.80s;
all six printed axiom lists contain only standard axioms.
The actual strictly earlier raw parent is both writer and auxiliary,
retaining either its completed outgoing handoff or actual FAN bay gate.
Only the parent-tagged kind is covered; other outgoing needs remain separate.
-/
import Tile.Construction.Passes.Cbp.MaterialStep

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingParentCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- Every outgoing entry, including LIFT1 and COPY, has source index zero. -/
theorem outgoing_entry_index (after : Occurrence)
    (entry : IsEntry (AuthSource.outgoing (code := code) (hcode := hcode)
      (hseed := hseed) after)) : after.index.val = 0 := by
  rcases after with ⟨ref, parent, source, frame, frame_eq, word, index, choice, choice_eq⟩
  change index.val = 0
  cases source <;> simp only [IsEntry] at entry <;> omega

/-- An ordinary piece join cannot enter a whole outgoing stage. Its
station targets increase the column; its other targets are not entries. -/
theorem outgoing_join_not_entry (after : Occurrence) (source : SourcePiece)
    (entry : IsEntry (AuthSource.outgoing (code := code) (hcode := hcode)
      (hseed := hseed) after)) (join : PieceJoin source after.source) : False := by
  cases hs : after.source <;> simp only [IsEntry, hs] at entry <;>
    rw [hs] at join <;> cases join <;> omega

/-- The source graph into an outgoing entry retains the actual previous
handoff target and last index; serial/pending/local joins are impossible. -/
theorem outgoing_entry_handoff {before after : Occurrence}
    (entry : IsEntry (AuthSource.outgoing (code := code) (hcode := hcode)
      (hseed := hseed) after)) (edge : SourceSuccessor before after) :
    before.source.handoff before.frame =
        some (.outgoing after.source.context after.frame) ∧
      before.index.val + 1 = (before.source.moves before.frame.turn).length := by
  have first := outgoing_entry_index after entry
  rcases edge.graph with ⟨source, frame, index, choice⟩ |
      ⟨frame, index, refinement, choice⟩ | ⟨join, frame, last, first', choice⟩ |
      ⟨target, last, first', choice⟩
  · omega
  · omega
  · exact (outgoing_join_not_entry after before.source entry join).elim
  · exact ⟨target, last⟩

/-- All outgoing entry producers reduce to the same exact strip parent
coordinate. This uses only the existing source-origin definitions. -/
theorem outgoing_entry_parent_position (after : Occurrence)
    (entry : IsEntry (AuthSource.outgoing (code := code) (hcode := hcode)
      (hseed := hseed) after)) :
    after.predecessorPosition = after.frame.place (pos (-1) 1 0) := by
  have first := outgoing_entry_index after entry
  unfold Occurrence.predecessorPosition Occurrence.predecessorLocal
  rw [dif_pos first]
  congr 1
  cases hs : after.source <;> simp only [IsEntry, hs] at entry <;>
    simp only [hs, SourcePiece.producer]
  all_goals
    obtain ⟨firstColumn, _⟩ := entry
    rw [firstColumn]
    funext axis
    simp [columnOrigin, stationOrigin, cbpStationOrigin, Position.translate]

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The literal parent need at an actual outgoing entry has the actual
earlier raw parent as both writer and auxiliary. The recipe retains all
source context/frame/handoff data of that same actual parent. -/
theorem outgoing_parent_cover {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Occurrence) (registered : reg.source = .outgoing after)
    (entry : IsEntry reg.source) :
    Nonempty (SourceCover prev (.outgoing after.source.context after.frame)
      ⟨.parent, after.frame.place (pos (-1) 1 0)⟩) := by
  have entry' : IsEntry (AuthSource.outgoing (code := code) (hcode := hcode)
      (hseed := hseed) after) := registered ▸ entry
  have entrySite := outgoing_entry_parent_position after entry'
  cases href : (raw.parent c).atom.ref with
  | seed a =>
    have hi := edgeData.2.1 a href
    rw [registered] at hi
    exact (hi : False).elim
  | birth m =>
    obtain ⟨parent, hp, _, edge⟩ := edgeData.2.2 m href
    rw [registered] at edge
    generalize hps : (prev parent hp).source = ps at edge
    cases edge with
    | outgoing before _ successor =>
      obtain ⟨target, last⟩ := outgoing_entry_handoff entry' successor
      let recipe : Recipe code hcode hseed (.outgoing after.source.context after.frame)
          ⟨.parent, after.frame.place (pos (-1) 1 0)⟩ :=
        .outgoing after.source.context after.frame _ before before target last rfl rfl
          (successor.position.trans entrySite)
      refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
      · intro s hs
        change some (AuthSource.outgoing before) = some s at hs
        cases hs
        exact ⟨parent, hp, hps⟩
      · intro s hs
        change s ∈ [AuthSource.outgoing before] at hs
        simp only [List.mem_singleton] at hs
        subst s
        exact ⟨parent, hp, hps⟩
    | dispatchOutgoing before _ successor =>
      have join := successor.graph
      unfold Dispatch.OutgoingJoin at join
      split at join
      next root live bay word side odd column trace parentSource childSource =>
        obtain ⟨wordEq, sideEq, oddEq, _, _, frameEq, _, _⟩ := join
        have contextWord : after.source.context.word = root.bayWord bay before.parent := by
          rw [childSource]
          exact wordEq
        have contextKind : after.source.context.kind = .out root.side (!root.fanParity) := by
          rw [childSource]
          change RunKind.out side odd = _
          rw [sideEq, oddEq]
        have allowed : FanWriter root before.source := by
          simp only [parentSource, FanWriter]
        let recipe : Recipe code hcode hseed (.outgoing after.source.context after.frame)
            ⟨.parent, after.frame.place (pos (-1) 1 0)⟩ :=
          .fanOutgoing after.source.context after.frame _ before before root live bay
            parentSource contextWord contextKind frameEq allowed
            (successor.position.trans entrySite)
        refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
        · intro s hs
          change some (AuthSource.dispatch before) = some s at hs
          cases hs
          exact ⟨parent, hp, hps⟩
        · intro s hs
          change s ∈ [AuthSource.dispatch before] at hs
          simp only [List.mem_singleton] at hs
          subst s
          exact ⟨parent, hp, hps⟩
      · exact join.elim

/-- The parent-tagged obligation in the existing strip is literal; this
small list inversion uses the accepted cp01/cp04 simp-list normalization. -/
private theorem strip_parent_eq (word : WordVersion) (frame : NativeFrame)
    {need : Need} (member : need ∈ strip word frame) (kind : need.kind = .parent) :
    need = ⟨.parent, frame.place (pos (-1) 1 0)⟩ := by
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl <;> cases kind
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · cases kind
    · cases kind
    · rfl

/-- Exact-index parent branch for every actual outgoing entry. -/
theorem outgoing_parent_branch {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Occurrence) (registered : reg.source = .outgoing after)
    (entry : IsEntry reg.source)
    (i : Fin (needs hcode hseed (.outgoing after.source.context after.frame)).length)
    (kind : ((needs hcode hseed (.outgoing after.source.context after.frame)).get i).kind =
      .parent) :
    Nonempty (SourceCover prev (.outgoing after.source.context after.frame)
      ((needs hcode hseed (.outgoing after.source.context after.frame)).get i)) := by
  have member : (needs hcode hseed (.outgoing after.source.context after.frame)).get i ∈
      needs hcode hseed (.outgoing after.source.context after.frame) :=
    List.mem_iff_get.mpr ⟨i, rfl⟩
  have inStrip : (needs hcode hseed (.outgoing after.source.context after.frame)).get i ∈
      strip after.source.context.word after.frame := by
    simpa only [needs] using member
  rw [strip_parent_eq _ _ inStrip kind]
  exact outgoing_parent_cover prev reg edgeData after registered entry

#print axioms outgoing_entry_index
#print axioms outgoing_join_not_entry
#print axioms outgoing_entry_handoff
#print axioms outgoing_entry_parent_position
#check @outgoing_parent_branch
#print axioms outgoing_parent_cover
#print axioms outgoing_parent_branch

end Tile.Construction.Passes.Out.OutgoingParentCover
