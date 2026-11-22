/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Verified by the designated CHECK; source-derived scoped result.. Actual requested-index SELECT stop
cover. Source pin: xiangyazi24/tile@6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
Embeds exact frozen cp19 chronology candidate SHA256
40a65c72a4e159d7388b108bb895073e01256cdd547adef18310f54b74c693c2.
The embedded prerequisite is source-reviewed and designated-CHECK accepted.
The designated CHECK verified this aggregate; no added producer premise or new finite stock scan.
-/
import Tile.Construction.Intake.ReceiverCube
import Tile.Construction.Tower.PredSeams
import Tile.Construction.Invariant.SourceAncestry

/-
Verified by the designated CHECK; source-derived scoped result.
Source pin: xiangyazi24/tile@6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
Actual indexed CHAIN source writers before later receiver roles.
No new model, writer/presence premise, stock traversal or resource option.
The designated CHECK verified this embedded helper and its aggregate.
-/
import Tile.Construction.Passes.Cbp.MaterialStep

set_option autoImplicit false

namespace Tile.Construction.Select.ChainSourceWriters

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The existing source ordinal is at least two exactly after CHAIN.
A source edge into this range either starts at its completed CHAIN or
already starts inside the same range. -/
theorem receiver_after_chain_step {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (edge : ReceiverEdge before after)
    (past : 2 ≤ (SourceTransport.receiverIndex after).1) :
    (∃ i : Fin context.chainMoves.length,
      before = .chain i ∧ i.val + 1 = context.chainMoves.length) ∨
      2 ≤ (SourceTransport.receiverIndex before).1 := by
  cases edge <;> simp_all [SourceTransport.receiverIndex]

/-- Every actual later receiver role has an actual strictly earlier
completed CHAIN of the identical whole context. This is rank descent
through the real tower, not a source-list membership-to-birth shortcut. -/
theorem completed_chain_ancestor {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k →
      ∀ (context : ReceiverContext code) (role : ReceiverRole hcode hseed context),
      (T.1 p hp).source = .receiver context role →
      2 ≤ (SourceTransport.receiverIndex role).1 →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
        (i : Fin context.chainMoves.length),
        (T.1 a (lt_trans ha hp)).source = .receiver context (.chain i) ∧
        i.val + 1 = context.chainMoves.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk context role hsource past
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have hi := hseedC a href
      rw [hsource] at hi
      cases role <;> simp_all [AuthSource.Initial, SourceTransport.receiverIndex]
    | birth m =>
      obtain ⟨par, hpp, _, he⟩ := hbirthC m href
      rw [hsource] at he
      generalize hps : (restrict T.1 p hp par hpp).source = ps at he
      cases he with
      | receiver _ before _ edge =>
        rcases receiver_after_chain_step edge past with completed | beforePast
        · obtain ⟨i, rfl, last⟩ := completed
          exact ⟨par, hpp, i, hps, last⟩
        · obtain ⟨a, ha, i, hs, last⟩ :=
            ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl
              context before hps beforePast
          exact ⟨a, lt_trans ha hpp, i, hs, last⟩
      | outgoingReceiver =>
        simp only [SourceTransport.receiverIndex] at past
        omega

/-- Every literal index already traversed by an actual CHAIN role is
registered at or before that role, with the exact same source index. -/
theorem chain_index_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k →
      ∀ (context : ReceiverContext code) (index : Fin context.chainMoves.length),
      (T.1 p hp).source = .receiver context (.chain index) →
      ∀ target : Fin context.chainMoves.length, target.val ≤ index.val →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p),
        (T.1 a (lt_of_le_of_lt ha hp)).source = .receiver context (.chain target) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk context index hsource target le
    by_cases eq : target = index
    · subst target
      exact ⟨p, le_rfl, hsource⟩
    have earlier : target.val < index.val := by
      have ne : target.val ≠ index.val := fun h => eq (Fin.ext h)
      omega
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have hi := hseedC a href
      rw [hsource] at hi
      exact (hi : False).elim
    | birth m =>
      obtain ⟨par, hpp, _, he⟩ := hbirthC m href
      rw [hsource] at he
      generalize hps : (restrict T.1 p hp par hpp).source = ps at he
      cases he with
      | receiver _ before _ edge =>
        cases edge with
        | q6Chain column old current lastColumn last first => omega
        | chain old current next =>
          obtain ⟨a, ha, hs⟩ :=
            ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl
              context old hps target (by omega)
          exact ⟨a, le_trans ha (le_of_lt hpp), hs⟩

/-- All exact CHAIN source indices have actual earlier writers before
any later registered receiver role. Whole context and index are retained. -/
theorem chain_writer_before_receiver {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (context : ReceiverContext code) (role : ReceiverRole hcode hseed context)
    (hsource : (T.1 p hp).source = .receiver context role)
    (past : 2 ≤ (SourceTransport.receiverIndex role).1)
    (target : Fin context.chainMoves.length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p),
      (T.1 a (lt_trans ha hp)).source = .receiver context (.chain target) := by
  obtain ⟨terminal, ht, index, hs, last⟩ :=
    completed_chain_ancestor T _ p hp rfl context role hsource past
  obtain ⟨a, ha, hsourceA⟩ :=
    chain_index_writer T _ terminal (lt_trans ht hp) rfl context index hs target
      (by have bound := target.isLt; omega)
  exact ⟨a, lt_of_le_of_lt ha ht, hsourceA⟩

/-- The actual CD stage needed by SELECT has all of this same receiver's
CHAIN source indices strictly earlier, without any prospective completion. -/
theorem chain_writer_before_cd {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (context : ReceiverContext code) (index : Fin (context.cdMoves hcode hseed).length)
    (hsource : (T.1 p hp).source = .receiver context (.cd index))
    (target : Fin context.chainMoves.length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p),
      (T.1 a (lt_trans ha hp)).source = .receiver context (.chain target) :=
  chain_writer_before_receiver T p hp context (.cd index) hsource (by change (2 : Nat) ≤ 7; decide)
      target

#check chain_writer_before_cd
#print axioms receiver_after_chain_step
#print axioms completed_chain_ancestor
#print axioms chain_index_writer
#print axioms chain_writer_before_receiver
#print axioms chain_writer_before_cd

end Tile.Construction.Select.ChainSourceWriters

/-
Verified by the designated CHECK; source-derived scoped result.. Source-only exact CHAIN component
bookkeeping and SELECT frame transport at xiangyazi24/tile@6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
No Lean invocation, new census, stock scan, decision table or resource option.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.ChainGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Out.OutgoingSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- SELECT's existing affine frame is the original receiver lane frame
shifted up by seventeen. The RET and CD horizontal offsets cancel using
only the source's fixed width inequality. -/
theorem select_frame_place (context : ReceiverContext code) (point : Position 3) :
    (context.selectFrame hcode hseed).place point =
      context.place (Position.translate (pos 0 17 0) point) := by
  rw [← Tile.Construction.Tower.PredSeams.cdPlace_eq_select]
  unfold ReceiverContext.cdPlace ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    ReceiverContext.cdWidth, ReceiverContext.C, Tile.Construction.Intake.ReceiverCube.receiverC_eq,
    Tile.Construction.Intake.ReceiverCube.receiverM_eq,
        Tile.Construction.Intake.ReceiverCube.receiverHeight_eq]
  rw [Tile.Construction.Intake.ReceiverCube.context_centre_at,
    ← Tile.Construction.Intake.ReceiverCube.retLane_eq_retFrame_at code.tiles.length
      (Tile.Construction.Intake.ReceiverCube.hC_r5 code.tiles.length) rfl]
  change context.place (Position.translate
      (Tile.Construction.Prefix.ReaderRetFrame.retBase (Tile.Construction.Model.PayloadScale.r5C
          code.tiles.length)
        (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
      (Position.translate
        (Tile.Construction.Return.CdNativeJ.cdOff (Tile.Construction.Model.PayloadScale.r5C
            code.tiles.length -
          Tile.Construction.Model.PayloadScale.r5M code.tiles.length)) point)) = _
  congr 1
  have widths := Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length
  funext axis
  fin_cases axis <;>
    simp [Tile.Construction.Prefix.ReaderRetFrame.retBase, Tile.Construction.Return.CdNativeJ.cdOff,
        Position.translate,
      pos, Nat.cast_sub widths, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Exact source concatenation, without assuming any placement occurred. -/
theorem route_append (side : Fin 4) (before after :
    List (Tile.Construction.Prefix.Q6serGen.CKind × Int)) :
    Tile.Construction.Prefix.ProbeTailDrivers.routeS side (before ++ after) =
      Tile.Construction.Prefix.ProbeTailDrivers.routeS side before ++
          Tile.Construction.Prefix.ProbeTailDrivers.routeS side after := by
  induction before with
  | nil => rfl
  | cons piece before ih =>
    simp only [List.cons_append, Tile.Construction.Prefix.ProbeTailDrivers.routeS, ih,
        List.append_assoc]

/-- A literal component split and local ordinal determine an actual index
in the unchanged receiver CHAIN source list, retaining the entire move. -/
theorem chain_component_index (context : ReceiverContext code)
    (kind : Tile.Construction.Prefix.Q6serGen.CKind) (column : Int) (ordinal : Nat)
    (before after : List (Tile.Construction.Prefix.Q6serGen.CKind × Int))
    (pieces : receiverChainPieces context = before ++ (kind, column) :: after)
    (move : StringMove)
    (slot : (Tile.Construction.Prefix.ProbeTailDrivers.pmS context.side (kind, column))[ordinal]? =
        some move) :
    ∃ index : Fin context.chainMoves.length,
      chainPieceWriter context kind column ordinal index ∧
        context.chainMoves.get index = (context.place move.1, move.2) := by
  have bound := (List.getElem?_eq_some_iff.mp slot).1
  have atIndex : context.chainMoves[(Tile.Construction.Prefix.ProbeTailDrivers.routeS context.side
      before).length +
      ordinal]? = some (context.place move.1, move.2) := by
    unfold ReceiverContext.chainMoves Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS
    change ((Tile.Construction.Prefix.ProbeTailDrivers.routeS context.side
        (receiverChainPieces context)).map
      (fun m => (context.place m.1, m.2)))[
        (Tile.Construction.Prefix.ProbeTailDrivers.routeS context.side before).length + ordinal]? =
            _
    rw [pieces, route_append]
    simp only [Tile.Construction.Prefix.ProbeTailDrivers.routeS, List.getElem?_map]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left bound, slot]
    rfl
  have fullBound := (List.getElem?_eq_some_iff.mp atIndex).1
  let index : Fin context.chainMoves.length :=
    ⟨(Tile.Construction.Prefix.ProbeTailDrivers.routeS context.side before).length + ordinal,
        fullBound⟩
  have moveEq : context.chainMoves.get index = (context.place move.1, move.2) := by
    rw [List.get_eq_getElem, List.getElem_eq_iff]
    exact atIndex
  exact ⟨index, ⟨before, after, pieces, rfl, move, slot, moveEq⟩, moveEq⟩

/-- The existing CHAIN recursion includes its unique HE component after
all M components. No source-position census is used. -/
theorem mtail_head (n : Nat) :
    ∃ before : List (Tile.Construction.Prefix.Q6serGen.CKind × Int),
      Tile.Construction.Chain.Chain.mtail n = before ++ [(.HE, 1)] := by
  induction n with
  | zero => exact ⟨[(.M, 0)], rfl⟩
  | succ n ih =>
    obtain ⟨before, hbefore⟩ := ih
    exact ⟨(.M, ((n+1 : Nat) : Int)) :: before, by
      simp only [Tile.Construction.Chain.Chain.mtail, hbefore, List.cons_append]⟩

/-- The literal HE component's retained source ordinal 33 is the stop
at (-1,25,4). This is one projection of the existing component list. -/
theorem head_stop_get (side : Fin 4) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.pmS side (.HE, 1)).map Prod.fst)[33]? =
      some (pos (-1) 25 4) := by
  rfl

/-- The exact HE33 writer index and site demanded by SELECT's stop recipe.
No source-word or output-length assumption is needed for this component. -/
theorem select_stop_component (context : ReceiverContext code) :
    ∃ index : Fin context.chainMoves.length,
      chainPieceWriter context .HE 1 33 index ∧
        (context.chainMoves.get index).1 =
          (context.selectFrame hcode hseed).place (pos (-1) 8 4) := by
  obtain ⟨pre, hpre⟩ := mtail_head context.C
  let before : List (Tile.Construction.Prefix.Q6serGen.CKind × Int) :=
    [(.P, (context.C : Int) + 2), (.F, (context.C : Int) + 1)] ++ pre
  let after := Tile.Construction.Chain.Chain.qtail 2 context.C ++
      Tile.Construction.Chain.Chain.wtail context.C context.M
  have pieces : receiverChainPieces context = before ++ (.HE, 1) :: after := by
    dsimp only [receiverChainPieces, before, after]
    rw [hpre]
    simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
  have slot := head_stop_get context.side
  rw [List.getElem?_map] at slot
  cases hslot : (Tile.Construction.Prefix.ProbeTailDrivers.pmS context.side (.HE, 1))[33]? with
  | none => simp only [hslot, Option.map_none, reduceCtorEq] at slot
  | some move =>
    have position : move.1 = pos (-1) 25 4 := by
      simpa only [hslot, Option.map_some, Option.some.injEq] using slot
    obtain ⟨index, writer, moveEq⟩ :=
      chain_component_index context .HE 1 33 before after pieces move hslot
    refine ⟨index, writer, ?_⟩
    rw [moveEq, select_frame_place]
    simp only [position]
    congr 1
    funext axis
    fin_cases axis <;> simp [Position.translate, pos, Matrix.vecHead, Matrix.vecTail]

#print axioms head_stop_get
#print axioms select_stop_component

#print axioms select_frame_place
#print axioms chain_component_index
#print axioms mtail_head

end Tile.Construction.Select.ChainGeometry

/- Verified by the designated CHECK; source-derived scoped result.. Actual SELECT stop assembly from
the retained receiver CD and its exact earlier HE33 source registration. -/
namespace Tile.Construction.Select.StopCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Exact SELECT stop material: actual CHAIN HE33 is strictly before the
actual CD parent of the current SELECT entry. -/
theorem select_stop_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : SelectStationRole) (choice : Option EntryRef)
    (registered : reg.source = .selectStation after choice)
    (entry : IsEntry reg.source) :
    Nonempty (SourceCover (prevOf T c hc)
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)
      ⟨.stop, after.frame.place (pos (-1) 8 4)⟩) := by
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
    | receiverSelect context cdIndex _ last word side parity frame column slot =>
      obtain ⟨target, component, site⟩ :=
        Tile.Construction.Select.ChainGeometry.select_stop_component
          (hcode := hcode) (hseed := hseed) context
      obtain ⟨a, ha, hsource⟩ :=
        Tile.Construction.Select.ChainSourceWriters.chain_writer_before_cd
          T parent (hc ▸ hp) context cdIndex hps target
      have earlier : history.rank a < history.rank c := lt_trans ha hp
      have targetSite : (context.chainMoves.get target).1 =
          after.frame.place (pos (-1) 8 4) := by
        rw [frame]
        exact site
      let recipe : Recipe code hcode hseed
          (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)
          ⟨.stop, after.frame.place (pos (-1) 8 4)⟩ :=
        .selectReceiver context _ _ (.chain target) component word side parity frame targetSite
      refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
      · intro source eq
        change some (AuthSource.receiver context (.chain target)) = some source at eq
        cases eq
        exact ⟨a, earlier, hsource⟩
      · intro source member
        change source ∈ [] at member
        simp only [List.not_mem_nil] at member
    | selectStation before _ oldChoice newChoice edge choiceStep =>
      obtain ⟨_, _, _, _, advance⟩ := Tile.Construction.Invariant.SourceAncestry.stationEdge_facts
          edge
      rcases advance with ⟨slot, _⟩ | ⟨_, nextColumn, _⟩ <;> omega

private theorem strip_stop_eq (word : WordVersion) (frame : NativeFrame)
    {need : Need} (member : need ∈ strip word frame) (kind : need.kind = .stop) :
    need = ⟨.stop, frame.place (pos (-1) 8 4)⟩ := by
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl <;> cases kind
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · cases kind
    · rfl
    · cases kind

/-- The exact requested stop-tagged index of the unchanged SELECT needs. -/
theorem select_stop_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : SelectStationRole) (choice : Option EntryRef)
    (registered : reg.source = .selectStation after choice)
    (entry : IsEntry reg.source)
    (i : Fin (needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).length)
    (kind : ((needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).get
          i).kind = .stop) :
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
  rw [strip_stop_eq _ _ inStrip kind]
  exact select_stop_cover T c hc reg edgeData after choice registered entry

#check select_stop_branch
#print axioms select_stop_cover
#print axioms select_stop_branch

end Tile.Construction.Select.StopCover
