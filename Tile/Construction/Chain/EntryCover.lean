/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Source-derived result verified by designated CHECK.
Source pin: xiangyazi24/tile@6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
Aggregate for every actual CHAIN entry need. Pinned base source plus the
accepted canonical Tile.Construction.Chain.InheritedChainStop module at commit
37213c37dbd39531ccda2a87d2eea81cb01f0309. New Q6 source genealogy and
existing delivered geometry supply the remaining actual source writers.
Designated CHECK: EXIT 0; 0 errors; 0 sorry; 7.55 s; standard axioms.
-/
import Tile.Construction.Passes.Cbp.MaterialStep
import Tile.Construction.Chain.InheritedChainStop
import Tile.Construction.Tower.BlockedOccupied
import Tile.Construction.Intake.Chain
import Tile.Construction.Passes.Lift.SemanticSchedule

/-
Source-derived result verified by designated CHECK.
Source pin: xiangyazi24/tile@6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
Designated CHECK: EXIT 0; 0 errors; 0 sorry; 7.55 s; standard axioms.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.Q6PriorWriters

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Tower.PredCell Tile.Construction.Tower.BlockedOccupied
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Strengthen the existing occupancy descent specifically for Q6: the
writer is an actual earlier Q6 registration of the identical whole context.
The source list is not treated as if membership implied an actual birth. -/
theorem q6_prior_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k →
      ∀ (context : ReceiverContext code) (column : Fin context.original.bits.length)
        (index : Fin (context.q6Moves column).length),
      (T.1 p hp).source = .receiver context (.q6 column index) →
      ∀ q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index),
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
        (col : Fin context.original.bits.length) (ix : Fin (context.q6Moves col).length),
        (T.1 a (lt_trans ha hp)).source = .receiver context (.q6 col ix) ∧
        ((context.q6Moves col).get ix).1 = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk context column index hsource q hq
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have hi := hseedC a href
      rw [hsource] at hi
      exact (initial_prior hi hq).elim
    | birth m =>
      obtain ⟨par, hpp, _, he⟩ := hbirthC m href
      rw [hsource] at he
      generalize hps : (restrict T.1 p hp par hpp).source = ps at he
      cases he with
      | receiver _ before _ edge =>
        have beforeQ6 : ∃ (col : Fin context.original.bits.length)
            (ix : Fin (context.q6Moves col).length), before = .q6 col ix := by
          cases edge <;> exact ⟨_, _, rfl⟩
        obtain ⟨col, ix, rfl⟩ := beforeQ6
        rcases receiver_prior_step edge hq with hprior | hsite
        · obtain ⟨a, ha, col', ix', hs, site⟩ :=
            ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl
              context col ix hps q hprior
          exact ⟨a, lt_trans ha hpp, col', ix', hs, site⟩
        · exact ⟨par, hpp, col, ix, hps, hsite.symm⟩
      | outgoingReceiver before _ _ _ target last gate firstColumn first =>
        simp only [receiverPrior] at hq
        rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨d, hd, _⟩ := mem_q6_earlier context column hq
          omega
        · exact (cellsBefore_zero first hq).elim

/-- At the actual last role of the last Q6 column, every literal Q6 move
has an actual same-context writer at or before that completed role. -/
theorem completed_q6_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (hsource : (T.1 p hp).source = .receiver context (.q6 column index))
    (lastColumn : column.val + 1 = context.original.bits.length)
    (last : index.val + 1 = (context.q6Moves column).length)
    (q : Position 3)
    (hq : q ∈ (List.finRange context.original.bits.length).flatMap
      (fun col => (context.q6Moves col).map Prod.fst)) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
      (col : Fin context.original.bits.length) (ix : Fin (context.q6Moves col).length),
      (T.1 a (lt_of_le_of_lt ha hp)).source = .receiver context (.q6 col ix) ∧
      ((context.q6Moves col).get ix).1 = q := by
  obtain ⟨col, _, hcol⟩ := List.mem_flatMap.mp hq
  by_cases earlierColumn : col.val < column.val
  · have prior : q ∈ receiverPrior (hcode := hcode) (hseed := hseed)
        context (.q6 column index) :=
      List.mem_append_left _ (q6_earlier_mem context column col earlierColumn hcol)
    obtain ⟨a, ha, col', ix, hs, site⟩ :=
      q6_prior_writer T _ p hp rfl context column index hsource q prior
    exact ⟨a, le_of_lt ha, col', ix, hs, site⟩
  · have eqCol : col = column := Fin.ext (by have := col.isLt; omega)
    subst col
    have full : q ∈ ((context.q6Moves column).take (index.val + 1)).map Prod.fst := by
      rw [last, List.take_length]
      exact hcol
    rcases prefix_step index.isLt full with prior | site
    · have prior' : q ∈ receiverPrior (hcode := hcode) (hseed := hseed)
          context (.q6 column index) := List.mem_append_right _ prior
      obtain ⟨a, ha, col', ix, hs, site⟩ :=
        q6_prior_writer T _ p hp rfl context column index hsource q prior'
      exact ⟨a, le_of_lt ha, col', ix, hs, site⟩
    · exact ⟨p, le_rfl, column, index, hsource, site.symm⟩

/-- The actual CHAIN entry retains the last Q6 predecessor, including its
completed-column and completed-list equalities. -/
theorem chain_completed_q6_predecessor {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (index : Fin context.chainMoves.length)
    (hreg : reg.source = .receiver context (.chain index)) (first : index.val = 0) :
    ∃ (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
      (column : Fin context.original.bits.length) (old : Fin (context.q6Moves column).length),
      (prevOf T c hc p hp).source = .receiver context (.q6 column old) ∧
      column.val + 1 = context.original.bits.length ∧
      old.val + 1 = (context.q6Moves column).length := by
  rcases hedge with ⟨_, hseedC, hbirthC⟩
  cases href : (raw.parent c).atom.ref with
  | seed a =>
    have hi := hseedC a href
    rw [hreg] at hi
    exact (hi : False).elim
  | birth m =>
    obtain ⟨p, hp, _, he⟩ := hbirthC m href
    rw [hreg] at he
    generalize hps : (prevOf T c hc p hp).source = ps at he
    cases he with
    | receiver _ before _ edge =>
      cases edge with
      | q6Chain column old _ lastColumn last _ =>
        exact ⟨p, hp, column, old, hps, lastColumn, last⟩
      | chain old current next => omega

/-- Actual CHAIN material from literal Q6 chronology membership. The
membership is a geometric subgoal, not a writer/SourceCover premise; every
writer and its strict birth rank are derived from the existing tower. -/
theorem chain_q6_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (index : Fin context.chainMoves.length)
    (hreg : reg.source = .receiver context (.chain index)) (first : index.val = 0)
    (need : Need)
    (hq : need.position ∈ (List.finRange context.original.bits.length).flatMap
      (fun col => (context.q6Moves col).map Prod.fst)) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .chain) need) := by
  obtain ⟨p, hp, column, old, hs, lastColumn, last⟩ :=
    chain_completed_q6_predecessor T c hc reg hedge context index hreg first
  have hpN : history.rank p < N := hc ▸ hp
  obtain ⟨a, ha, col, ix, hs, site⟩ :=
    completed_q6_writer T p hpN context column old hs lastColumn last need.position hq
  have hac : history.rank a < history.rank c := lt_of_le_of_lt ha hp
  refine ⟨{
    recipe := .receiver context .chain need (.q6 col ix) True.intro site
    writer := ?_
    auxiliary := ?_ }⟩
  · intro s he
    have he' : (AuthSource.receiver context (.q6 col ix) :
        AuthSource code hcode hseed) = s := Option.some.inj he
    exact ⟨a, hac, hs.trans he'⟩
  · intro s he
    simp [Recipe.auxiliary] at he

#check q6_prior_writer
#print axioms q6_prior_writer
#print axioms completed_q6_writer
#print axioms chain_completed_q6_predecessor
#print axioms chain_q6_cover

end Tile.Construction.Chain.Q6PriorWriters

/-
Source-derived result verified by designated CHECK.
Source pin: xiangyazi24/tile@6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
Reuse the existing delivered grammar and ordered source geometry; no stock census.
Designated CHECK: EXIT 0; 0 errors; 0 sorry; 7.55 s; standard axioms.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.Q6ChainGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

include hcode hseed in
/-- Exact position-list equality between all literal source Q6 moves and
its delivered-word schedule, in this receiver's own entire lane frame. -/
theorem q6_positions (context : ReceiverContext code) :
    ((List.finRange context.original.bits.length).flatMap
      (fun col => context.q6Moves col)).map Prod.fst =
    ((Tile.Construction.Prefix.ReaderChainMaterial.qSchedule
        Tile.Construction.Native.ProbeTailLawU.refP5 context.C context.original.bits).map
      System.Placement.position).map context.place := by
  have htail : context.fields.tailBits.length = context.C + 1 := by
    have hfull := context.fields.full_length
    change (true :: context.fields.tailBits).length = context.C + 2 at hfull
    simp only [List.length_cons] at hfull
    omega
  have horigin : Tile.Construction.Prefix.ReaderRetFrame.qFrame context.C +
      Tile.Construction.Prefix.PrefixReader.q6serDriver.origin context.fields.tailBits.length =
      Tile.Construction.Intake.Chain.colOrigin 0 := by
    rw [htail]
    funext i
    fin_cases i <;>
      simp [Tile.Construction.Prefix.ReaderRetFrame.qFrame,
          Tile.Construction.Passes.Driver.Driver.origin_apply,
        Tile.Construction.Prefix.PrefixReader.q6serDriver, Tile.Construction.Intake.Chain.colOrigin,
        Tile.Checker.TreeStock.pos, Matrix.vecHead, Matrix.vecTail] <;> ring
  have hword : Tile.Construction.Passes.Lift.SemanticWord.word
      (Tile.Construction.Tower.History.simulator code hcode hseed)
      (Tile.Construction.Intake.Chain.colOrigin 0) .head context.original.bits =
      Tile.Construction.Passes.Lift.SemanticSchedule.pass
          (Tile.Construction.Tower.History.simulator code hcode hseed)
        (Tile.Construction.Prefix.ReaderRetFrame.qFrame context.C)
            Tile.Construction.Prefix.Q6serGen.qInitial context.original.bits := by
    rw [context.word_eq]
    change Tile.Construction.Passes.Lift.SemanticWord.word
        (Tile.Construction.Tower.History.simulator code hcode hseed)
      (Tile.Construction.Intake.Chain.colOrigin 0) .head (true :: context.fields.tailBits) =
      Tile.Construction.Passes.Lift.SemanticSchedule.pass
          (Tile.Construction.Tower.History.simulator code hcode hseed)
        (Tile.Construction.Prefix.ReaderRetFrame.qFrame context.C)
            Tile.Construction.Prefix.Q6serGen.qInitial (true :: context.fields.tailBits)
    rw [Tile.Construction.Passes.Lift.SemanticSchedule.pass_eq_word, horigin,
      Tile.Construction.Intake.ReceiverCube.sourceState_qInitial]
  have hshape : ∀ t ∈ Tile.Construction.Prefix.PrefixReader.q6serDriver.stations
      Tile.Construction.Prefix.Q6serGen.qInitial
      context.original.bits,
      (Tile.Construction.Prefix.Station.stationPiece true
          (Tile.Construction.Prefix.Q6serGen.sourceState t.1) t.2.1).map Prod.fst =
        Tile.Construction.Prefix.Q6serGen.qgeom (Tile.Construction.Prefix.Q6serGen.qgeoOf t.1
            t.2.1) := by
    rw [context.word_eq]
    exact Tile.Construction.Passes.Lift.SemanticDeliveredGeometry.delivered_station_positions
      context.fields.d0 context.fields.d1 context.fields.mark context.fields.counter0
      context.fields.fields context.fields.body context.fields.ds context.fields.fields_length
  have hpass := Tile.Construction.Passes.Lift.SemanticSchedule.pass_positions
      (Tile.Construction.Tower.History.simulator code hcode hseed)
    Tile.Construction.Native.ProbeTailLawU.refP5 (Tile.Construction.Prefix.ReaderRetFrame.qFrame
        context.C) Tile.Construction.Prefix.Q6serGen.qInitial
    context.original.bits hshape
  have hlocal :
      (Tile.Construction.Passes.Lift.SemanticWord.word (Tile.Construction.Tower.History.simulator
          code hcode hseed)
        (Tile.Construction.Intake.Chain.colOrigin 0) .head context.original.bits).map
        System.Placement.position =
      (Tile.Construction.Prefix.ReaderChainMaterial.qSchedule
          Tile.Construction.Native.ProbeTailLawU.refP5 context.C context.original.bits).map
        System.Placement.position := by
    rw [hword, hpass]
    unfold Tile.Construction.Prefix.ReaderChainMaterial.qSchedule
        Tile.Construction.Prefix.ReaderChainMaterial.qDriver
    set_option backward.isDefEq.respectTransparency false in
      rw [Tile.Construction.Probe.RowTransport.offset_passSchedule]
    simp only [List.map_map]
    rfl
  rw [Tile.Construction.Intake.Chain.q6_flat]
  simpa only [List.map_map, Function.comp_def, Tile.Construction.Intake.Chain.frame] using
    congrArg (List.map context.place) hlocal

/-- Each literal CHAIN blocker is the inherited stop or a literal Q6
source move of this exact context. DeliveredInput already stores all grammar
and length facts; no word-shape or coverage hypothesis is added. -/
theorem chain_need_geometry (context : ReceiverContext code)
    (need : Need) (hneed : need ∈ needs hcode hseed (.receiver context .chain)) :
    need.position = context.place Tile.Construction.Prefix.ReaderChainMaterial.drpStop ∨
    need.position ∈ (List.finRange context.original.bits.length).flatMap
      (fun col => (context.q6Moves col).map Prod.fst) := by
  classical
  unfold needs receiverNeeds at hneed
  obtain ⟨point, hpoint, rfl⟩ := List.mem_map.mp hneed
  have hblock : point ∈ Tile.Construction.Chain.Chain.blockerSet context.C context.M :=
    Finset.mem_toList.mp hpoint
  have hinitial : point ∈ Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial.initialOccNeed
      context.C context.M context.fields.ds :=
    Finset.mem_union_left _ (Finset.mem_union_left _ hblock)
  rcases Tile.Construction.Prefix.ReaderChainMaterial.delivered_occ_covered
      Tile.Construction.Native.ProbeTailLawU.refP5 context.C context.M
      context.fields.d0 context.fields.d1 context.fields.mark context.fields.counter0
      context.fields.fields context.fields.body context.fields.ds context.fields.fields_length
      context.fields.full_length context.fields.probe_length point hinitial with
          hstop | ⟨pl, hp, site⟩
  · exact Or.inl (congrArg context.place hstop)
  · right
    have hmem : context.place point ∈
        ((Tile.Construction.Prefix.ReaderChainMaterial.qSchedule
            Tile.Construction.Native.ProbeTailLawU.refP5 context.C context.original.bits).map
          System.Placement.position).map context.place := by
      apply List.mem_map.mpr
      refine ⟨point, ?_, rfl⟩
      apply List.mem_map.mpr
      refine ⟨pl, ?_, site⟩
      rw [context.word_eq]
      exact hp
    rw [← q6_positions (hcode := hcode) (hseed := hseed) context] at hmem
    simpa only [List.map_flatMap] using hmem

#check q6_positions
#print axioms q6_positions
#print axioms chain_need_geometry

end Tile.Construction.Chain.Q6ChainGeometry

namespace Tile.Construction.Chain.EntryCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every actual CHAIN entry need has its source recipe. The inherited
stop reuses the exact previous Q6 material receipt; all other blockers
have literal same-context Q6 source writers strictly before this entry.
There is no geometry, material, writer, or source-cover producer premise. -/
theorem chain_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (index : Fin context.chainMoves.length)
    (hreg : reg.source = .receiver context (.chain index)) (first : index.val = 0)
    (i : Fin (needs hcode hseed (.receiver context .chain)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .chain)
      ((needs hcode hseed (.receiver context .chain)).get i)) := by
  rcases Tile.Construction.Chain.Q6ChainGeometry.chain_need_geometry context
      ((needs hcode hseed (.receiver context .chain)).get i)
      (List.get_mem _ i) with stop | q6
  · exact Tile.Construction.Chain.InheritedChainStop.inherited_chain_stop_branch
      T c hc reg hedge context index hreg first i stop
  · exact Tile.Construction.Chain.Q6PriorWriters.chain_q6_cover
      T c hc reg hedge context index hreg first _ q6

#check chain_entry_cover
#print axioms chain_entry_cover

end Tile.Construction.Chain.EntryCover
