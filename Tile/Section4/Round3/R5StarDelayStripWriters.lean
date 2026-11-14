/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTravelStripWriters
import Tile.Section4.Round3.R5StarHandoffEntryGeometry

/-!
# DELAY generation g → g+1: the next strip is written by generation g

A DELAY idle route or continuing tail hands its run to the next generation in
`run.next.frame = run.frame.shift (0,17,0)` on the generation's output word. The writers are actual
registrations of the same generation:

* read `c`: the north-shifted store cell `(2,17|19,0)` of station `c`, with the written bit
  `(delta s b).1`;
* exit `c` / cap: the lower marker `(32c+31, 19|18, 0|1)` of segment `c` of the continuation;
* stop: the head stop `(-1,25,4)`.

The idle route is the whole continuation; the continuing tail is the continuation after its
prefix, reached from the stations through the repaired `delayNew` piece.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarDelayStripWriters

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos)
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarOutgoingSource
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep
open R5StarOutgoingPassWriters R5StarOutgoingStationChain R5StarOutgoingStripCover
open R5StarTdnStripWriters R5StarTravelStripWriters

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every DELAY station places its north-shifted store cell. -/
theorem store_cell_mem (μ : DelayStructuralControl.Mode) (p : DelayStructuralControl.Parity)
    (s : DelayStructuralControl.DState) (b : Bool) :
    pos 2 (DelayStructuralStore.sourceStoreY (DelayStructuralControl.delta s b).1 + 1) 0 ∈
      (DelayStructuralStation.stationPiece μ p s b).map Prod.fst := by
  have raw : pos 2 (DelayStructuralStore.sourceStoreY (DelayStructuralControl.delta s b).1) 0 ∈
      (DelayStructuralStore.rawStorePiece μ p s b).map Prod.fst := by
    cases p <;> simp [DelayStructuralStore.rawStorePiece, DelayStructuralStore.evenTerminal,
      DelayStructuralStore.oddTerminal]
  obtain ⟨⟨q, t⟩, hm, hq⟩ := List.mem_map.mp raw
  have native : DelayStructuralStation.northShift
      (DelayStructuralStore.sourceStoreY (DelayStructuralControl.delta s b).1) q ∈
      (DelayStructuralStation.nativeStorePiece μ p s b).map Prod.fst := by
    unfold DelayStructuralStation.nativeStorePiece
    rw [List.map_flatMap]
    refine List.mem_flatMap.mpr ⟨(q, t), hm, ?_⟩
    dsimp only
    split_ifs <;> simp
  have e : DelayStructuralStation.northShift
      (DelayStructuralStore.sourceStoreY (DelayStructuralControl.delta s b).1) q =
      pos 2 (DelayStructuralStore.sourceStoreY (DelayStructuralControl.delta s b).1 + 1) 0 := by
    dsimp only at hq
    subst hq
    funext d
    fin_cases d <;> simp [DelayStructuralStation.northShift, pos]
  rw [e] at native
  unfold DelayStructuralStation.stationPiece DelayStructuralStation.nativeStationPiece
  simp only [List.map_append, List.mem_append]
  left; left; left; right
  exact native

/-- A point of an indexed polyline piece is a cell of that piece. -/
theorem indexed_mem {L : Type} (pts : List Tile.Section4.U4.FanStructuralGuide.Pt)
    (tile : Fin pts.length → PhysicalTile 3 L) (q : Tile.Section4.U4.FanStructuralGuide.Pt) (hq : q ∈ pts) :
    pos q.1 q.2.1 q.2.2 ∈ ((List.finRange pts.length).map fun i =>
      let r := DelayStructuralRoutePrefix.point pts i
      (pos r.1 r.2.1 r.2.2, tile i)).map Prod.fst := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
  simp only [List.map_map, Function.comp_def]
  exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

/-- The continuation after its prefix carries every segment marker and the head stop. -/
theorem continuation_cells (μ : DelayStructuralControl.Mode) (p : DelayStructuralControl.Parity)
    (k : DelayStructuralControl.DKey) (n : Nat) :
    let xs := (DelayStructuralRouteContinuation.continuingPiece μ p k 0 0 n).drop
      (DelayStructuralRouteGeometry.prefixPoints (32 * (n : Int) - 1) 0 k).length
    (∀ c, c < n →
      pos (32 * (c : Int) + 31) (if decide (c + 1 = n) then 18 else 19)
        (if decide (c + 1 = n) then 1 else 0) ∈ xs.map Prod.fst) ∧
    pos (-1) 25 4 ∈ xs.map Prod.fst := by
  intro xs
  have hx : (0 : Int) - 1 + 32 * (n : Int) = 32 * (n : Int) - 1 := by ring
  have hxs : xs = [(pos (32 * (n : Int) - 1) (0 + 8) 5,
        DelayStructuralRouteContinuation.tailForkTile μ p k)] ++
      ((List.range n).reverse.flatMap fun i =>
        DelayStructuralRouteContinuation.segmentPiece μ p k (decide (i + 1 = n))
          (0 - 1 + 32 * ((i + 1 : Nat) : Int)) 0) ++
      DelayStructuralRouteContinuation.headPiece μ p k
        (DelayStructuralRouteContinuation.nextLaunch μ p k) (0 - 1) 0 := by
    simp only [xs, DelayStructuralRouteContinuation.continuingPiece, hx, List.append_assoc]
    rw [List.drop_left']
    simp [DelayStructuralRoutePrefix.prefixPiece]
  rw [hxs]
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [List.map_append, List.mem_append]
    left; right
    rw [List.map_flatMap]
    refine List.mem_flatMap.mpr ⟨c, by simpa using hc, ?_⟩
    unfold DelayStructuralRouteContinuation.segmentPiece DelayStructuralRouteContinuation.lowerPiece
    simp only [List.map_append, List.mem_append]
    left; left
    have h := R5StarLiftPassCells.lower_marker_mem (0 - 1 + 32 * ((c + 1 : Nat) : Int)) 0
      (decide (c + 1 = n))
    have e : pos (32 * (c : Int) + 31) (if decide (c + 1 = n) then 18 else 19)
        (if decide (c + 1 = n) then 1 else 0) =
        pos (0 - 1 + 32 * ((c + 1 : Nat) : Int)) (0 + if decide (c + 1 = n) then 18 else 19)
          (if decide (c + 1 = n) then 1 else 0) := by
      funext d
      fin_cases d <;> simp [pos] <;> push_cast <;> ring
    rw [e]
    exact indexed_mem _ _ _ h
  · simp only [List.map_append, List.mem_append]
    right
    have h := R5StarLiftPassCells.head_stop_mem (0 - 1) 0
    have e : pos (-1) 25 4 = pos (0 - 1) (0 + 25) 4 := by simp
    rw [e]
    unfold DelayStructuralRouteContinuation.headPiece
    exact indexed_mem _ _ _ h

/-! ### Generation handoff data -/

theorem next_bits (run : DelayRun) :
    run.next.word.bits = Engine.output (.delay run.initial) run.word.bits := by
  show DelayStructuralWord.stageRow run.original.bits (run.generation + 1) =
    (bitRun DelayStructuralControl.delta run.initial run.word.bits).1
  rw [R5StarDelayGeneration.bitRun_delay_eq]
  rfl

theorem delay_output_get (init : DelayStructuralControl.DState) (w : List Bool) (c : Nat)
    (hc : c < w.length) :
    (Engine.output (.delay init) w)[c]'(by rw [R5StarDelayGeneration.output_length]; exact hc) =
      (DelayStructuralControl.delta (Engine.stateAt (.delay init) w c) w[c]).1 := by
  have h := R5StarTravelAdjacentConsistent.bitRun_output_get? (Engine.delta (.delay init)) w
    (Engine.initial (.delay init)) c
  change (Engine.output (.delay init) w)[c]? =
    w[c]?.map (fun b => (DelayStructuralControl.delta (Engine.stateAt (.delay init) w c) b).1) at h
  have ho : c < (Engine.output (.delay init) w).length := by
    rw [R5StarDelayGeneration.output_length]
    exact hc
  simpa only [List.getElem?_eq_getElem hc, List.getElem?_eq_getElem ho,
    Option.map_some, Option.some.injEq] using h

/-- The DELAY station family of one generation. -/
def delayFamily (run : DelayRun) : StationFamily code hcode hseed run.word.bits.length where
  st c := .delayStation run c
  notOut _ := trivial
  join c b h _ := by
    cases h with
    | delayNext _ c' _ column => exact ⟨c', column.symm, rfl⟩
  notEntry c r hr pos := by
    intro h
    simp only [IsEntry, hr] at h
    omega

theorem gate_frame (gate : Occurrence) (run : DelayRun)
    (hkind : gate.source.context.kind = .delay run) : gate.frame = run.frame := by
  have h := gate.frame_eq
  unfold SourcePiece.FrameCompatible at h
  rw [hkind] at h
  exact h

/-- Gate-frame local cells of a `(0,17,0)` handoff, in closed form. -/
theorem exit_local0 (c L : Nat) (hc : c < L) :
    pos 0 17 0 + Position.translate (columnOrigin L c)
        (DelayStructuralPassDriver.exitGuard (decide (c + 1 = L))) =
      pos (32 * (c : Int) + 31) (if decide (c + 1 = L) then 18 else 19)
        (if decide (c + 1 = L) then 1 else 0) := by
  rw [R5StarFupLinks.columnOrigin_eq hc]
  cases decide (c + 1 = L) <;> funext d <;> fin_cases d <;>
    simp [DelayStructuralPassDriver.exitGuard, Position.translate, pos] <;> ring

theorem cap_local0 (L : Nat) (hL : 0 < L) :
    pos 0 17 0 + Position.translate (columnOrigin L (L - 1)) (pos 31 1 1) =
      pos 0 17 0 + Position.translate (columnOrigin L (L - 1))
        (DelayStructuralPassDriver.exitGuard (decide (L - 1 + 1 = L))) := by
  have hd : decide (L - 1 + 1 = L) = true := by simp only [decide_eq_true_eq]; omega
  rw [hd]; rfl

/-- **Generation strip writers**, from an actual registered piece `r` of the generation (the gate
or the repaired `delayNew`) entered from the completed last station, and route cells of the gate. -/
theorem generation_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (hnot : NotOutStation gate.source)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (run : DelayRun) (hctx : gate.source.context = ⟨run.word, .delay run⟩)
    (a0 : history.NonseedOccurrence) (ha0 : history.rank a0 ≤ history.rank p) (r : Occurrence)
    (hr : (T.1 a0 (lt_of_le_of_lt ha0 hp)).source = .outgoing r) (rframe : r.frame = gate.frame)
    (rnot : NotOutStation r.source)
    (rentry : ∀ r' : Occurrence, r'.source = r.source →
      ¬ IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing r'))
    (rjoin : ∀ b : SourcePiece, PieceJoin b r.source →
      ∃ c : Fin run.word.bits.length, c.val + 1 = run.word.bits.length ∧ b = .delayStation run c)
    (rctx : r.source.context = gate.source.context)
    (cells : (∀ c, c < run.word.bits.length →
      pos (32 * (c : Int) + 31) (if decide (c + 1 = run.word.bits.length) then 18 else 19)
        (if decide (c + 1 = run.word.bits.length) then 1 else 0) ∈
          (gate.source.moves gate.frame.turn).map Prod.fst) ∧
      pos (-1) 25 4 ∈ (gate.source.moves gate.frame.turn).map Prod.fst) :
    StripWriters T p hp gate ⟨run.next.word, .delay run.next⟩ (gate.frame.shift (pos 0 17 0)) := by
  have nonempty : run.word.bits ≠ [] := by
    have h := gate.nonemptyWord
    rw [hctx] at h
    exact h
  have hL : 0 < run.word.bits.length := List.length_pos_of_ne_nil nonempty
  have hbits := next_bits run
  have hlen : run.next.word.bits.length = run.word.bits.length := by
    rw [hbits, R5StarDelayGeneration.output_length]
  let W : Position 3 → Prop := fun q =>
    q ∈ (gate.source.moves gate.frame.turn).map Prod.fst ∨
    ∃ (c : Fin run.word.bits.length)
      (index : Fin ((SourcePiece.delayStation run c).moves gate.frame.turn).length),
      (((SourcePiece.delayStation run c).moves gate.frame.turn).get index).1 = q
  have hW : ∀ q, W q →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p) (w : Occurrence),
        (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing w ∧
        w.source.context = gate.source.context ∧ w.frame = gate.frame ∧
        w.position = gate.frame.place q := by
    intro q hq
    rcases hq with hq | ⟨c, index, hindex⟩
    · exact route_site_writer T p hp gate registered hnot last q hq
    · have index' : Fin ((SourcePiece.delayStation run c).moves r.frame.turn).length := by
        rw [rframe]; exact index
      obtain ⟨a, ha, w, hw, ws, wf, wi⟩ :=
        route_station_writer T (delayFamily (code := code) (hcode := hcode) (hseed := hseed) run)
          a0 (lt_of_le_of_lt ha0 hp) r hr rnot rentry rjoin c ⟨index.val, by rw [rframe]; exact index.isLt⟩
      refine ⟨a, le_trans (le_of_lt ha) ha0, w, hw, ?_, wf.trans rframe, ?_⟩
      · rw [ws, hctx]; rfl
      · rw [writer_position w _ gate.frame index ws (wf.trans rframe) wi]
        change gate.frame.place (((SourcePiece.delayStation run c).moves
          gate.frame.turn).get index).1 = _
        rw [hindex]
  obtain ⟨hmarker, hstopCell⟩ := cells
  refine strip_writers_of_cells T p hp gate _ (pos 0 17 0) W hW ?_ ?_ ?_ ?_
  · intro column
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc : cv < run.word.bits.length := by rw [← hcv, ← hlen]; exact column.isLt
    have hb : run.next.word.bits.get column = (DelayStructuralControl.delta
        (Engine.stateAt (.delay run.initial) run.word.bits cv) (run.word.bits[cv]'hc)).1 := by
      rw [← delay_output_get run.initial run.word.bits cv hc]
      have e := R5StarPredCell.get_congr_list hbits column
        ⟨cv, by rw [R5StarDelayGeneration.output_length]; exact hc⟩ hcv
      rw [e]
      rfl
    right
    have hstore := store_cell_mem run.mode run.parity
      (Engine.stateAt (.delay run.initial) run.word.bits cv) (run.word.bits[cv]'hc)
    obtain ⟨m, hm, hm1⟩ := List.mem_map.mp hstore
    have member : (Position.translate (columnOrigin run.word.bits.length cv) m.1,
        delayTile gate.frame.turn m.2) ∈
        (SourcePiece.delayStation run ⟨cv, hc⟩).moves gate.frame.turn := by
      simp only [SourcePiece.moves]
      exact List.mem_map.mpr ⟨m, hm, rfl⟩
    obtain ⟨index, hindex⟩ := List.mem_iff_get.mp member
    refine ⟨⟨cv, hc⟩, index, ?_⟩
    simp only []
    rw [hindex, hm1, hb, hcv, hlen]
    exact read_cell_eq _ _ hc _
  · intro column
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc : cv < run.word.bits.length := by rw [← hcv, ← hlen]; exact column.isLt
    simp only [hcv, hlen]
    rw [exit_local0 cv _ hc]
    exact Or.inl (hmarker cv hc)
  · simp only [hlen]
    rw [cap_local0 _ hL, exit_local0 _ _ (by omega)]
    exact Or.inl (hmarker _ (by omega))
  · have e : pos 0 17 0 + pos (-1) 8 4 = pos (-1) 25 4 := by
      funext d
      fin_cases d <;> simp [pos]
    rw [e]
    exact Or.inl hstopCell

/-- The idle-route and continuing-tail handoffs are the next generation in `(0,17,0)`. -/
theorem generation_target (gate : Occurrence) (run : DelayRun)
    (hkind : gate.source.context.kind = .delay run)
    (context : RunContext) (frame : NativeFrame)
    (hnext : some (HandoffTarget.outgoing ⟨run.next.word, .delay run.next⟩ run.next.frame) =
      some (.outgoing context frame)) :
    context = ⟨run.next.word, .delay run.next⟩ ∧ frame = gate.frame.shift (pos 0 17 0) := by
  simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at hnext
  obtain ⟨rfl, rfl⟩ := hnext
  refine ⟨rfl, ?_⟩
  rw [gate_frame gate run hkind]
  exact R5StarHandoffEntryGeometry.delay_next_frame run

/-- **DELAY idle-route strip writers.** -/
theorem idle_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (run : DelayRun) (phase : Nat) (key : run.key = .idle phase)
    (piece : gate.source = .delayIdle run phase key)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    StripWriters T p hp gate context frame := by
  have hkind : gate.source.context.kind = .delay run := by rw [piece]; rfl
  have target' := target
  rw [piece] at target'
  simp only [SourcePiece.handoff] at target'
  obtain ⟨rfl, rfl⟩ := generation_target gate run hkind context frame target'
  have hnot : NotOutStation gate.source := by rw [piece]; trivial
  have hctx : gate.source.context = ⟨run.word, .delay run⟩ := by rw [piece]; rfl
  refine generation_strip_writers T p hp gate registered hnot last run hctx p le_rfl gate
    registered rfl hnot (fun r' hr' h => by simp only [IsEntry, hr', piece] at h)
    (fun b h => by
      rw [piece] at h
      cases h with
      | delayIdle _ c column _ _ => exact ⟨c, column, rfl⟩) rfl ?_
  obtain ⟨hm, hs⟩ := continuation_cells run.mode run.parity (.idle phase) run.word.bits.length
  have sub : ∀ q, q ∈ ((DelayStructuralRouteContinuation.continuingPiece run.mode run.parity
      (.idle phase) 0 0 run.word.bits.length).drop
        (DelayStructuralRouteGeometry.prefixPoints (32 * (run.word.bits.length : Int) - 1) 0
          (.idle phase)).length).map Prod.fst →
      q ∈ (gate.source.moves gate.frame.turn).map Prod.fst := by
    intro q hq
    rw [piece]
    simp only [SourcePiece.moves, List.map_map, Function.comp_def]
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
    exact List.mem_map.mpr ⟨m, List.mem_of_mem_drop hm, rfl⟩
  exact ⟨fun c hc => sub _ (hm c hc), sub _ hs⟩

/-- **DELAY continuing-tail strip writers.** -/
theorem tail_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (run : DelayRun)
    (deposit : ∃ phase bit first final, run.key = .deposit phase bit first final)
    (continuing : DelayStructuralWest.continuing run.key = true)
    (piece : gate.source = .delayTail run deposit continuing)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    StripWriters T p hp gate context frame := by
  have hkind : gate.source.context.kind = .delay run := by rw [piece]; rfl
  have target' := target
  rw [piece] at target'
  simp only [SourcePiece.handoff] at target'
  obtain ⟨rfl, rfl⟩ := generation_target gate run hkind context frame target'
  have hnot : NotOutStation gate.source := by rw [piece]; trivial
  have hctx : gate.source.context = ⟨run.word, .delay run⟩ := by rw [piece]; rfl
  -- the repaired N piece that the tail rejoins
  obtain ⟨a0, ha0, r0, h0, s0, f0, i0⟩ :=
    piece_index_writer T _ p hp rfl gate registered hnot 0 (Nat.zero_le _)
  obtain ⟨a1, ha1, b, h1, join, f1, last1⟩ :=
    join_writer T a0 (lt_of_le_of_lt ha0 hp) r0 h0 (s0 ▸ hnot) i0
      (fun h => by simp only [IsEntry, s0, piece] at h)
  rw [s0, piece] at join
  have hb : ∃ dep, b.source = .delayNew run dep := by
    generalize hbs : b.source = bs at join
    cases join with
    | delayRejoin _ dep _ => exact ⟨dep, rfl⟩
  obtain ⟨dep, hbs⟩ := hb
  refine generation_strip_writers T p hp gate registered hnot last run hctx a1
    (le_trans (le_of_lt ha1) ha0) b h1 (f1.trans f0) (by rw [hbs]; trivial)
    (fun r' hr' h => by simp only [IsEntry, hr', hbs] at h)
    (fun b' h => by
      rw [hbs] at h
      cases h with
      | delayNew _ c column _ => exact ⟨c, column, rfl⟩)
    (by rw [hbs, hctx]; rfl) ?_
  obtain ⟨hm, hs⟩ := continuation_cells run.mode run.parity run.key run.word.bits.length
  have sub : ∀ q, q ∈ ((DelayStructuralRouteContinuation.continuingPiece run.mode run.parity
      run.key 0 0 run.word.bits.length).drop
        (DelayStructuralRouteGeometry.prefixPoints (32 * (run.word.bits.length : Int) - 1) 0
          run.key).length).map Prod.fst →
      q ∈ (gate.source.moves gate.frame.turn).map Prod.fst := by
    intro q hq
    rw [piece]
    simp only [SourcePiece.moves, List.map_map, Function.comp_def]
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
    exact List.mem_map.mpr ⟨m, hm, rfl⟩
  exact ⟨fun c hc => sub _ (hm c hc), sub _ hs⟩

#print axioms store_cell_mem
#print axioms continuation_cells
#print axioms next_bits
#print axioms delay_output_get
#print axioms generation_strip_writers
#print axioms generation_target
#print axioms idle_strip_writers
#print axioms tail_strip_writers

end Tile.Section4.Round3.R5StarDelayStripWriters
