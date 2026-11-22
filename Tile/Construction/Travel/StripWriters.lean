/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Lift.CopyStripWriters

/-!
# TRAVEL → (TRAVEL | DELAY | TDM | TDN): the next strip is written by the completed TRAVEL pass

Every TRAVEL route handoff keeps the output word and shifts the frame by `(0,17,0)`. The writers
are actual registrations of the gate's pass (`route_station_writer` for the stations,
`route_site_writer` for the route):

* read `c`: the north-shifted store cell `(2,17|19,0)` of station `c`, with the written output bit
  (`Tile.Construction.Travel.AdjacentConsistent.travel_output_get`);
* exit `c` / cap: the lower marker `(0,19,0)` / `(0,18,1)` of route segment `c` at `x = 32c+31`
  (`Tile.Construction.Passes.Out.BtermLiftJ.lowerPiece` entries 27 / 25);
* stop: the head stop `(0,25,4)` at `sh 0` (`Tile.Construction.Passes.Out.BtermLiftJ.headPiece`
  entry 33).

`strip_writers_of_cells` is the shared reduction of `StripWriters` to writers at four families
of literal gate-frame cells.
-/

set_option autoImplicit false

namespace Tile.Construction.Travel.StripWriters

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingPassWriters
open Tile.Construction.Passes.Out.OutgoingStationChain
open Tile.Construction.Passes.Out.OutgoingStripCover
open Tile.Construction.Passes.Tdn.StripWriters

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Strip writers from cell writers.** -/
theorem strip_writers_of_cells {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (context : RunContext) (v : Position 3) (W : Position 3 → Prop)
    (hW : ∀ q, W q →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p) (w : Occurrence),
        (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing w ∧
        w.source.context = gate.source.context ∧ w.frame = gate.frame ∧
        w.position = gate.frame.place q)
    (hread : ∀ c : Fin context.word.bits.length,
      W (v + Position.translate (columnOrigin context.word.bits.length c.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard (context.word.bits.get c))))
    (hexit : ∀ c : Fin context.word.bits.length,
      W (v + Position.translate (columnOrigin context.word.bits.length c.val)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide
            (c.val + 1 = context.word.bits.length)))))
    (hcap : W (v + Position.translate
        (columnOrigin context.word.bits.length (context.word.bits.length - 1)) (pos 31 1 1)))
    (hstop : W (v + pos (-1) 8 4)) :
    StripWriters T p hp gate context (gate.frame.shift v) := by
  intro need member notParent
  have site : ∀ local_, W (v + local_) → need.position = (gate.frame.shift v).place local_ →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
          (writer : Occurrence),
        (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing writer ∧
        writer.source.context = gate.source.context ∧ writer.frame = gate.frame ∧
        writer.position = need.position := by
    intro local_ hq hneed
    obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ := hW _ hq
    exact
        ⟨a, ha, w, hw, ws,
        wf, by rw [wpos, hneed, Tile.Construction.Tower.PredSeams.frame_shift_place]⟩
  rcases strip_cases context.word _ member with ⟨column, hr | he⟩ | hc | hs | hpar
  · exact site _ (hread column) (by rw [hr])
  · exact site _ (hexit column) (by rw [he])
  · exact site _ hcap (by rw [hc])
  · exact site _ hstop (by rw [hs])
  · subst hpar
    exact (notParent rfl).elim

/-! ### TRAVEL station and route cells -/

/-- Every TRAVEL station places its north-shifted store cell. -/
theorem store_cell_mem (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State)
    (b : Bool) :
    pos 2 (Tile.Construction.Passes.Delay.Store.sourceStoreY
        (Tile.Construction.Travel.TrvControl.written s b) + 1) 0 ∈
      (Tile.Construction.Travel.TrvStation.stationPiece p s b).map Prod.fst := by
  have raw : pos 2 (Tile.Construction.Passes.Delay.Store.sourceStoreY
      (Tile.Construction.Travel.TrvControl.written s b)) 0 ∈
      (Tile.Construction.Travel.TrvStore.rawStorePiece p s b).map Prod.fst := by
    cases p <;> simp [Tile.Construction.Travel.TrvStore.rawStorePiece,
        Tile.Construction.Travel.TrvStore.evenTerminal,
      Tile.Construction.Travel.TrvStore.oddTerminal]
  obtain ⟨⟨q, t⟩, hm, hq⟩ := List.mem_map.mp raw
  have native : Tile.Construction.Travel.TrvStation.northShift
      (Tile.Construction.Passes.Delay.Store.sourceStoreY
          (Tile.Construction.Travel.TrvControl.written s b)) q ∈
      (Tile.Construction.Travel.TrvStation.nativeStorePiece p s b).map Prod.fst := by
    unfold Tile.Construction.Travel.TrvStation.nativeStorePiece
    rw [List.map_flatMap]
    refine List.mem_flatMap.mpr ⟨(q, t), hm, ?_⟩
    dsimp only
    split_ifs <;> simp
  have e : Tile.Construction.Travel.TrvStation.northShift
      (Tile.Construction.Passes.Delay.Store.sourceStoreY
          (Tile.Construction.Travel.TrvControl.written s b)) q =
      pos 2 (Tile.Construction.Passes.Delay.Store.sourceStoreY
          (Tile.Construction.Travel.TrvControl.written s b) + 1) 0 := by
    dsimp only at hq
    subst hq
    funext d
    fin_cases d <;> simp [Tile.Construction.Travel.TrvStation.northShift, pos]
  rw [e] at native
  unfold Tile.Construction.Travel.TrvStation.stationPiece
      Tile.Construction.Travel.TrvStation.nativeStationPiece
  simp only [List.map_append, List.mem_append]
  left; left; left; right
  exact native

theorem lower_middle_marker :
    ((0, 19, 0) : Tile.Construction.Passes.Out.BtermLiftJ.Pt) ∈
        (Tile.Construction.Passes.Out.BtermLiftJ.lowerPiece .middle).map Prod.fst := by
  have h : ((Tile.Construction.Passes.Out.BtermLiftJ.lowerPiece .middle).map Prod.fst)[27]? =
      some (0, 19, 0) := by rfl
  exact List.mem_of_getElem? h

theorem lower_first_marker :
    ((0, 18, 1) : Tile.Construction.Passes.Out.BtermLiftJ.Pt) ∈
        (Tile.Construction.Passes.Out.BtermLiftJ.lowerPiece .first).map Prod.fst := by
  have h : ((Tile.Construction.Passes.Out.BtermLiftJ.lowerPiece .first).map Prod.fst)[25]? =
      some (0, 18, 1) := by rfl
  exact List.mem_of_getElem? h

theorem head_stop :
    ((0, 25, 4) : Tile.Construction.Passes.Out.BtermLiftJ.Pt) ∈
        Tile.Construction.Passes.Out.BtermLiftJ.headPiece.map Prod.fst := by
  have h : (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.map Prod.fst)[33]? =
      some (0, 25, 4) := by rfl
  exact List.mem_of_getElem? h

theorem segsM_mem : ∀ (m k : Nat), 1 ≤ k → k ≤ m →
    ∀ x ∈ Tile.Construction.Passes.Out.BtermLiftJ.segPiece .middle,
      Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh k)
          x ∈ Tile.Construction.Passes.Out.BtermLiftJ.segsM m
  | 0, k, h1, h2, _, _ => absurd h2 (by omega)
  | m + 1, k, h1, h2, x, hx => by
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.segsM]
    by_cases hk : k = m + 1
    · subst hk
      exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    · exact List.mem_append_right _ (segsM_mem m k h1 (by omega) x hx)

/-- The keyed return body carries the lower marker of every segment and the head stop. -/
theorem bodyM_cells (m : Nat) :
    (∀ c, c ≤ m →
      Tile.Construction.Passes.Out.BtermLiftJ.P ((if decide (c + 1 = m + 1) then ((0, 18, 1) : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
        else (0, 19, 0)) + Tile.Construction.Passes.Out.BtermLiftJ.sh (c + 1)) ∈
        (Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).map Prod.fst) ∧
    Tile.Construction.Passes.Out.BtermLiftJ.P ((0, 25, 4) +
        Tile.Construction.Passes.Out.BtermLiftJ.sh 0) ∈
        (Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).map Prod.fst := by
  refine ⟨?_, ?_⟩
  · intro c hc
    by_cases final : c + 1 = m + 1
    · have hcm : c = m := by omega
      subst hcm
      simp only [final, decide_true, if_true]
      obtain ⟨x, hx, hx1⟩ := List.mem_map.mp lower_first_marker
      unfold Tile.Construction.Passes.Out.BtermLiftJ.bodyM
      simp only [List.map_append, List.map_map, Function.comp_def]
      refine List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, ?_, ?_⟩))
      · exact List.mem_append_left _ (List.mem_append_left _ hx)
      · simp only [Tile.Construction.Passes.Out.BtermLiftJ.toMove, hx1]
    · simp only [final, decide_false]
      simp only [Bool.false_eq_true, if_false]
      obtain ⟨x, hx, hx1⟩ := List.mem_map.mp lower_middle_marker
      have hseg := segsM_mem m (c + 1) (by omega) (by omega) x
        (List.mem_append_left _ (List.mem_append_left _ hx))
      unfold Tile.Construction.Passes.Out.BtermLiftJ.bodyM
      simp only [List.map_append]
      refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
      refine List.mem_map.mpr ⟨_, hseg, ?_⟩
      simp only [Tile.Construction.Passes.Out.BtermLiftJ.toMove, hx1]
  · obtain ⟨x, hx, hx1⟩ := List.mem_map.mp head_stop
    unfold Tile.Construction.Passes.Out.BtermLiftJ.bodyM
    simp only [List.map_append, List.map_map, Function.comp_def]
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨x, hx, ?_⟩)))
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.toMove, hx1]

/-- The TRAVEL route positions contain the keyed return body positions. -/
theorem travel_route_mem (word : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) word.bits) = some (.live key))
    (turn : Fin 4) (q : Position 3)
    (hq : q ∈ (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1)).map Prod.fst) :
    q ∈ ((SourcePiece.travelRoute word p mode key live).moves turn).map Prod.fst := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
  simp only [SourcePiece.moves, Tile.Construction.Travel.J.trvRoute,
      Tile.Construction.Travel.J.outRouteRL, List.map_map,
    List.map_cons, Function.comp_def]
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m, hm, ?_⟩)
  rfl

/-- A `(0,17,0)` read guard is the north-shifted store cell of its written bit. -/
theorem read_cell_eq (L c : Nat) (hc : c < L) (w : Bool) :
    Position.translate (columnOrigin L c) (pos 2 (Tile.Construction.Passes.Delay.Store.sourceStoreY
        w + 1) 0) =
      pos 0 17 0 + Position.translate (columnOrigin L c)
          (Tile.Construction.Passes.Delay.Driver.readGuard w) := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc]
  cases w <;> funext d <;> fin_cases d <;>
    simp [Tile.Construction.Passes.Delay.Driver.readGuard,
        Tile.Construction.Passes.Delay.Store.sourceStoreY,
      Position.translate, pos] <;> ring

/-! ### TRAVEL targets -/

theorem travel_target (gate : Occurrence) (word : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) word.bits) = some (.live key))
    (piece : gate.source = .travelRoute word p mode key live)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    context.word.bits = Engine.output (.travel mode) word.bits ∧
      frame = gate.frame.shift (pos 0 17 0) := by
  rw [piece] at target
  simp only [SourcePiece.handoff, travelReceiver, Option.some.injEq] at target
  split at target <;>
    · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at target
      obtain ⟨rfl, rfl⟩ := target
      exact ⟨by simp only [WordVersion.write, SourcePiece.output, DelayRun.word,
        Tile.Construction.Passes.Delay.Word.stageRow], rfl⟩

/-- The TRAVEL station family of one word, parity and mode. -/
def travelFamily (word : WordVersion) (parity : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) : StationFamily code hcode hseed word.bits.length
        where
  st c := .travelStation word parity mode c
  notOut _ := trivial
  join c b h _ := by
    cases h with
    | travelNext _ _ _ c' _ column => exact ⟨c', column.symm, rfl⟩
  notEntry c r hr pos := by
    intro h
    simp only [IsEntry, hr] at h
    omega

/-- **TRAVEL strip writers.** -/
theorem travel_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (word : WordVersion) (parity : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) word.bits) = some (.live key))
    (piece : gate.source = .travelRoute word parity mode key live)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    StripWriters T p hp gate context frame := by
  obtain ⟨hbits, rfl⟩ := travel_target gate word parity mode key live piece context frame target
  have hnot : NotOutStation gate.source := by rw [piece]; trivial
  have nonempty : word.bits ≠ [] := by
    have h := gate.nonemptyWord
    rw [piece] at h
    exact h
  have hL : 0 < word.bits.length := List.length_pos_of_ne_nil nonempty
  have hlen : context.word.bits.length = word.bits.length := by
    rw [hbits, Tile.Construction.Passes.Delay.Generation.output_length]
  -- writers at route cells and at station read cells
  let W : Position 3 → Prop := fun q =>
    q ∈ (gate.source.moves gate.frame.turn).map Prod.fst ∨
    ∃ (c : Fin word.bits.length)
      (index : Fin ((SourcePiece.travelStation word parity mode c).moves gate.frame.turn).length),
      (((SourcePiece.travelStation word parity mode c).moves gate.frame.turn).get index).1 = q
  have hW : ∀ q, W q →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p) (w : Occurrence),
        (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing w ∧
        w.source.context = gate.source.context ∧ w.frame = gate.frame ∧
        w.position = gate.frame.place q := by
    intro q hq
    rcases hq with hq | ⟨c, index, hindex⟩
    · exact route_site_writer T p hp gate registered hnot last q hq
    · obtain ⟨a, ha, w, hw, ws, wf, wi⟩ :=
        route_station_writer T (travelFamily (code := code) (hcode := hcode) (hseed := hseed)
          word parity mode) p hp gate registered hnot
          (fun r' hr' h => by simp only [IsEntry, hr', piece] at h)
          (fun b h => by
            rw [piece] at h
            cases h with
            | travelReset _ _ _ c column => exact ⟨c, column, rfl⟩)
          c index
      refine ⟨a, le_of_lt ha, w, hw, by rw [ws, piece]; rfl, wf, ?_⟩
      rw [writer_position w _ gate.frame index ws wf wi]
      change gate.frame.place (((SourcePiece.travelStation word parity mode c).moves
        gate.frame.turn).get index).1 = _
      rw [hindex]
  obtain ⟨hmarker, hstopCell⟩ := bodyM_cells (word.bits.length - 1)
  have hroute : ∀ q, q ∈ (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1)).map
      Prod.fst → W q := by
    intro q hq
    left
    rw [piece]
    exact travel_route_mem word parity mode key live gate.frame.turn q hq
  have exitCell : ∀ c : Nat, c < word.bits.length →
      pos 0 17 0 + Position.translate (columnOrigin word.bits.length c)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide (c + 1 = word.bits.length))) =
      Tile.Construction.Passes.Out.BtermLiftJ.P ((if decide (c + 1 = word.bits.length - 1 + 1) then
        ((0, 18, 1) : Tile.Construction.Passes.Out.BtermLiftJ.Pt) else (0, 19, 0)) +
            Tile.Construction.Passes.Out.BtermLiftJ.sh (c + 1)) := by
    intro c hc
    have hd : decide (c + 1 = word.bits.length - 1 + 1) = decide (c + 1 = word.bits.length) := by
      congr 1; apply propext; omega
    rw [hd, Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc]
    cases decide (c + 1 = word.bits.length) <;> funext d <;> fin_cases d <;>
      simp [Tile.Construction.Passes.Delay.Driver.exitGuard, Position.translate, pos,
          Tile.Construction.Passes.Out.BtermLiftJ.P,
        Tile.Construction.Passes.Out.BtermLiftJ.sh] <;> ring
  refine strip_writers_of_cells T p hp gate context (pos 0 17 0) W hW ?_ ?_ ?_ ?_
  · -- read: the station store cell
    intro column
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc : cv < word.bits.length := by rw [← hcv, ← hlen]; exact column.isLt
    have hb : context.word.bits.get column = Tile.Construction.Travel.TrvControl.written
        (Engine.stateAt (.travel mode) word.bits cv) (word.bits[cv]'hc) := by
      rw [← Tile.Construction.Travel.AdjacentConsistent.travel_output_get word.bits mode cv hc]
      have e := Tile.Construction.Tower.PredCell.get_congr_list hbits column
        ⟨cv, by rw [Tile.Construction.Passes.Delay.Generation.output_length]; exact hc⟩ hcv
      rw [e]
      rfl
    right
    have hstore := store_cell_mem parity (Engine.stateAt (.travel mode) word.bits cv)
      (word.bits[cv]'hc)
    obtain ⟨m, hm, hm1⟩ := List.mem_map.mp hstore
    have member : (Position.translate (columnOrigin word.bits.length cv) m.1,
        plainTile gate.frame.turn m.2) ∈
        (SourcePiece.travelStation word parity mode ⟨cv, hc⟩).moves gate.frame.turn := by
      simp only [SourcePiece.moves, shiftMoves, List.map_map, Function.comp_def]
      exact List.mem_map.mpr ⟨m, hm, rfl⟩
    obtain ⟨index, hindex⟩ := List.mem_iff_get.mp member
    refine ⟨⟨cv, hc⟩, index, ?_⟩
    rw [hindex, hm1, hb, hcv, hlen]
    exact read_cell_eq _ _ hc _
  · intro column
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc : cv < word.bits.length := by rw [← hcv, ← hlen]; exact column.isLt
    simp only [hcv, hlen]
    rw [exitCell cv hc]
    exact hroute _ (hmarker cv (by omega))
  · simp only [hlen]
    have hc : word.bits.length - 1 < word.bits.length := by omega
    have e : pos 0 17 0 + Position.translate (columnOrigin word.bits.length (word.bits.length - 1))
        (pos 31 1 1) = pos 0 17 0 + Position.translate
          (columnOrigin word.bits.length (word.bits.length - 1))
          (Tile.Construction.Passes.Delay.Driver.exitGuard (decide
              (word.bits.length - 1 + 1 = word.bits.length))) := by
      have hd : decide (word.bits.length - 1 + 1 = word.bits.length) = true := by
        simp only [decide_eq_true_eq]; omega
      rw [hd]; rfl
    rw [e, exitCell _ hc]
    exact hroute _ (hmarker _ (le_refl _))
  · have e : pos 0 17 0 + pos (-1) 8 4 = Tile.Construction.Passes.Out.BtermLiftJ.P
      ((0, 25, 4) + Tile.Construction.Passes.Out.BtermLiftJ.sh 0) := by
      funext d
      fin_cases d <;> simp [pos, Tile.Construction.Passes.Out.BtermLiftJ.P,
          Tile.Construction.Passes.Out.BtermLiftJ.sh]
    rw [e]
    exact hroute _ hstopCell

#print axioms strip_writers_of_cells
#print axioms store_cell_mem
#print axioms lower_middle_marker
#print axioms lower_first_marker
#print axioms head_stop
#print axioms bodyM_cells
#print axioms travel_route_mem
#print axioms travel_target
#print axioms travel_strip_writers

end Tile.Construction.Travel.StripWriters
