/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOutgoingStripCover
import Tile.Section4.Round3.R5StarIncomingExitCap
import Tile.Section4.Round3.R5StarIncomingReadCover
import Tile.Section4.Round3.R5StarOutgoingEnvelope

/-!
# TDN.j → TDN.(j+1): the next strip is written by the actual completed TDN.j pass

The handoff from an actual completed TDN route of pass `j < 11` targets TDN pass `j+1` on the
unchanged word in the frame `gate.frame.shift (0,17,-7)`. Every non-parent need of that strip has an
actual registered writer of the same TDN pass and frame, not later than the gate:

* read `c`: the native station key `keySourceCell b = (2,17|19,-7)` of TDN station `c`
  (`R5StarIncomingReadGeometry.stationReadMove_index`), registered by
  `R5StarOutgoingStationChain.route_station_writer`;
* exit `c` and cap: the lower route entries `(31,19,-7)` / `(31,18,-6)` of segment `c`
  (`R5StarIncomingExitCap.lower_entry_route`);
* stop: the route head marker `(-1,25,-3)` (`R5StarTdnRouteWriters.route_marker_mem`);
  route cells are registered by `R5StarOutgoingPassWriters.completed_piece_writer`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTdnStripWriters

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarOutgoingSource
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep
open R5StarOutgoingPassWriters R5StarOutgoingStationChain R5StarOutgoingStripCover

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The TDN station family of one word, pass and parity. -/
def tdnFamily (word : WordVersion) (pass : Fin 12) (parity : Bool) :
    StationFamily code hcode hseed word.bits.length where
  st c := .tdnStation word pass parity c
  notOut _ := trivial
  join c b h _ := by
    cases h with
    | tdnNext _ _ _ c' _ column => exact ⟨c', column.symm, rfl⟩
  notEntry c r hr pos := by
    intro h
    simp only [IsEntry, hr] at h
    omega

/-- The TDN handoff below pass 11 keeps the word bits and shifts by `(0,17,-7)`. -/
theorem tdn_target (gate : Occurrence) (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (piece : gate.source = .tdnRoute word pass parity)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    context.word.bits = word.bits ∧ frame = gate.frame.shift (pos 0 17 (-7)) := by
  rw [piece] at target
  simp only [SourcePiece.handoff] at target
  split at target
  · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at target
    obtain ⟨rfl, rfl⟩ := target
    exact ⟨by simp only [WordVersion.write, SourcePiece.output,
      R5StarOutgoingEnvelope.tdn_output], rfl⟩
  · simp at target

/-- A literal route-list site of a completed registered TDN route has a registered writer. -/
theorem route_site_writer {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (hnot : NotOutStation gate.source)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (q : Position 3) (listed : q ∈ (gate.source.moves gate.frame.turn).map Prod.fst) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p) (w : Occurrence),
      (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing w ∧
      w.source.context = gate.source.context ∧ w.frame = gate.frame ∧
      w.position = gate.frame.place q := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp listed
  obtain ⟨index, hindex⟩ := List.mem_iff_get.mp hm
  obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ :=
    completed_piece_writer T p hp gate registered hnot last index
  exact ⟨a, ha, w, hw, congrArg SourcePiece.context ws, wf, by rw [wpos, hindex]⟩

/-- The exit/cap guard of segment `j` lies on the TDN route body. -/
theorem route_guard_mem (word : WordVersion) (pass : Fin 12) (parity : Bool) (turn : Fin 4)
    (j : Nat) (bound : j < word.bits.length) :
    pos 0 17 (-7) + Position.translate (pos (32 * (j : Int)) 0 0)
        (Tile.Section4.U4.DelayStructuralPassDriver.exitGuard (decide (j + 1 = word.bits.length))) ∈
      ((SourcePiece.tdnRoute word pass parity).moves turn).map Prod.fst := by
  have localEntry : ∃ entry ∈ R5TdnRouteJ.eLo (decide (j + 1 = word.bits.length)),
      entry.c = (if decide (j + 1 = word.bits.length) then (31, 18, -6) else (31, 19, -7)) := by
    cases decide (j + 1 = word.bits.length)
    · exact R5StarIncomingExitCap.lower_exit_entry
    · exact R5StarIncomingExitCap.lower_cap_entry
  obtain ⟨entry, member, position⟩ := localEntry
  let M := GlueLift.liftTile (d := 3) (R5TdnRouteJ.spellT pass parity)
  have hbody := R5StarIncomingExitCap.lower_entry_route M word.bits.length j bound entry member
  simp only [SourcePiece.moves, List.map_map, Function.comp_def]
  refine List.mem_map.mpr ⟨_, hbody, ?_⟩
  change R5OutBtermLiftJ.P (entry.c + R5TdnRouteJ.sh32 (j : Int)) = _
  rw [position]
  cases decide (j + 1 = word.bits.length) <;> funext d <;> fin_cases d <;>
    simp [R5OutBtermLiftJ.P, R5TdnRouteJ.sh32, Tile.Section4.U4.DelayStructuralPassDriver.exitGuard,
      Position.translate, pos] <;> ring

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **TDN strip writers.** -/
theorem tdn_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (piece : gate.source = .tdnRoute word pass parity)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    StripWriters T p hp gate context frame := by
  obtain ⟨hbits, hframe⟩ := tdn_target gate word pass parity piece context frame target
  subst hframe
  have hnot : NotOutStation gate.source := by rw [piece]; trivial
  have nonempty : word.bits ≠ [] := by
    have h := gate.nonemptyWord
    rw [piece] at h
    exact h
  have hL : 0 < word.bits.length := List.length_pos_of_ne_nil nonempty
  intro need member notParent
  rcases strip_cases context.word _ member with ⟨column, hread | hexit⟩ | hcap | hstop | hpar
  · -- read: the native station key of the same column
    let col : Fin word.bits.length := ⟨column.val, hbits ▸ column.isLt⟩
    have hb : context.word.bits.get column = word.bits.get col :=
      R5StarPredCell.get_congr_list hbits column col rfl
    obtain ⟨index, hindex⟩ :=
      R5StarIncomingReadGeometry.stationReadMove_index word pass parity col gate.frame.turn
    obtain ⟨a, ha, w, hw, ws, wf, wi⟩ :=
      route_station_writer T (tdnFamily (code := code) (hcode := hcode) (hseed := hseed)
        word pass parity) p hp gate registered hnot
        (fun r' hr' h => by simp only [IsEntry, hr', piece] at h)
        (fun b h => by
          rw [piece] at h
          cases h with
          | tdnReset _ _ _ c column => exact ⟨c, column, rfl⟩)
        col index
    refine ⟨a, le_of_lt ha, w, hw, by rw [ws, piece]; rfl, wf, ?_⟩
    rw [writer_position w _ gate.frame index ws wf wi]
    change gate.frame.place (((SourcePiece.tdnStation word pass parity col).moves
      gate.frame.turn).get index).1 = _
    have hlen : context.word.bits.length = word.bits.length := congrArg List.length hbits
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    rw [hb, hcv] at hread
    rw [hindex, hread]
    simp only [R5StarIncomingReadGeometry.stationReadMove]
    rw [R5StarPredSeams.frame_shift_place, hlen, ← hcv]
    congr 1
    rw [R5StarFupLinks.columnOrigin_eq col.isLt]
    cases word.bits.get col <;> funext d <;> fin_cases d <;>
      simp [R5NativeKeyParams.keySourceCell, Tile.Section4.U4.DelayStructuralPassDriver.readGuard,
        Position.translate, pos, col] <;> ring
  · -- exit: the lower route entry of segment `column`
    have hlen : context.word.bits.length = word.bits.length := congrArg List.length hbits
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc : cv < word.bits.length := by rw [← hcv, ← hlen]; exact column.isLt
    rw [hcv] at hexit
    obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ :=
      route_site_writer T p hp gate registered hnot last _
        (by rw [piece]; exact route_guard_mem word pass parity gate.frame.turn cv hc)
    refine ⟨a, ha, w, hw, ws, wf, ?_⟩
    rw [wpos, hexit]
    simp only []
    rw [R5StarPredSeams.frame_shift_place, hlen, R5StarFupLinks.columnOrigin_eq hc]
  · -- cap: the final lower route entry
    have hc : word.bits.length - 1 < word.bits.length := by omega
    have hfinal : decide (word.bits.length - 1 + 1 = word.bits.length) = true := by
      simp only [decide_eq_true_eq]; omega
    have listed := route_guard_mem word pass parity gate.frame.turn (word.bits.length - 1) hc
    rw [hfinal] at listed
    obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ :=
      route_site_writer T p hp gate registered hnot last _ (by rw [piece]; exact listed)
    refine ⟨a, ha, w, hw, ws, wf, ?_⟩
    have hlen : context.word.bits.length = word.bits.length := congrArg List.length hbits
    rw [wpos, hcap]
    simp only []
    rw [R5StarPredSeams.frame_shift_place, hlen, R5StarFupLinks.columnOrigin_eq hc]
    rfl
  · -- stop: the route head marker
    obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ :=
      route_site_writer T p hp gate registered hnot last _
        (by rw [piece]; exact R5StarTdnRouteWriters.route_marker_mem word pass parity gate.frame.turn)
    refine ⟨a, ha, w, hw, ws, wf, ?_⟩
    rw [wpos, hstop]
    simp only []
    rw [R5StarPredSeams.frame_shift_place]
    congr 1
    funext d
    fin_cases d <;> simp [pos]
  · subst hpar
    exact (notParent rfl).elim

#print axioms tdn_target
#print axioms route_site_writer
#print axioms route_guard_mem
#print axioms tdn_strip_writers

end Tile.Section4.Round3.R5StarTdnStripWriters
