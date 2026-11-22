/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Out.OutgoingStripCover
import Tile.Construction.Passes.Tdn.IncomingExitCap
import Tile.Construction.Passes.Tdn.IncomingReadCover
import Tile.Construction.Passes.Out.OutgoingEnvelope

/-!
# TDN.j → TDN.(j+1): the next strip is written by the actual completed TDN.j pass

The handoff from an actual completed TDN route of pass `j < 11` targets TDN pass `j+1` on the
unchanged word in the frame `gate.frame.shift (0,17,-7)`. Every non-parent need of that strip has an
actual registered writer of the same TDN pass and frame, not later than the gate:

* read `c`: the native station key `keySourceCell b = (2,17|19,-7)` of TDN station `c`
  (`Tile.Construction.Passes.Tdn.IncomingReadGeometry.stationReadMove_index`), registered by
  `Tile.Construction.Passes.Out.OutgoingStationChain.route_station_writer`;
* exit `c` and cap: the lower route entries `(31,19,-7)` / `(31,18,-6)` of segment `c`
  (`Tile.Construction.Passes.Tdn.IncomingExitCap.lower_entry_route`);
* stop: the route head marker `(-1,25,-3)`
  (`Tile.Construction.Passes.Tdn.RouteWriters.route_marker_mem`); route cells are registered by
  `Tile.Construction.Passes.Out.OutgoingPassWriters.completed_piece_writer`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StripWriters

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
      Tile.Construction.Passes.Out.OutgoingEnvelope.tdn_output], rfl⟩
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

/-- The lower-first route entry at the exit guard (`q` false) or at the final cap (`q` true). -/
theorem lower_guard_entry (q : Prop) [Decidable q] :
    ∃ entry ∈ Tile.Construction.Passes.Tdn.RouteJ.eLo (decide q),
      entry.c = (if decide q then (31, 18, -6) else (31, 19, -7)) := by
  by_cases h : q
  · rw [decide_eq_true h, if_pos (Eq.refl true)]
    exact Tile.Construction.Passes.Tdn.IncomingExitCap.lower_cap_entry
  · rw [decide_eq_false h, if_neg Bool.false_ne_true]
    exact Tile.Construction.Passes.Tdn.IncomingExitCap.lower_exit_entry

/-- The exit/cap guard of segment `j` lies on the TDN route body. -/
theorem route_guard_mem (word : WordVersion) (pass : Fin 12) (parity : Bool) (turn : Fin 4)
    (j : Nat) (bound : j < word.bits.length) :
    pos 0 17 (-7) + Position.translate (pos (32 * (j : Int)) 0 0)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide (j + 1 = word.bits.length))) ∈
      ((SourcePiece.tdnRoute word pass parity).moves turn).map Prod.fst := by
  obtain ⟨entry, member, position⟩ := lower_guard_entry (j + 1 = word.bits.length)
  let M := GlueLift.liftTile (d := 3) (Tile.Construction.Passes.Tdn.RouteJ.spellT pass parity)
  have hbody := Tile.Construction.Passes.Tdn.IncomingExitCap.lower_entry_route M word.bits.length j
      bound entry member
  simp only [SourcePiece.moves, List.map_map, Function.comp_def]
  refine List.mem_map.mpr ⟨_, hbody, ?_⟩
  change Tile.Construction.Passes.Out.BtermLiftJ.P (entry.c +
      Tile.Construction.Passes.Tdn.RouteJ.sh32 (j : Int)) = _
  rw [position]
  cases decide (j + 1 = word.bits.length) <;> funext d <;> fin_cases d <;>
    simp [Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Tdn.RouteJ.sh32,
        Tile.Construction.Passes.Delay.Driver.exitGuard,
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
      Tile.Construction.Tower.PredCell.get_congr_list hbits column col rfl
    obtain ⟨index, hindex⟩ :=
      Tile.Construction.Passes.Tdn.IncomingReadGeometry.stationReadMove_index word pass parity col
          gate.frame.turn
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
    simp only [Tile.Construction.Passes.Tdn.IncomingReadGeometry.stationReadMove]
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place, hlen, ← hcv]
    congr 1
    rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq col.isLt]
    cases word.bits.get col <;> funext d <;> fin_cases d <;>
      simp [Tile.Construction.Native.KeyParams.keySourceCell,
          Tile.Construction.Passes.Delay.Driver.readGuard,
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
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place, hlen,
        Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc]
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
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place, hlen,
        Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc]
    rfl
  · -- stop: the route head marker
    obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ :=
      route_site_writer T p hp gate registered hnot last _
        (by rw [piece]; exact Tile.Construction.Passes.Tdn.RouteWriters.route_marker_mem word pass
                parity gate.frame.turn)
    refine ⟨a, ha, w, hw, ws, wf, ?_⟩
    rw [wpos, hstop]
    simp only []
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place]
    congr 1
    funext d
    fin_cases d <;> simp [pos]
  · subst hpar
    exact (notParent rfl).elim

#print axioms tdn_target
#print axioms route_site_writer
#print axioms route_guard_mem
#print axioms tdn_strip_writers

end Tile.Construction.Passes.Tdn.StripWriters
