/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Tdn.StripWriters

/-!
# TDM.j → TDM.(j+1) and TDM.3 → DELAY: the next strip is written by the completed TDM.j pass

Both handoffs of an actual completed TDM route keep the word bits and shift the frame by
`(0,17,-7)` (the DELAY generation-zero word is the handed word). The TDM route body is the TDN
negative-shear route body with other labels, so exits, cap and stop are its lower entries and head
marker as for TDN. The read guard of column `c` is the TDM station's store cell `(2,16|18,0)`,
north-shifted to `(2,17|19,0)` and outer-sheared to `(2,17|19,-7)`: the native key cell.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StripWriters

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

/-- The TDM station family of one word, pass, mode and parity. -/
def tdmFamily (word : WordVersion) (pass : Fin 3) (mode parity : Bool) :
    StationFamily code hcode hseed word.bits.length where
  st c := .tdmStation word pass mode parity c
  notOut _ := trivial
  join c b h _ := by
    cases h with
    | tdmNext _ _ _ _ c' _ column => exact ⟨c', column.symm, rfl⟩
  notEntry c r hr pos := by
    intro h
    simp only [IsEntry, hr] at h
    omega

/-- Both TDM handoffs keep the word bits and shift by `(0,17,-7)`. -/
theorem tdm_target (gate : Occurrence) (word : WordVersion) (pass : Fin 3) (mode parity : Bool)
    (piece : gate.source = .tdmRoute word pass mode parity)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    context.word.bits = word.bits ∧ frame = gate.frame.shift (pos 0 17 (-7)) := by
  rw [piece] at target
  simp only [SourcePiece.handoff] at target
  split at target
  · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at target
    obtain ⟨rfl, rfl⟩ := target
    exact ⟨by simp only [WordVersion.write, SourcePiece.output,
      Tile.Construction.Passes.Delay.Generation.tdm_output], rfl⟩
  · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at target
    obtain ⟨rfl, rfl⟩ := target
    exact ⟨by simp only [DelayRun.word, Tile.Construction.Passes.Delay.Word.stageRow,
        WordVersion.write,
      SourcePiece.output, Tile.Construction.Passes.Delay.Generation.tdm_output], rfl⟩

/-- The exit/cap guard of segment `j` lies on the TDM route body. -/
theorem route_guard_mem (word : WordVersion) (pass : Fin 3) (mode parity : Bool) (turn : Fin 4)
    (j : Nat) (bound : j < word.bits.length) :
    pos 0 17 (-7) + Position.translate (pos (32 * (j : Int)) 0 0)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide (j + 1 = word.bits.length))) ∈
      ((SourcePiece.tdmRoute word pass mode parity).moves turn).map Prod.fst := by
  obtain ⟨entry, member, position⟩ := lower_guard_entry (j + 1 = word.bits.length)
  let M := GlueLift.liftTile (d := 3) (tdmRouteSpell pass mode parity)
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

/-- The inherited head marker lies on every TDM route body. -/
theorem route_marker_mem (word : WordVersion) (pass : Fin 3) (mode parity : Bool)
    (turn : Fin 4) :
    pos (-1) 25 (-3) ∈ ((SourcePiece.tdmRoute word pass mode parity).moves turn).map Prod.fst := by
  obtain ⟨entry, member, position, _⟩ := Tile.Construction.Passes.Tdn.RouteJ.marker_ent
  let mapTile := GlueLift.liftTile (d := 3) (tdmRouteSpell pass mode parity)
  have hbody : Tile.Construction.Passes.Tdn.RouteJ.mvS mapTile
      (Tile.Construction.Passes.Tdn.RouteJ.sh32 0) entry ∈
      Tile.Construction.Passes.Tdn.RouteJ.routeBody mapTile word.bits.length :=
    List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨entry, member, rfl⟩))
  simp only [SourcePiece.moves, List.map_map, Function.comp_def]
  refine List.mem_map.mpr ⟨_, hbody, ?_⟩
  simp only [Tile.Construction.Passes.Tdn.RouteJ.mvS, position,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero, add_zero] <;> rfl

/-- The raw TDM store cell `(2, sourceStoreY b, 0)`. -/
theorem store_cell_mem (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool) :
    pos 2 (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 0 ∈
      (Tile.Construction.Passes.Tdm.North.rawNative j mode p b).map Prod.fst := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdm.North.rawNative, Tile.Construction.Passes.Tdm.North.store]

/-- The native north17 patch keeps every raw cell, north-shifted. -/
theorem native_cell_mem (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool)
    (q : Position 3)
    (h : q ∈ (Tile.Construction.Passes.Tdm.North.rawNative j mode p b).map Prod.fst) :
    Tile.Construction.Passes.Tdm.North.northShift (Tile.Construction.Passes.Tdm.North.sourceStoreY
        b) q ∈
      (Tile.Construction.Passes.Tdm.North.nativeStation j mode p b).map Prod.fst := by
  obtain ⟨⟨q', t⟩, hm, rfl⟩ := List.mem_map.mp h
  unfold Tile.Construction.Passes.Tdm.North.nativeStation
  rw [List.map_flatMap]
  refine List.mem_flatMap.mpr ⟨(q', t), hm, ?_⟩
  dsimp only
  split_ifs <;> simp

/-- The outer shear keeps every native cell, outer-shifted. -/
theorem station_cell_mem (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool)
    (q : Position 3)
    (h : q ∈ (Tile.Construction.Passes.Tdm.North.nativeStation j mode p b).map Prod.fst) :
    Tile.Construction.Passes.Tdm.StationShear.outerShift q ∈
      (Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mode p b).map Prod.fst := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
  unfold Tile.Construction.Passes.Out.OutgoingSource.tdmStation
  refine List.mem_map.mpr ⟨Tile.Construction.Passes.Tdm.StationShear.outerBaseMove j mode p b m,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨m, hm, ?_⟩)), rfl⟩
  dsimp only
  split_ifs <;> simp

/-- **The TDM read key** is the native key cell. -/
theorem key_cell_mem (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool) :
    Tile.Construction.Native.KeyParams.keySourceCell b ∈
      (Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mode p b).map Prod.fst := by
  have h := station_cell_mem j mode p b _ (native_cell_mem j mode p b _ (store_cell_mem j mode p b))
  have e : Tile.Construction.Passes.Tdm.StationShear.outerShift
      (Tile.Construction.Passes.Tdm.North.northShift
      (Tile.Construction.Passes.Tdm.North.sourceStoreY b)
          (pos 2 (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 0)) =
      Tile.Construction.Native.KeyParams.keySourceCell b := by
    cases b <;> funext d <;> fin_cases d <;>
      simp [Tile.Construction.Passes.Tdm.StationShear.outerShift,
          Tile.Construction.Passes.Tdm.North.northShift,
        Tile.Construction.Passes.Tdm.North.sourceStoreY,
            Tile.Construction.Native.KeyParams.keySourceCell, pos]
  rwa [e] at h

/-- The read key move of a TDM column station, as a literal source index. -/
theorem station_key_index (word : WordVersion) (pass : Fin 3) (mode parity : Bool)
    (column : Fin word.bits.length) (turn : Fin 4) :
    ∃ index : Fin ((SourcePiece.tdmStation word pass mode parity column).moves turn).length,
      (((SourcePiece.tdmStation word pass mode parity column).moves turn).get index).1 =
        Position.translate (columnOrigin word.bits.length column.val)
          (Tile.Construction.Native.KeyParams.keySourceCell (word.bits.get column)) := by
  have h := key_cell_mem pass mode parity (word.bits[column.val]'column.isLt)
  obtain ⟨m, hm, hq⟩ := List.mem_map.mp h
  have member : (Position.translate (columnOrigin word.bits.length column.val) m.1,
      plainTile turn m.2) ∈ (SourcePiece.tdmStation word pass mode parity column).moves turn := by
    simp only [SourcePiece.moves, shiftMoves, List.map_map, Function.comp_def]
    exact List.mem_map.mpr ⟨m, hm, rfl⟩
  obtain ⟨index, hindex⟩ := List.mem_iff_get.mp member
  refine ⟨index, ?_⟩
  rw [hindex]
  simp only [hq, List.get_eq_getElem]

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **TDM strip writers.** -/
theorem tdm_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (word : WordVersion) (pass : Fin 3) (mode parity : Bool)
    (piece : gate.source = .tdmRoute word pass mode parity)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    StripWriters T p hp gate context frame := by
  obtain ⟨hbits, hframe⟩ := tdm_target gate word pass mode parity piece context frame target
  subst hframe
  have hnot : NotOutStation gate.source := by rw [piece]; trivial
  have nonempty : word.bits ≠ [] := by
    have h := gate.nonemptyWord
    rw [piece] at h
    exact h
  have hL : 0 < word.bits.length := List.length_pos_of_ne_nil nonempty
  have hlen : context.word.bits.length = word.bits.length := congrArg List.length hbits
  intro need member notParent
  rcases strip_cases context.word _ member with ⟨column, hread | hexit⟩ | hcap | hstop | hpar
  · -- read: the TDM station key of the same column
    let col : Fin word.bits.length := ⟨column.val, hbits ▸ column.isLt⟩
    have hb : context.word.bits.get column = word.bits.get col :=
      Tile.Construction.Tower.PredCell.get_congr_list hbits column col rfl
    obtain ⟨index, hindex⟩ := station_key_index word pass mode parity col gate.frame.turn
    obtain ⟨a, ha, w, hw, ws, wf, wi⟩ :=
      route_station_writer T (tdmFamily (code := code) (hcode := hcode) (hseed := hseed)
        word pass mode parity) p hp gate registered hnot
        (fun r' hr' h => by simp only [IsEntry, hr', piece] at h)
        (fun b h => by
          rw [piece] at h
          cases h with
          | tdmReset _ _ _ _ c column => exact ⟨c, column, rfl⟩)
        col index
    refine ⟨a, le_of_lt ha, w, hw, by rw [ws, piece]; rfl, wf, ?_⟩
    rw [writer_position w _ gate.frame index ws wf wi]
    change gate.frame.place (((SourcePiece.tdmStation word pass mode parity col).moves
      gate.frame.turn).get index).1 = _
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    rw [hb, hcv] at hread
    rw [hindex, hread]
    simp only []
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place, hlen, ← hcv]
    congr 1
    rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq col.isLt]
    cases word.bits.get col <;> funext d <;> fin_cases d <;>
      simp [Tile.Construction.Native.KeyParams.keySourceCell,
          Tile.Construction.Passes.Delay.Driver.readGuard,
        Position.translate, pos, col] <;> ring
  · -- exit: the lower route entry of segment `column`
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc : cv < word.bits.length := by rw [← hcv, ← hlen]; exact column.isLt
    rw [hcv] at hexit
    obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ :=
      route_site_writer T p hp gate registered hnot last _
        (by rw [piece]; exact route_guard_mem word pass mode parity gate.frame.turn cv hc)
    refine ⟨a, ha, w, hw, ws, wf, ?_⟩
    rw [wpos, hexit]
    simp only []
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place, hlen,
        Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc]
  · -- cap: the final lower route entry
    have hc : word.bits.length - 1 < word.bits.length := by omega
    have hfinal : decide (word.bits.length - 1 + 1 = word.bits.length) = true := by
      simp only [decide_eq_true_eq]; omega
    have listed := route_guard_mem word pass mode parity gate.frame.turn (word.bits.length - 1) hc
    rw [hfinal] at listed
    obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ :=
      route_site_writer T p hp gate registered hnot last _ (by rw [piece]; exact listed)
    refine ⟨a, ha, w, hw, ws, wf, ?_⟩
    rw [wpos, hcap]
    simp only []
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place, hlen,
        Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc]
    rfl
  · -- stop: the route head marker
    obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ :=
      route_site_writer T p hp gate registered hnot last _
        (by rw [piece]; exact route_marker_mem word pass mode parity gate.frame.turn)
    refine ⟨a, ha, w, hw, ws, wf, ?_⟩
    rw [wpos, hstop]
    simp only []
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place]
    congr 1
    funext d
    fin_cases d <;> simp [pos]
  · subst hpar
    exact (notParent rfl).elim

#print axioms tdm_target
#print axioms route_guard_mem
#print axioms route_marker_mem
#print axioms store_cell_mem
#print axioms native_cell_mem
#print axioms station_cell_mem
#print axioms key_cell_mem
#print axioms station_key_index
#print axioms tdm_strip_writers

end Tile.Construction.Passes.Tdm.StripWriters
