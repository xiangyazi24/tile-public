/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainTdmBox

@[expose] public section


/-!
# The TDM position schedule is the `TDN.k` pass schedule

`R5ChainTdmBox.tdmSched p b w u` is assembled from the cell tables of
`PassDriverTdnKTables` (`stationCells`, `prefixCells`, `segCells`,
`headCells`).  The `TDN.k` pass `PassDriverTdnKPass.fullSched j S p b w u` is
assembled from the entry tables `stationTable j p`, `prefixTable j p`,
`segTable j p`, `headTable j p` of the same module, which are those cells
zipped with the rows of `TDN.(j+1)` (`mkE`).

**`tdnk_fullSched_positions`**: for every `j : Fin 12`, every parity `p`, every
word `b :: w` and every base `u`, the positions of the placements of
`fullSched j S p b w u`, in order, are exactly `tdmSched p b w u`.

So in Lean: the TDM position schedule used for the chain-3 boxes is the
position schedule of the forced pass `TDN.(j+1)` (`tdnk_pass_forced`), for any
`j`.  What stays in Python (`gen_round5_tdm_lean.py`): that the generator's
TDM pass (`lift.lift_pass('tdm', ..)`, its own tiles and labels) places the
cells of `tdmSched`; no TDM stock or TDM pass driver is in Lean.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainTableEqs

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.PassDriverTDNPieceGenerated
open Tile.Section4.Round3.PassDriverTdnKTables
open Tile.Section4.Round3.PassDriverTdnKPass
open Tile.Section4.Round3.R5ChainTdmBox

/-- Mapping a function of the cell over `mkE cs rs` is mapping it over `cs`. -/
theorem map_mkE_cell {β : Type*} (f : Cell → β) (cs : List Cell) (rs : List ℕ)
    (h : rs.length = cs.length) : (mkE cs rs).map (fun e => f e.cell) = cs.map f := by
  have h1 := congrArg (List.map f) (map_cell_mkE cs rs h)
  rw [List.map_map] at h1
  exact h1

section

variable (j : Fin 12) (S : System 3 Label) (p : Bool) (u : Position 3)

/-! ## Stations -/

theorem st_station_pos (s : Unit) (b : Bool) (k : ℕ) :
    ((stD j p u).stationSchedule S s b k).map (·.position) =
      (stationCells p b).map (fun c => cAt u (slot c k)) := by
  have h1 : ((stD j p u).stationSchedule S s b k).map (·.position) =
      (stationTable j p b).map (fun e => Position.translate ((stD j p u).origin k)
        (Position.translate u (cellPos e.cell))) := by
    show (((((stationTable j p b).map decodeEntry).map (translateMove u)).map
      (translateMove ((stD j p u).origin k))).map (Move.toPlacement S)).map (·.position) = _
    simp only [List.map_map]
    rfl
  rw [h1, ← map_mkE_cell (fun c => cAt u (slot c k)) _ _ (stationRows_length j p b)]
  congr 1
  funext e
  exact st_pos j p u k e.cell

set_option backward.isDefEq.respectTransparency false in
theorem st_positions : ∀ (v : List Bool),
    ((stD j p u).passSchedule S () v).map (·.position) = stationPart p v u
  | [] => rfl
  | b :: w => by
      rw [Driver.passSchedule_cons, List.map_append, st_station_pos j S p u () b w.length]
      have hs : (stD j p u).step () b = () := rfl
      rw [hs, st_positions w]
      simp only [stationPart, sufStations, List.flatMap_cons]

/-! ## Prefix -/

theorem pre_positions : (preSched j S p u).map (·.position) = prefixPart p u := by
  have h1 : (preSched j S p u).map (·.position) =
      (prefixTable j p).map (fun e => cAt u e.cell) := by
    simp only [preSched, piece, List.map_map]
    rfl
  rw [h1]
  exact map_mkE_cell (cAt u) _ _ (prefixRows_length j p)

/-! ## Return segments -/

theorem seg_station_pos (s b : Bool) (n k : ℕ) (hk : k ≤ n) :
    ((segD j p u n).stationSchedule S s b k).map (·.position) =
      (segCells p s).map (fun c => cAt u (slot c (n - k))) := by
  have h1 : ((segD j p u n).stationSchedule S s b k).map (·.position) =
      (segTable j p s).map (fun e => Position.translate ((segD j p u n).origin k)
        (Position.translate (Position.translate u (west n)) (cellPos e.cell))) := by
    show (((((segTable j p s).map decodeEntry).map
      (translateMove (Position.translate u (west n)))).map
      (translateMove ((segD j p u n).origin k))).map (Move.toPlacement S)).map (·.position) = _
    simp only [List.map_map]
    rfl
  rw [h1, ← map_mkE_cell (fun c => cAt u (slot c (n - k))) _ _ (segRows_length j p s)]
  congr 1
  funext e
  exact sg_pos j p u n k hk e.cell

set_option backward.isDefEq.respectTransparency false in
theorem seg_rest_pos (n : ℕ) : ∀ (v : List Bool), v.length ≤ n →
    ((segD j p u n).passSchedule S false v).map (·.position) =
      (sufStations v).flatMap (fun t => (segCells p (decide (t.2 = n))).map
        (fun c => cAt u (slot c (n - t.2))))
  | [], _ => rfl
  | b :: w, h => by
      simp only [List.length_cons] at h
      rw [Driver.passSchedule_cons, List.map_append,
        seg_station_pos j S p u false b n w.length (by omega)]
      have hs : (segD j p u n).step false b = false := rfl
      rw [hs, seg_rest_pos n w (by omega)]
      have hd : decide (w.length = n) = false := by
        simp only [decide_eq_false_iff_not]; omega
      simp only [sufStations, List.flatMap_cons, hd]

set_option backward.isDefEq.respectTransparency false in
theorem seg_positions (b : Bool) (w : List Bool) :
    (segSched j S p b w u).map (·.position) = segPart p w (b :: w) u := by
  show ((segD j p u w.length).passSchedule S true (b :: w)).map (·.position) = _
  rw [Driver.passSchedule_cons, List.map_append,
    seg_station_pos j S p u true b w.length w.length le_rfl]
  have hs : (segD j p u w.length).step true b = false := rfl
  rw [hs, seg_rest_pos j S p u w.length w le_rfl]
  simp only [segPart, sufStations, List.flatMap_cons, decide_true]

/-! ## Head -/

theorem hd_positions (w : List Bool) :
    (hdSched j S p w u).map (·.position) = headPart p w u := by
  have h1 : (hdSched j S p w u).map (·.position) =
      (headTable j p).map (fun e => cAt u (slot e.cell w.length)) := by
    simp only [hdSched, piece, List.map_map]
    congr 1
    funext e
    exact hd_pos u w.length e.cell
  rw [h1]
  exact map_mkE_cell (fun c => cAt u (slot c w.length)) _ _ (headRows_length j p)

/-! ## The whole pass -/

/-- **The TDM position schedule is the position schedule of the `TDN.(j+1)`
pass**, for every `j : Fin 12`, parity `p`, word `b :: w` and base `u`:
placement for placement, in order. -/
theorem tdnk_fullSched_positions (b : Bool) (w : List Bool) :
    (fullSched j S p b w u).map (·.position) = tdmSched p b w u := by
  have h1 : (passSched j S p b w u).map (·.position) = stationPart p (b :: w) u :=
    st_positions j S p u (b :: w)
  unfold fullSched tdmSched
  rw [List.map_append, List.map_append, List.map_append, h1, pre_positions,
    seg_positions, hd_positions]

end

end Tile.Section4.Round3.R5ChainTableEqs

#print axioms Tile.Section4.Round3.R5ChainTableEqs.tdnk_fullSched_positions
