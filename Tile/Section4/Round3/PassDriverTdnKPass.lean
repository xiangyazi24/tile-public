/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverTdnKTables
public import Tile.Section4.Round3.PassDriver
public import Tile.Section4.Round3.PassDriverShift
public import Tile.Checker.FiniteSingletonRouteHandoff
public import Tile.Checker.FiniteSingletonRouteTranslation
public import Tile.Checker.FiniteSingletonRouteEffect
public import Mathlib.Tactic.Linarith
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Init.Prelude
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Int.Basic
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Defs
import all Init.Core

@[expose] public section


/-!
# The last transfer-down pass `TDN.12` is forced, gate included (Gate 5, the source analysis)

> Generated from `PassDriverTdnPass` by `.tilecc/rebuild/tables/gen_round5_tdn_k_modules.py`:
> every statement is for the pass `j : Fin 12` (`TDN.(j+1)`, a section
> variable), over the tables of `PassDriverTdnKTables`.  Where the text below
> says `TDN.12` / `TDN.11`, read `TDN.(j+1)` / `TDN.j`; `tdn12_` names are `tdnk_`.

`TDN.12` is the writer of the Q6SER delivered input row.  Over the TDN stock (`PassDriverTDNPieceGenerated`: the
`TDN` and `LAND` parts of the R5 wrapper's `lift_r5.f0_parts_r5()`), at
generation parity `p`, over the row `b :: w`
(`n = w.length`), placed at base offset `u`, the pass has four phases, the
same shape as a FUP pass (`PassDriverFupPass`), whose proof this module
follows:

1. the stations (`tdnDriver p`, a `PassDriver.Driver` with one state: `lift.TDN`
   is an identity copy driver), ending at the reset head `(31,2,0)`;
2. the return prefix at slot `0`, ending at `(31,8,4)`;
3. the return segments (`routeDriver p`, one per station, pitch `+32`),
   ending at the head's first tile `(-1,8,6)` of slot `n`;
4. the head at slot `n`, **up to and including the gate** `(-1,18,-7)`,
   whose `zp` face carries the Q6SER launch label; the run ends with the
   Q6SER first LU (parity `nxt`) on the gate's `+z` face `(-1,18,-6)` the
   unique enabled move, not placed (the source analysis §1(b)).

Unlike `PassDriverFupPass.fup_pass_forced_full`, which stops with the head's
last tile the unique enabled move, `tdnk_pass_forced` places that tile (the
gate) too: the checked head route is `headTable p ++ [nextLUEntry p]`
(`PassDriverTdnRouteChecks.gate_route`), so the endpoint is the source analysis §1.4's
"after the PFX gate, before the consumer's LU".

`FullCut` is the hypothesis: the station `PassCut`, the westmost head guard
`(-1,8,4)` occupied (produced by the previous pass `TDN.11`'s head, an entry
fact of `TDN.12`), and every cell of the pass's own return route, head and
next-LU cell vacant.  Every other blocker a later phase needs is produced by an
earlier phase and proved so.

The coverage theorems (`tdnk_covers_*`) place the source analysis §1.2's occupied cells
in the placed schedule, and `tdnk_consumer_frame` evaluates them in the
consumer frame `u = (32 n, -17, 7)`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverTdnKPass

variable (j : Fin 12)

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.PassDriverTDNPieceGenerated
open Tile.Section4.Round3.PassDriverTdnTables (readGuardCell exitGuardCell readGuard
  exitGuard nkey shiftCell keys disjB disjB_sound shiftCell_zero shiftX)
open Tile.Section4.Round3.PassDriverTdnKTables


/-! ## The station driver -/

theorem cellPos_launchParent : cellPos (((-1 : ℤ), (1 : ℤ), (0 : ℤ)) : Cell) = pos (-1) 1 0 := by
  funext axis; fin_cases axis <;> simp [cellPos, pos]

/-- **The station row of `TDN.12` at parity `p`** as a pass driver.  One state:
`lift.TDN.delta[("TDN.12", b)] = (b, "TDN.12")`. -/
def tdnDriver (p : Bool) : Driver 3 Label where
  State := Unit
  step := fun _ _ => ()
  shift := pos (-32) 0 0
  template := fun _ b => (stationTable j p b).map decodeEntry
  first := fun _ _ => decodeEntry ((-1), 1, 1, launchRow j p)
  exit := fun _ _ final => decodeEntry (exitTable j p final)
  carried := fun _ b final => {readGuard b, exitGuard final}
  parent := fun _ _ _ => {pos (-1) 1 0}
  live := fun _ _ => true

theorem tdn_carried_eq (b final : Bool) (p : Bool) :
    ((([readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))] : List Cell).map
        cellPos)).toFinset = (tdnDriver j p).carried () b final ∪ (tdnDriver j p).parent () b final := by
  show ((([readGuardCell b, exitGuardCell final, ((-1:ℤ),(1:ℤ),(0:ℤ))] : List Cell).map
      cellPos)).toFinset =
    ({readGuard b, exitGuard final} : Finset (Position 3)) ∪ {pos (-1) 1 0}
  ext x
  simp [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
    Finset.mem_insert, Finset.mem_singleton, readGuard, exitGuard, cellPos_launchParent]

/-- The separation extent: slab `-1 ≤ x ≤ 31`; the lo face carries the launch
and (parity `o`) the guide column, the hi face the fork and cells with
`z ≥ 6`, `y ≤ 9`. -/
def tdnExtent (p : Bool) : (tdnDriver j p).Extent where
  axis := 0
  lo := -1
  hi := 31
  Lo := fun q => (q 2 ≤ 2 ∧ q ≠ pos (-1) 1 0) ∨ 13 ≤ q 1
  Hi := fun q => q = pos 31 1 0 ∨ (6 ≤ q 2 ∧ q 1 ≤ 9)
  lo_lt_hi := by norm_num
  shift_axis := by simp [tdnDriver, pos]
  extent := by
    intro s b q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    have h := stationTable_extent j p b e he
    simpa [decodeEntry] using h
  lo_face := by
    intro s b q hq hlo
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    have hlo' : e.cell.1 = -1 := by simpa [decodeEntry] using hlo
    rcases stationTable_lo_face j p b e he hlo' with ⟨hz, hne⟩ | hy
    · left
      refine ⟨?_, ?_⟩
      · show cellPos e.cell 2 ≤ 2
        rw [cellPos_two]; exact hz
      · show cellPos e.cell ≠ pos (-1) 1 0
        rw [← cellPos_launchParent]
        exact fun h => hne (cellPos_injective h)
    · right
      show 13 ≤ cellPos e.cell 1
      rw [cellPos_one]; exact hy
  hi_face := by
    intro s b q hq hhi
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    have hhi' : e.cell.1 = 31 := by simpa [decodeEntry] using hhi
    rcases stationTable_hi_face j p b e he hhi' with hcell | ⟨hz, hy⟩
    · left
      show cellPos e.cell = pos 31 1 0
      rw [hcell]
      decide
    · right
      show 6 ≤ cellPos e.cell 2 ∧ cellPos e.cell 1 ≤ 9
      rw [cellPos_two, cellPos_one]
      exact ⟨hz, hy⟩
  faces_apart := by
    rintro q (rfl | ⟨h6, h9⟩) (⟨h1, h2⟩ | h13)
    · apply h2
      funext axis
      fin_cases axis <;> simp [tdnDriver, pos, Position.translate_apply]
    · simp [tdnDriver, pos, Position.translate_apply] at h13
    · simp [tdnDriver, pos, Position.translate_apply] at h1
      omega
    · simp [tdnDriver, pos, Position.translate_apply] at h13
      omega
  exit_extent := by
    intro s b _
    have heq : (tdnDriver j p).exit s b true = decodeEntry (31, 2, 0, resetRow j p) := rfl
    rw [heq]
    show (-1:ℤ) ≤ cellPos ((31:ℤ), (2:ℤ), (0:ℤ)) 0 ∧ cellPos ((31:ℤ), (2:ℤ), (0:ℤ)) 0 ≤ 31
    rw [cellPos_zero]
    norm_num
  exit_lo := by
    intro s b _ h
    exfalso
    have heq : (tdnDriver j p).exit s b true = decodeEntry (31, 2, 0, resetRow j p) := rfl
    rw [heq] at h
    have h' : cellPos ((31:ℤ), (2:ℤ), (0:ℤ)) 0 = (-1:ℤ) := h
    rw [cellPos_zero] at h'
    norm_num at h'

theorem tdnDriver_finalExit (p : Bool) (b : Bool) (w : List Bool) :
    (tdnDriver j p).finalExit () b w = decodeEntry (31, 2, 0, resetRow j p) := rfl

/-! ## A checked piece at any offset -/

/-- A numeric route decoded and placed at offset `v`. -/
def piece (v : Position 3) (route : List Entry) : List (PhysicalMove 3 Label) :=
  route.map (fun e => translateMove v (decodeEntry e))

/-! ## The return segments as a pass driver -/

/-- **The return segments of `TDN.12` at parity `p`**, one per station, pitch
`+32`, state `true` at the east segment. -/
def routeDriver (p : Bool) : Driver 3 Label where
  State := Bool
  step := fun _ _ => false
  shift := pos 32 0 0
  template := fun s _ => (segTable j p s).map decodeEntry
  first := fun s _ => decodeEntry (31, 8, 4, segRow j p s)
  exit := fun _ _ final => decodeEntry (segExit j p final)
  carried := fun _ _ final => {if final then pos (-1) 8 4 else pos (-1) 8 6}
  parent := fun _ _ _ => {pos 31 8 5}
  live := fun _ _ => true

theorem cellPos_mk (x y z : ℤ) : cellPos ((x, y, z) : Cell) = pos x y z := rfl

/-! ## Forced runs between two states -/

section Run

variable {S : System 3 Label}

/-- `Run S st st' P`: one forced prefix from `st` to `st'` placing exactly `P`. -/
def Run (S : System 3 Label) (st st' : S.State) (P : List S.Placement) : Prop :=
  ∃ (n : ℕ) (F : ForcedPrefix S n), F.state 0 = st ∧ F.state (Fin.last n) = st' ∧
    List.ofFn (fun i : Fin n =>
      ({ position := F.pos i, tile := F.tile i } : S.Placement)) = P

theorem Run.append {st st' st'' : S.State} {P Q : List S.Placement}
    (h1 : Run S st st' P) (h2 : Run S st' st'' Q) : Run S st st'' (P ++ Q) := by
  obtain ⟨n1, F1, h10, h1l, h1p⟩ := h1
  obtain ⟨n2, F2, h20, h2l, h2p⟩ := h2
  refine ⟨_, ForcedPrefix.append F1 F2 (h1l.trans h20.symm), ?_, ?_, ?_⟩
  · rw [ForcedPrefix.append_state_zero]; exact h10
  · rw [ForcedPrefix.append_state_last]; exact h2l
  · rw [placements_append, h1p, h2p]

theorem Run.occ {st st' : S.State} {P : List S.Placement} (h : Run S st st' P)
    {q : Position 3} (hq : ¬ Configuration.Vacant st.1 q) :
    ¬ Configuration.Vacant st'.1 q := by
  obtain ⟨n, F, h0, hl, -⟩ := h
  rw [← hl]
  exact F.endpoint_occupied_of_initial q (by rw [h0]; exact hq)

theorem Run.occ_mem {st st' : S.State} {P : List S.Placement} (h : Run S st st' P)
    {pl : S.Placement} (hpl : pl ∈ P) : ¬ Configuration.Vacant st'.1 pl.position := by
  obtain ⟨n, F, -, hl, hp⟩ := h
  rw [← hl]
  exact F.endpoint_occupied_of_mem P hp pl hpl

theorem Run.vac {st st' : S.State} {P : List S.Placement} (h : Run S st st' P)
    {q : Position 3} (hq : Configuration.Vacant st.1 q)
    (hmiss : ∀ pl ∈ P, q ≠ pl.position) : Configuration.Vacant st'.1 q := by
  obtain ⟨n, F, h0, hl, hp⟩ := h
  rw [← hl]
  exact F.endpoint_vacant_of_not_mem P hp q (by rw [h0]; exact hq) hmiss

end Run

/-! ## Coordinates -/

theorem pos_ext {p q : Position 3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) :
    p = q := by
  funext a; fin_cases a <;> assumption

theorem cell_ext {c c' : Cell} (h0 : c.1 = c'.1) (h1 : c.2.1 = c'.2.1) (h2 : c.2.2 = c'.2.2) :
    c = c' :=
  Prod.ext h0 (Prod.ext h1 h2)

/-- A cell of the pass frame placed at base offset `u`. -/
def cAt (u : Position 3) (c : Cell) : Position 3 := Position.translate u (cellPos c)

/-- A cell of the station frame `k` pitches west. -/
def slot (c : Cell) (k : ℕ) : Cell := (c.1 - 32 * (k : ℤ), c.2.1, c.2.2)

@[simp] theorem slot_zero (c : Cell) : slot c 0 = c := by simp [slot]

theorem cAt_inj {u : Position 3} {c c' : Cell} (h : cAt u c = cAt u c') : c = c' :=
  cellPos_injective (Position.translate_injective u h)

theorem slot_eq {u : Position 3} {c c' : Cell} {k k' : ℕ}
    (h : cAt u (slot c k) = cAt u (slot c' k')) :
    c.1 - 32 * (k : ℤ) = c'.1 - 32 * (k' : ℤ) ∧ c.2.1 = c'.2.1 ∧ c.2.2 = c'.2.2 := by
  have h' := cAt_inj h
  simp only [slot, Prod.mk.injEq] at h'
  exact h'

/-- The pitch offset of the westmost station of a row of `n + 1` stations. -/
def west (n : ℕ) : Position 3 := pos (-32 * (n : ℤ)) 0 0

abbrev stD (p : Bool) (u : Position 3) : Driver 3 Label := (tdnDriver j p).offset u

abbrev segD (p : Bool) (u : Position 3) (n : ℕ) : Driver 3 Label :=
  (routeDriver j p).offset (Position.translate u (west n))

theorem st_origin (p : Bool) (u : Position 3) (k : ℕ) (a : Fin 3) :
    (stD j p u).origin k a = (k : ℤ) * (pos (-32) 0 0) a := by
  rw [Driver.offset_origin, Driver.origin_apply]; rfl

theorem sg_origin (p : Bool) (u : Position 3) (n k : ℕ) (a : Fin 3) :
    (segD j p u n).origin k a = (k : ℤ) * (pos 32 0 0) a := by
  rw [Driver.offset_origin, Driver.origin_apply]; rfl

theorem st_pos (p : Bool) (u : Position 3) (k : ℕ) (c : Cell) :
    Position.translate ((stD j p u).origin k) (Position.translate u (cellPos c)) =
      cAt u (slot c k) := by
  apply pos_ext <;>
    simp [cAt, slot, Position.translate_apply, st_origin j, pos, cellPos] <;> ring

theorem sg_pos (p : Bool) (u : Position 3) (n k : ℕ) (hk : k ≤ n) (c : Cell) :
    Position.translate ((segD j p u n).origin k)
      (Position.translate (Position.translate u (west n)) (cellPos c)) =
      cAt u (slot c (n - k)) := by
  have hc : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by omega
  apply pos_ext <;>
    simp [cAt, slot, Position.translate_apply, sg_origin j, west, pos, cellPos, hc] <;> ring

theorem hd_pos (u : Position 3) (n : ℕ) (c : Cell) :
    Position.translate (Position.translate u (west n)) (cellPos c) = cAt u (slot c n) := by
  apply pos_ext <;> simp [cAt, slot, Position.translate_apply, west, pos, cellPos] <;> ring

/-! ## Offset drivers -/

set_option backward.isDefEq.respectTransparency false in
theorem offset_stations {d : ℕ} {Lb : Type*} [DecidableEq Lb] (D : Driver d Lb)
    (v : Position d) : ∀ (s : D.State) (w : List Bool),
    (D.offset v).stations s w = D.stations s w
  | _, [] => rfl
  | s, b :: w => by
      rw [Driver.stations_cons, Driver.stations_cons]
      exact congrArg _ (offset_stations D v (D.step s b) w)

set_option backward.isDefEq.respectTransparency false in
theorem offset_finalExit {d : ℕ} {Lb : Type*} [DecidableEq Lb] (D : Driver d Lb)
    (v : Position d) : ∀ (s : D.State) (b : Bool) (w : List Bool),
    (D.offset v).finalExit s b w = translateMove v (D.finalExit s b w)
  | _, _, [] => rfl
  | s, b, b' :: w => by
      rw [Driver.finalExit_cons, Driver.finalExit_cons]
      exact offset_finalExit D v (D.step s b) b' w

/-- Every suffix length `m ≤ |w|` is the suffix length of a station. -/
theorem station_exists {d : ℕ} {Lb : Type*} [DecidableEq Lb] (D : Driver d Lb) :
    ∀ (w : List Bool) (s : D.State) (b : Bool) (m : ℕ), m ≤ w.length →
      ∃ t ∈ D.stations s (b :: w), t.2.2.length = m
  | [], s, b, m, hm => ⟨(s, b, []), by simp, by simp at hm; simp [hm]⟩
  | b' :: w, s, b, m, hm => by
      by_cases h : m = w.length + 1
      · exact ⟨(s, b, b' :: w), by simp, by simp [h]⟩
      · obtain ⟨t, ht, hl⟩ := station_exists D w (D.step s b) b' m
          (by simp at hm; omega)
        exact ⟨t, by rw [Driver.stations_cons]; exact List.mem_cons_of_mem _ ht, hl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The segment stations: state `true` exactly at the east segment. -/
theorem seg_east_iff (p : Bool) (b : Bool) (w : List Bool) :
    ∀ t ∈ (routeDriver j p).stations true (b :: w), (t.1 = true ↔ t.2.2.length = w.length) := by
  have hrest : ∀ (u : List Bool), ∀ t ∈ (routeDriver j p).stations false u,
      t.1 = false ∧ t.2.2.length < u.length := by
    intro u
    induction u with
    | nil => simp
    | cons c u ih =>
        intro t ht
        rw [Driver.stations_cons, List.mem_cons] at ht
        rcases ht with rfl | ht
        · simp
        · obtain ⟨h1, h2⟩ := ih t ht
          exact ⟨h1, by simp; omega⟩
  intro t ht
  rw [Driver.stations_cons, List.mem_cons] at ht
  rcases ht with rfl | ht
  · simp
  · obtain ⟨h1, h2⟩ := hrest w t ht
    rw [h1]; simp; omega

variable (S : System 3 Label) (p : Bool) (b : Bool) (w : List Bool) (u : Position 3)

/-! ## The four schedules -/

/-- The station placements. -/
abbrev passSched : List S.Placement := (stD j p u).passSchedule S () (b :: w)

/-- The prefix placements. -/
def preSched : List S.Placement := (piece u (prefixTable j p)).map (Move.toPlacement S)

/-- The segment placements. -/
abbrev segSched : List S.Placement := (segD j p u w.length).passSchedule S true (b :: w)

/-- The head placements, gate included. -/
def hdSched : List S.Placement :=
  (piece (Position.translate u (west w.length)) (headTable j p)).map (Move.toPlacement S)

/-- **The placements of the whole pass `TDN.12`**, gate included. -/
def fullSched : List S.Placement :=
  passSched j S p b w u ++ preSched j S p u ++ segSched j S p b w u ++ hdSched j S p w u

/-- **The hypothesis of the whole-pass theorem**, at base offset `u`. -/
structure FullCut (st : S.State) : Prop where
  /-- The station row's cut (`PassDriver.PassCut`). -/
  station : (stD j p u).PassCut S st () b w
  /-- The westmost head guard `(-1,8,4)`, left by the previous pass `TDN.11`. -/
  headGuard : ¬ Configuration.Vacant st.1 (cAt u (slot ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) w.length))
  /-- The prefix and its exit are vacant. -/
  preVac : ∀ e ∈ prefixTable j p ++ [prefixExit j p], Configuration.Vacant st.1 (cAt u e.cell)
  /-- Every segment is vacant. -/
  segVac : ∀ t ∈ (routeDriver j p).stations true (b :: w), ∀ e ∈ segTable j p t.1,
    Configuration.Vacant st.1 (cAt u (slot e.cell (w.length - t.2.2.length)))
  /-- The head, the gate and the next-LU cell are vacant. -/
  hdVac : ∀ e ∈ gateTable j p, Configuration.Vacant st.1 (cAt u (slot e.cell w.length))

variable {S p b w u}

/-! ## Where each phase places -/

set_option backward.isDefEq.respectTransparency false in
theorem passSched_cell : ∀ pl ∈ passSched j S p b w u,
    ∃ t ∈ (tdnDriver j p).stations () (b :: w), ∃ e ∈ stationTable j p t.2.1,
      pl.position = cAt u (slot e.cell t.2.2.length) := by
  intro pl hpl
  unfold passSched at hpl
  rw [Driver.mem_passSchedule] at hpl
  obtain ⟨t, ht, q, hq, rfl⟩ := hpl
  rw [offset_stations] at ht
  change q ∈ ((stationTable j p t.2.1).map decodeEntry).map (translateMove u) at hq
  rw [List.map_map] at hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  exact ⟨t, ht, e, he, st_pos j p u _ e.cell⟩

set_option backward.isDefEq.respectTransparency false in
theorem passSched_mem (t : Unit × Bool × List Bool) (ht : t ∈ (tdnDriver j p).stations () (b :: w))
    (e : Entry) (he : e ∈ stationTable j p t.2.1) :
    ∃ pl ∈ passSched j S p b w u, pl.position = cAt u (slot e.cell t.2.2.length) := by
  refine ⟨Move.toPlacement S (translateMove ((stD j p u).origin t.2.2.length)
    (translateMove u (decodeEntry e))), ?_, st_pos j p u _ e.cell⟩
  show _ ∈ (stD j p u).passSchedule S () (b :: w)
  rw [Driver.mem_passSchedule]
  refine ⟨t, by rw [offset_stations]; exact ht, translateMove u (decodeEntry e), ?_, rfl⟩
  show _ ∈ ((stationTable j p t.2.1).map decodeEntry).map (translateMove u)
  exact List.mem_map_of_mem (List.mem_map_of_mem he)

theorem preSched_cell : ∀ pl ∈ preSched j S p u, ∃ e ∈ prefixTable j p,
    pl.position = cAt u e.cell := by
  intro pl hpl
  simp only [preSched, piece, List.map_map, List.mem_map, Function.comp_apply] at hpl
  obtain ⟨e, he, rfl⟩ := hpl
  exact ⟨e, he, rfl⟩

theorem preSched_mem (e : Entry) (he : e ∈ prefixTable j p) :
    ∃ pl ∈ preSched j S p u, pl.position = cAt u e.cell := by
  refine ⟨Move.toPlacement S (translateMove u (decodeEntry e)), ?_, rfl⟩
  simp only [preSched, piece, List.map_map]
  exact List.mem_map.mpr ⟨e, he, rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem segSched_cell : ∀ pl ∈ segSched j S p b w u,
    ∃ t ∈ (routeDriver j p).stations true (b :: w), t.2.2.length ≤ w.length ∧
      ∃ e ∈ segTable j p t.1, pl.position = cAt u (slot e.cell (w.length - t.2.2.length)) := by
  intro pl hpl
  unfold segSched at hpl
  rw [Driver.mem_passSchedule] at hpl
  obtain ⟨t, ht, q, hq, rfl⟩ := hpl
  rw [offset_stations] at ht
  have hlt := (routeDriver j p).stations_length_lt _ _ t ht
  simp only [List.length_cons] at hlt
  change q ∈ ((segTable j p t.1).map decodeEntry).map
    (translateMove (Position.translate u (west w.length))) at hq
  rw [List.map_map] at hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  exact ⟨t, ht, by omega, e, he, sg_pos j p u _ _ (by omega) e.cell⟩

set_option backward.isDefEq.respectTransparency false in
theorem segSched_mem (t : Bool × Bool × List Bool)
    (ht : t ∈ (routeDriver j p).stations true (b :: w)) (e : Entry) (he : e ∈ segTable j p t.1) :
    ∃ pl ∈ segSched j S p b w u, pl.position = cAt u (slot e.cell (w.length - t.2.2.length)) := by
  have hlt := (routeDriver j p).stations_length_lt _ _ t ht
  simp only [List.length_cons] at hlt
  refine ⟨Move.toPlacement S (translateMove ((segD j p u w.length).origin t.2.2.length)
    (translateMove (Position.translate u (west w.length)) (decodeEntry e))), ?_,
    sg_pos j p u _ _ (by omega) e.cell⟩
  show _ ∈ (segD j p u w.length).passSchedule S true (b :: w)
  rw [Driver.mem_passSchedule]
  refine ⟨t, by rw [offset_stations]; exact ht, _, ?_, rfl⟩
  show _ ∈ ((segTable j p t.1).map decodeEntry).map
    (translateMove (Position.translate u (west w.length)))
  exact List.mem_map_of_mem (List.mem_map_of_mem he)

theorem hdSched_mem (e : Entry) (he : e ∈ headTable j p) :
    ∃ pl ∈ hdSched j S p w u, pl.position = cAt u (slot e.cell w.length) := by
  refine ⟨Move.toPlacement S (translateMove (Position.translate u (west w.length))
    (decodeEntry e)), ?_, hd_pos u _ e.cell⟩
  simp only [hdSched, piece, List.map_map]
  exact List.mem_map.mpr ⟨e, he, rfl⟩

/-! ## Blockers produced by the stations -/

theorem station_occ {st st1 : S.State} (hrun : Run S st st1 (passSched j S p b w u))
    (m : ℕ) (hm : m ≤ w.length) (c : Cell)
    (hc : ∀ b', ∃ e ∈ stationTable j p b', e.cell = c) :
    ¬ Configuration.Vacant st1.1 (cAt u (slot c m)) := by
  obtain ⟨t, ht, hl⟩ := station_exists (tdnDriver j p) w () b m hm
  obtain ⟨e, he, hec⟩ := hc t.2.1
  obtain ⟨pl, hpl, hpos⟩ := passSched_mem j (S := S) (u := u) t ht e he
  have h := hrun.occ_mem hpl
  rwa [hpos, hl, hec] at h

/-! ## Vacancy transport, phase by phase -/

theorem station_prefix_disjoint (p b : Bool) :
    ∀ e ∈ stationTable j p b, ∀ e' ∈ prefixTable j p ++ [prefixExit j p], e.cell ≠ e'.cell := by
  intro e he e' he'
  have := disjB_sound (station_prefix_check j p b) e he e' he'
  rwa [shiftCell_zero] at this

theorem seg_prefix_disjoint (p east : Bool) :
    ∀ e ∈ segTable j p east, ∀ e' ∈ prefixTable j p, e.cell ≠ e'.cell := by
  intro e he e' he'
  have := disjB_sound (seg_prefix_check j p east) e he e' he'
  rwa [shiftCell_zero] at this

theorem gate_station_disjoint (p b : Bool) :
    ∀ e ∈ gateTable j p, ∀ e' ∈ stationTable j p b, e.cell ≠ e'.cell := by
  intro e he e' he'
  have := disjB_sound (gate_station_check j p b) e he e' he'
  rwa [shiftCell_zero] at this

theorem gate_seg_disjoint (p east : Bool) :
    ∀ e ∈ gateTable j p, ∀ e' ∈ segTable j p east, e.cell ≠ e'.cell := by
  intro e he e' he'
  have := disjB_sound (gate_seg_check j p east) e he e' he'
  rwa [shiftCell_zero] at this

theorem prefix_miss_station (e' : Entry) (he' : e' ∈ prefixTable j p ++ [prefixExit j p]) :
    ∀ pl ∈ passSched j S p b w u, cAt u e'.cell ≠ pl.position := by
  intro pl hpl heq
  obtain ⟨t, -, e, he, hpos⟩ := passSched_cell j pl hpl
  rw [hpos, ← slot_zero e'.cell] at heq
  obtain ⟨h0, h1, h2⟩ := slot_eq heq
  obtain ⟨hx1, hx2⟩ := prefix_x j p e' he'
  obtain ⟨hs1, hs2⟩ := stationTable_extent j p t.2.1 e he
  by_cases hm : t.2.2.length = 0
  · rw [hm] at h0
    apply station_prefix_disjoint j p t.2.1 e he e' he'
    exact cell_ext (by push_cast at h0; omega) h1.symm h2.symm
  · have : (1 : ℤ) ≤ t.2.2.length := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    push_cast at h0
    omega

theorem seg_station_disjoint (p east b : Bool) (e : Entry) (he : e ∈ segTable j p east)
    (e' : Entry) (he' : e' ∈ stationTable j p b) (d : ℤ) (hd : d = -1 ∨ d = 0 ∨ d = 1) :
    e.cell ≠ (e'.cell.1 + 32 * d, e'.cell.2.1, e'.cell.2.2) := by
  have hc := seg_station_check j p east b
  rcases hd with rfl | rfl | rfl
  · have := disjB_sound hc.1 e he e' he'
    simpa [shiftCell] using this
  · have := disjB_sound hc.2.1 e he e' he'
    simpa [shiftCell] using this
  · have := disjB_sound hc.2.2 e he e' he'
    simpa [shiftCell] using this

theorem seg_miss_station (a : ℕ) (e : Entry) (east : Bool) (he : e ∈ segTable j p east) :
    ∀ pl ∈ passSched j S p b w u, cAt u (slot e.cell a) ≠ pl.position := by
  intro pl hpl heq
  obtain ⟨t, -, e', he', hpos⟩ := passSched_cell j pl hpl
  rw [hpos] at heq
  obtain ⟨h0, h1, h2⟩ := slot_eq heq
  obtain ⟨hx1, hx2⟩ := segTable_x j p east e he
  obtain ⟨hs1, hs2⟩ := stationTable_extent j p t.2.1 e' he'
  have hd : (a : ℤ) - t.2.2.length = -1 ∨ (a : ℤ) - t.2.2.length = 0 ∨
      (a : ℤ) - t.2.2.length = 1 := by omega
  apply seg_station_disjoint j p east t.2.1 e he e' he' ((a : ℤ) - t.2.2.length) hd
  exact cell_ext (by omega) h1 h2

theorem seg_miss_prefix (a : ℕ) (e : Entry) (east : Bool) (he : e ∈ segTable j p east) :
    ∀ pl ∈ preSched j S p u, cAt u (slot e.cell a) ≠ pl.position := by
  intro pl hpl heq
  obtain ⟨e', he', hpos⟩ := preSched_cell j pl hpl
  rw [hpos, ← slot_zero e'.cell] at heq
  obtain ⟨h0, h1, h2⟩ := slot_eq heq
  obtain ⟨hx1, hx2⟩ := segTable_x j p east e he
  obtain ⟨hp1, hp2⟩ := prefix_x j p e' (List.mem_append_left _ he')
  by_cases ha : a = 0
  · subst ha
    apply seg_prefix_disjoint j p east e he e' he'
    exact cell_ext (by push_cast at h0; omega) h1 h2
  · have : (1 : ℤ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha
    push_cast at h0
    omega

theorem gate_miss_station (e : Entry) (he : e ∈ gateTable j p) :
    ∀ pl ∈ passSched j S p b w u, cAt u (slot e.cell w.length) ≠ pl.position := by
  intro pl hpl heq
  obtain ⟨t, ht, e', he', hpos⟩ := passSched_cell j pl hpl
  rw [hpos] at heq
  obtain ⟨h0, h1, h2⟩ := slot_eq heq
  obtain ⟨hx1, hx2⟩ := gate_x j p e he
  obtain ⟨hs1, hs2⟩ := stationTable_extent j p t.2.1 e' he'
  have hlt := (tdnDriver j p).stations_length_lt _ _ t ht
  simp only [List.length_cons] at hlt
  have hm' : (t.2.2.length : ℤ) ≤ w.length := by
    exact_mod_cast (by omega : t.2.2.length ≤ w.length)
  have hmn : (t.2.2.length : ℤ) = w.length := by omega
  apply gate_station_disjoint j p t.2.1 e he e' he'
  exact cell_ext (by omega) h1 h2

theorem gate_miss_prefix (e : Entry) (he : e ∈ gateTable j p) :
    ∀ pl ∈ preSched j S p u, cAt u (slot e.cell w.length) ≠ pl.position := by
  intro pl hpl heq
  obtain ⟨e', he', hpos⟩ := preSched_cell j pl hpl
  rw [hpos, ← slot_zero e'.cell] at heq
  obtain ⟨h0, -, -⟩ := slot_eq heq
  obtain ⟨hx1, hx2⟩ := gate_x j p e he
  obtain ⟨hp1, hp2⟩ := prefix_x j p e' (List.mem_append_left _ he')
  have : (0 : ℤ) ≤ w.length := by positivity
  push_cast at h0
  omega

theorem gate_miss_seg (e : Entry) (he : e ∈ gateTable j p) :
    ∀ pl ∈ segSched j S p b w u, cAt u (slot e.cell w.length) ≠ pl.position := by
  intro pl hpl heq
  obtain ⟨t, -, hk, e', he', hpos⟩ := segSched_cell j pl hpl
  rw [hpos] at heq
  obtain ⟨h0, h1, h2⟩ := slot_eq heq
  obtain ⟨hx1, hx2⟩ := gate_x j p e he
  obtain ⟨hs1, hs2⟩ := segTable_x j p t.1 e' he'
  have hc : ((w.length - t.2.2.length : ℕ) : ℤ) = (w.length : ℤ) - t.2.2.length := by omega
  rw [hc] at h0
  have hnn : (0 : ℤ) ≤ t.2.2.length := by positivity
  have han : (t.2.2.length : ℤ) = 0 := by omega
  apply gate_seg_disjoint j p t.1 e he e' he'
  exact cell_ext (by omega) h1 h2

/-! ## The segment phase's cut -/

set_option backward.isDefEq.respectTransparency false in
theorem segD_finalExit (v : List Bool) (s : Bool) (b' : Bool) :
    (segD j p u w.length).finalExit s b' v =
      translateMove (Position.translate u (west w.length)) (decodeEntry (segExit j p true)) := by
  rw [offset_finalExit]
  rfl

theorem segD_first :
    translateMove ((segD j p u w.length).origin w.length) ((segD j p u w.length).first true b) =
      translateMove u (decodeEntry (31, 8, 4, segRow j p true)) := by
  show translateMove ((segD j p u w.length).origin w.length)
    (translateMove (Position.translate u (west w.length))
      (decodeEntry (31, 8, 4, segRow j p true))) = _
  apply Prod.ext
  · show Position.translate _ (Position.translate _ (cellPos _)) = Position.translate u (cellPos _)
    rw [sg_pos j p u _ _ le_rfl, Nat.sub_self, slot_zero]
    rfl
  · rfl

/-! ## Phases 1–3 -/

/-! ## The whole pass, gate included -/

/-! ## Coverage of the source analysis §1.2's occupied cells -/

/-- **The copied bits.**  Every station of the row, reading `t.2.1`, places
its `DST_ST` tile at `(2, 17 + 2 (1 - b), -7)` of its slot. -/
theorem tdnk_covers_dst (t : Unit × Bool × List Bool)
    (ht : t ∈ (tdnDriver j p).stations () (b :: w)) :
    ∃ pl ∈ fullSched j S p b w u, pl.position =
      cAt u (slot ((2 : ℤ), (if t.2.1 then 17 else 19 : ℤ), (-7 : ℤ)) t.2.2.length) := by
  obtain ⟨e, he, hec⟩ := stationTable_dst j p t.2.1
  obtain ⟨pl, hpl, hpos⟩ := passSched_mem j (S := S) (u := u) t ht e he
  refine ⟨pl, ?_, by rw [hpos, hec]⟩
  unfold fullSched
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hpl))

/-- **The final cap** `retFirst` `(31,18,-6)` at slot `0` (the east segment). -/
theorem tdnk_covers_retFirst :
    ∃ pl ∈ fullSched j S p b w u, pl.position =
      cAt u (slot ((31 : ℤ), (18 : ℤ), (-6 : ℤ)) 0) := by
  obtain ⟨t, ht, hl⟩ := station_exists (routeDriver j p) w true b w.length le_rfl
  have ht1 : t.1 = true := (seg_east_iff j p b w t ht).2 hl
  obtain ⟨e, he, hec⟩ := segEast_retFirst j p
  rw [← ht1] at he
  obtain ⟨pl, hpl, hpos⟩ := segSched_mem j (S := S) (u := u) t ht e he
  refine ⟨pl, ?_, by rw [hpos, hl, Nat.sub_self, hec]⟩
  unfold fullSched
  exact List.mem_append_left _ (List.mem_append_right _ hpl)

/-- **The nonfinal exit guards** `retMid` `(31,19,-7)` at every slot
`1 ≤ a ≤ n` (the west segments). -/
theorem tdnk_covers_retMid (a : ℕ) (ha1 : 1 ≤ a) (ha : a ≤ w.length) :
    ∃ pl ∈ fullSched j S p b w u, pl.position =
      cAt u (slot ((31 : ℤ), (19 : ℤ), (-7 : ℤ)) a) := by
  obtain ⟨t, ht, hl⟩ := station_exists (routeDriver j p) w true b (w.length - a) (by omega)
  have ht1 : t.1 = false := by
    cases h : t.1
    · rfl
    · have := (seg_east_iff j p b w t ht).1 h
      exfalso; omega
  obtain ⟨e, he, hec⟩ := segWest_retMid j p
  rw [← ht1] at he
  obtain ⟨pl, hpl, hpos⟩ := segSched_mem j (S := S) (u := u) t ht e he
  refine ⟨pl, ?_, ?_⟩
  · unfold fullSched
    exact List.mem_append_left _ (List.mem_append_right _ hpl)
  · rw [hpos, hl, hec, show w.length - (w.length - a) = a by omega]

/-- **The head marker** `(-1,25,-3)` (the source analysis's `drpStop`) at slot `n`. -/
theorem tdnk_covers_marker :
    ∃ pl ∈ fullSched j S p b w u, pl.position =
      cAt u (slot ((-1 : ℤ), (25 : ℤ), (-3 : ℤ)) w.length) := by
  obtain ⟨e, he, hec⟩ := head_marker j p
  obtain ⟨pl, hpl, hpos⟩ := hdSched_mem j (S := S) (w := w) (u := u) e he
  refine ⟨pl, ?_, by rw [hpos, hec]⟩
  unfold fullSched
  exact List.mem_append_right _ hpl

/-- **The gate** `(-1,18,-7)` at slot `n`, placed by the run. -/
theorem tdnk_covers_gate :
    ∃ pl ∈ fullSched j S p b w u, pl.position =
      cAt u (slot ((-1 : ℤ), (18 : ℤ), (-7 : ℤ)) w.length) := by
  obtain ⟨e, he, hec⟩ := head_gate_mem j p
  obtain ⟨pl, hpl, hpos⟩ := hdSched_mem j (S := S) (w := w) (u := u) e he
  refine ⟨pl, ?_, by rw [hpos, hec]⟩
  unfold fullSched
  exact List.mem_append_right _ hpl

/-! ## The consumer frame of the source analysis -/

/-- the source analysis's placement of the `TDN.12` source frame into the Q6SER input-row
frame: base offset `(32 n, -17, 7)`, `n = |w|`. -/
def consumerBase (n : ℕ) : Position 3 := pos (32 * (n : ℤ)) (-17) 7

theorem cAt_consumer (n k : ℕ) (c : Cell) :
    cAt (consumerBase n) (slot c k) =
      pos (c.1 - 32 * (k : ℤ) + 32 * (n : ℤ)) (c.2.1 - 17) (c.2.2 + 7) := by
  apply pos_ext <;> simp [cAt, slot, consumerBase, Position.translate_apply, pos, cellPos] <;> ring

/-- **The endpoint move in the consumer frame**: the Q6SER first LU at
`(-1, 1, 1)`, Q6SER's first LU position `qLaunch`. -/
theorem tdnk_endpoint_consumer :
    (translateMove (Position.translate (consumerBase w.length) (west w.length))
      (decodeEntry (nextLUEntry j p))).1 = pos (-1) 1 1 := by
  show Position.translate (Position.translate (consumerBase w.length) (west w.length))
    (cellPos (nextLUEntry j p).cell) = _
  rw [hd_pos, nextLUEntry_cell j, cAt_consumer]
  apply pos_ext <;> simp [pos]

#print axioms tdnk_covers_dst
#print axioms tdnk_covers_retFirst
#print axioms tdnk_covers_retMid
#print axioms tdnk_covers_marker
#print axioms tdnk_covers_gate
#print axioms tdnk_endpoint_consumer
end Tile.Section4.Round3.PassDriverTdnKPass
