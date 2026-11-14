/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverLiftOutGenerated
public import Tile.Section4.Round3.R5ChainFootprint
public import Tile.Section4.Round3.PassDriverBF0eOut
public import Tile.Section4.Round3.PassDriverBF0oOut
public import Tile.Section4.Round3.PassDriverBF1eOut
public import Tile.Section4.Round3.PassDriverBF1oOut
public import Tile.Section4.Round3.PassDriverBF2eOut
public import Tile.Section4.Round3.PassDriverBF2oOut
public import Tile.Section4.Round3.PassDriverBF3eOut
public import Tile.Section4.Round3.PassDriverBF3oOut
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Init.Prelude
import all Init.Core

@[expose] public section


/-!
# The OUT and LIFT legs of the R5 output chains lie in the R1 pass box

`R5ChainFootprint.chain0/1/3` begin with two legs of kind `.std`:

* **OUT** `⟨P, yF - 17, Z_k, 0, 0, dz = 0, 0, 0⟩` — one pass at the bay
  `Z_k = 63, 42, 21`;
* **LIFT** `⟨P, yF, Z_k, 0, 0, dz = 7, 0, 2⟩` — three `+7` passes
  (LIFT_1 = `lift.LFT1`, the marking pass; LIFT_2, LIFT_3 the copy passes).

Pass `i` of a leg writes its local cell `u` at `Leg.place l i u`, `u` in
`stdBox n = [-3, 32L] × [-1, 25] × [-8, 18]`.  This module proves that box
for both legs, in the leg frame of the generators, where the first-read
(westmost) station's LU is `(-1, 1, 1)` and the stations go east at pitch 32.
That is the frame of `Leg.place` itself (offset `0`): `lift_pass(.., ox, y, ..)`
and the OUT row put the station `i` LU at `(ox - 1 + 32 i, y + 1, z + 1)`.

## The objects

* **OUT stations**: the Lean BF driver `Data.driver` of the eight certified
  BF tables (`PassDriverBF{d}{p}Generated.data`, the data of
  `BF{d}{p}.outTable.base`); its pass `passSchedule s w` is the OUT pass when
  `s = outS` (`PassDriverBFOutTable.out_render_physical`).  The station with
  `k` symbols still to read sits at `origin k = k • (-32, 0, 0)`;
  `legLocal L q = q + (32 (L - 1), 0, 0)` is the leg frame
  (`firstLU_legLocal`).
* **OUT's `bterm` return** (the keyed route from the handoff head
  `(31, 2, 0)` of the last station back west to the gate that launches
  LIFT_1): no Lean table existed; `PassDriverLiftOutGenerated.out*` are its
  cells, cut from `cbp_stock.keyed_route(M, pi, 'bterm', ..)`, and
  `outRoute` assembles them (`outRoute_head`: it starts at the handoff
  cell `(32L - 1, 2, 0)`; `outRoute_last`: it ends at the gate
  `(-1, 18, 0)`, below LIFT_1's LU `(-1, 18, 1) = (0, 17, 0) + (-1, 1, 1)`).
* **LIFT_j**: `liftPass` assembles the sheared (`+7`) cell tables
  `PassDriverLiftOutGenerated.lift*` of `lift_r5.lift_pass('lft', j, ..)`: one
  station template per (parity, read bit, written bit), then the keyed
  return.  The generator checks that `liftPass` reproduces the positions of
  `lift_r5.lift_pass` exactly (in order) for LIFT_1 on every full ABI word of
  `lift.lift1_shapes()` and LIFT_2/3 on every word of length `≤ 6`, both
  parities and modes.  The tables are geometric (cells only): the LIFT stock
  rows and the forcing of the LIFT pass are not formalized here.

## Results

* `lift_pass_tight`, **`lift_pass_stdBox`**: every cell of a LIFT pass over a
  word of `Lz n` stations lies in `stdBox n`; exactly, in
  `[-3, 32L] × [-1, 25] × [-1, 18]`; the faces `x = -3`, `x = 32L`, `y = 25`,
  `z = -1`, `z = 18` are attained by every pass, `y = -1` by every pass with a
  station reading `0` (`lift_pass_extent_attained`).  Only `z ≥ -8` is slack.
* `out_stations_tight`, `out_route_tight`, **`out_pass_stdBox`**: every OUT
  station cell (every entry of `passSchedule`, every BF table, every start
  state) and every cell of the `bterm` return lies in `stdBox n`; exactly, in
  `[-3, 32L] × [2, 25] × [-1, 11]` for the route (every face attained,
  `out_route_extent_attained`) and `[-1, 32L - 1] × [-1, 20] × [0, 7]` for the
  stations (`y = -1` attained by any station reading `0`,
  `out_station_ym1`; the other station faces are the slot extents of the
  tables, `x ∈ [-1, 31]`, `y ≤ 19` (parity `e`) / `20` (parity `o`), `z ∈ [0, 7]`).
  The whole OUT pass is thus in `[-3, 32L] × [-1, 25] × [-1, 11]`.
* `liftFirstLU`, `firstLU_legLocal`: the first LU of each leg is `(-1, 1, 1)`.
* `lift_handoff`: the LIFT gate is `(-1, 18, 7)`, below the next pass's LU
  `(-1, 18, 8) = (0, 17, 7) + (-1, 1, 1)`: the `Leg.place` step `(0, 17, dz)`.
* `chain_out_lift_legs`: the first two legs of `chain0/1/3` are these OUT and
  LIFT legs (kind `.std`); `handoff_place`: placed by `Leg.place`, the OUT gate
  is directly below LIFT_1's LU, and the gate of LIFT pass `i` directly below
  the LU of pass `i + 1` (the frame offset of both legs is `0`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainLiftOutBox

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.PassDriverLiftOutGenerated
open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.PassDriverChoice
open Tile.Checker.FiniteSingletonTrace
open ScaleR5 (Pt)

/-! ## 1. Assembling a pass from its pieces -/

/-- A piece cell moved `d` along `x`. -/
def sx (d : ℤ) (c : Cell) : Pt := (c.1 + d, c.2.1, c.2.2)

/-- The stations of a pass: station `i` (from the west) with shape `(b, b')`
has the template `st b b'` moved `32 i` east. -/
def stations (st : Bool → Bool → List Cell) : ℕ → List (Bool × Bool) → List Pt
  | _, [] => []
  | i, sh :: t => (st sh.1 sh.2).map (sx (32 * (i : ℤ))) ++ stations st (i + 1) t

/-- The keyed return of a pass over `n` stations: `pre` and the east segment at
`32 n - 1`, the west segments at `32 jj - 1` (`jj = n - 1, …, 1`), the head at
`-1` (`lift.keyed_route`). -/
def route (pre segE segW head : List Cell) (n : ℕ) : List Pt :=
  pre.map (sx (32 * (n : ℤ) - 1)) ++ segE.map (sx (32 * (n : ℤ) - 1)) ++
    ((List.range (n - 1)).reverse.flatMap fun (k : ℕ) => segW.map (sx (32 * ((k : ℤ) + 1) - 1))) ++
    head.map (sx (-1))

theorem mem_stations {st : Bool → Bool → List Cell} :
    ∀ (i : ℕ) (sh : List (Bool × Bool)) (c : Pt), c ∈ stations st i sh →
      ∃ k : ℕ, i ≤ k ∧ k < i + sh.length ∧ ∃ b b' : Bool, ∃ c0 ∈ st b b', c = sx (32 * (k : ℤ)) c0
  | _, [], c, h => by simp [stations] at h
  | i, sh :: t, c, h => by
      rw [stations, List.mem_append, List.mem_map] at h
      rcases h with ⟨c0, h0, rfl⟩ | h
      · exact ⟨i, le_rfl, by simp, sh.1, sh.2, c0, h0, rfl⟩
      · obtain ⟨k, h1, h2, b, b', c0, h0, rfl⟩ := mem_stations (i + 1) t c h
        exact ⟨k, by omega, by simp only [List.length_cons]; omega, b, b', c0, h0, rfl⟩

theorem mem_route {pre segE segW head : List Cell} {n : ℕ} {c : Pt}
    (h : c ∈ route pre segE segW head n) :
    (∃ c0 ∈ pre, c = sx (32 * (n : ℤ) - 1) c0) ∨ (∃ c0 ∈ segE, c = sx (32 * (n : ℤ) - 1) c0) ∨
      (∃ k : ℕ, k + 1 < n ∧ ∃ c0 ∈ segW, c = sx (32 * ((k : ℤ) + 1) - 1) c0) ∨
      (∃ c0 ∈ head, c = sx (-1) c0) := by
  unfold route at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨c0, h0, rfl⟩ := List.mem_map.mp h
        exact Or.inl ⟨c0, h0, rfl⟩
      · obtain ⟨c0, h0, rfl⟩ := List.mem_map.mp h
        exact Or.inr (Or.inl ⟨c0, h0, rfl⟩)
    · obtain ⟨k, hk, h⟩ := List.mem_flatMap.mp h
      obtain ⟨c0, h0, rfl⟩ := List.mem_map.mp h
      have hk' := List.mem_range.mp (List.mem_reverse.mp hk)
      exact Or.inr (Or.inr (Or.inl ⟨k, by omega, c0, h0, rfl⟩))
  · obtain ⟨c0, h0, rfl⟩ := List.mem_map.mp h
    exact Or.inr (Or.inr (Or.inr ⟨c0, h0, rfl⟩))

/-! ## 2. Decided piece extents -/

/-- A cell in the box `[x0, x1] × [y0, y1] × [z0, z1]`. -/
def inB (x0 x1 y0 y1 z0 z1 : ℤ) (c : Cell) : Bool :=
  decide (x0 ≤ c.1) && decide (c.1 ≤ x1) && decide (y0 ≤ c.2.1) && decide (c.2.1 ≤ y1) &&
    decide (z0 ≤ c.2.2) && decide (c.2.2 ≤ z1)

theorem inB_iff {x0 x1 y0 y1 z0 z1 : ℤ} {c : Cell} :
    inB x0 x1 y0 y1 z0 z1 c = true ↔
      x0 ≤ c.1 ∧ c.1 ≤ x1 ∧ y0 ≤ c.2.1 ∧ c.2.1 ≤ y1 ∧ z0 ≤ c.2.2 ∧ c.2.2 ≤ z1 := by
  simp [inB, and_assoc]

theorem of_all {l : List Cell} {x0 x1 y0 y1 z0 z1 : ℤ} (h : l.all (inB x0 x1 y0 y1 z0 z1) = true)
    {c : Cell} (hc : c ∈ l) :
    x0 ≤ c.1 ∧ c.1 ≤ x1 ∧ y0 ≤ c.2.1 ∧ c.2.1 ≤ y1 ∧ z0 ≤ c.2.2 ∧ c.2.2 ≤ z1 :=
  inB_iff.mp (List.all_eq_true.mp h c hc)

/-! ## 3. LIFT -/

/-- The LIFT station template of parity `odd`, read bit `b`, written bit `b'`. -/
def liftSt (odd : Bool) (b b' : Bool) : List Cell :=
  match odd, b, b' with
  | false, false, false => liftStEFF
  | false, false, true => liftStEFT
  | false, true, false => liftStETF
  | false, true, true => liftStETT
  | true, false, false => liftStOFF
  | true, false, true => liftStOFT
  | true, true, false => liftStOTF
  | true, true, true => liftStOTT

def liftPre (odd : Bool) : List Cell := if odd then liftPreO else liftPreE
def liftSegE (odd : Bool) : List Cell := if odd then liftSegEO else liftSegEE
def liftSegW (odd : Bool) : List Cell := if odd then liftSegWO else liftSegWE
def liftHead (odd : Bool) : List Cell := if odd then liftHeadO else liftHeadE

/-- **One LIFT pass** (`LIFT_1`, `LIFT_2` or `LIFT_3`) over the station shapes
`sh` (read bit, written bit), in the leg frame: stations, then the keyed return,
sheared `+7` (`lift_r5.lift_pass('lft', j, ..)`, generator-checked). -/
def liftPass (odd : Bool) (sh : List (Bool × Bool)) : List Pt :=
  stations (liftSt odd) 0 sh ++ route (liftPre odd) (liftSegE odd) (liftSegW odd) (liftHead odd) sh.length

/-- Local piece extents (both parities), decided on the generated tables. -/
theorem liftSt_box : ∀ odd b b' : Bool, (liftSt odd b b').all (inB (-1) 31 (-1) 20 0 10) = true := by
  decide +kernel

theorem liftPre_box : ∀ odd : Bool, (liftPre odd).all (inB 0 1 2 8 0 5) = true := by
  decide +kernel

theorem liftSegE_box : ∀ odd : Bool, (liftSegE odd).all (inB (-32) 1 8 18 (-1) 16) = true := by
  decide +kernel

theorem liftSegW_box : ∀ odd : Bool, (liftSegW odd).all (inB (-32) 0 8 19 (-1) 16) = true := by
  decide +kernel

theorem liftHead_box : ∀ odd : Bool, (liftHead odd).all (inB (-2) 2 8 25 6 18) = true := by
  decide +kernel

/-- The tight box of a pass over `n` stations: `[-3, 32n] × [y0, y1] × [z0, z1]`. -/
def Tight (n : ℕ) (y0 y1 z0 z1 : ℤ) (c : Pt) : Prop :=
  -3 ≤ c.1 ∧ c.1 ≤ 32 * (n : ℤ) ∧ y0 ≤ c.2.1 ∧ c.2.1 ≤ y1 ∧ z0 ≤ c.2.2 ∧ c.2.2 ≤ z1

/-- The route of a pass over `n ≥ 1` stations lies in `[-3, 32n]` along `x`
when its pieces have the local `x` extents of the generated tables. -/
theorem route_tight {pre segE segW head : List Cell} {n : ℕ} (hn : 1 ≤ n) {y0 y1 z0 z1 : ℤ}
    (hpre : pre.all (inB 0 1 y0 y1 z0 z1) = true)
    (hsegE : segE.all (inB (-32) 1 y0 y1 z0 z1) = true)
    (hsegW : segW.all (inB (-32) 0 y0 y1 z0 z1) = true)
    (hhead : head.all (inB (-2) 2 y0 y1 z0 z1) = true) :
    ∀ c ∈ route pre segE segW head n, Tight n y0 y1 z0 z1 c := by
  intro c hc
  rcases mem_route hc with ⟨c0, h0, rfl⟩ | ⟨c0, h0, rfl⟩ | ⟨k, hk, c0, h0, rfl⟩ | ⟨c0, h0, rfl⟩
  · have := of_all hpre h0; simp only [Tight, sx]; omega
  · have := of_all hsegE h0; simp only [Tight, sx]; omega
  · have := of_all hsegW h0; simp only [Tight, sx]; omega
  · have := of_all hhead h0; simp only [Tight, sx]; omega

theorem inB_mono {l : List Cell} {x0 x1 y0 y1 z0 z1 x0' x1' y0' y1' z0' z1' : ℤ}
    (h : l.all (inB x0 x1 y0 y1 z0 z1) = true) (hx0 : x0' ≤ x0) (hx1 : x1 ≤ x1')
    (hy0 : y0' ≤ y0) (hy1 : y1 ≤ y1') (hz0 : z0' ≤ z0) (hz1 : z1 ≤ z1') :
    l.all (inB x0' x1' y0' y1' z0' z1') = true := by
  rw [List.all_eq_true] at h ⊢
  intro c hc
  have := inB_iff.mp (h c hc)
  exact inB_iff.mpr (by omega)

/-- **Every cell of a LIFT pass over `n ≥ 1` stations lies in
`[-3, 32n] × [-1, 25] × [-1, 18]`** (the leg frame). -/
theorem lift_pass_tight (odd : Bool) (sh : List (Bool × Bool)) (hn : sh ≠ []) :
    ∀ c ∈ liftPass odd sh, Tight sh.length (-1) 25 (-1) 18 c := by
  have hn1 : 1 ≤ sh.length := List.length_pos_iff.mpr hn
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨k, -, hk, b, b', c0, h0, rfl⟩ := mem_stations 0 sh c hc
    have := of_all (liftSt_box odd b b') h0
    simp only [Tight, sx]; omega
  · exact route_tight hn1
      (inB_mono (liftPre_box odd) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (inB_mono (liftSegE_box odd) le_rfl le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num))
      (inB_mono (liftSegW_box odd) le_rfl le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num))
      (inB_mono (liftHead_box odd) le_rfl le_rfl (by norm_num) le_rfl (by norm_num) le_rfl) c hc

/-- **A LIFT pass (`LIFT_1`, `LIFT_2`, `LIFT_3`) over a word of `Lz n` stations
lies in `R5ChainFootprint.stdBox n`** in its leg frame. -/
theorem lift_pass_stdBox (n : ℕ) (odd : Bool) (sh : List (Bool × Bool))
    (hL : (sh.length : ℤ) = RetentionR5Home.Lz n) :
    ∀ c ∈ liftPass odd sh, R5ChainFootprint.stdBox n c := by
  have hL1 := (R5ChainFootprint.params n).2.2.2.2.2
  have hn : sh ≠ [] := by
    intro h; rw [h] at hL; simp at hL; omega
  intro c hc
  have := lift_pass_tight odd sh hn c hc
  unfold Tight at this
  unfold R5ChainFootprint.stdBox
  rw [← hL]
  omega

/-! ### Membership witnesses, first LU and handoff -/

theorem pre_mem_route {pre segE segW head : List Cell} {n : ℕ} {c0 : Cell} (h : c0 ∈ pre) :
    sx (32 * (n : ℤ) - 1) c0 ∈ route pre segE segW head n := by
  simp only [route, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl ⟨c0, h, rfl⟩))

theorem segE_mem_route {pre segE segW head : List Cell} {n : ℕ} {c0 : Cell} (h : c0 ∈ segE) :
    sx (32 * (n : ℤ) - 1) c0 ∈ route pre segE segW head n := by
  simp only [route, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inr ⟨c0, h, rfl⟩))

theorem head_mem_route {pre segE segW head : List Cell} {n : ℕ} {c0 : Cell} (h : c0 ∈ head) :
    sx (-1) c0 ∈ route pre segE segW head n := by
  simp only [route, List.mem_append, List.mem_map]
  exact Or.inr ⟨c0, h, rfl⟩

theorem stations_ym1 {st : Bool → Bool → List Cell} (hst : ∀ b', ∃ c0 ∈ st false b', c0.2.1 = -1) :
    ∀ (i : ℕ) (sh : List (Bool × Bool)), (∃ b', (false, b') ∈ sh) →
      ∃ c ∈ stations st i sh, c.2.1 = -1
  | _, [], ⟨_, h⟩ => by simp at h
  | i, sh :: t, ⟨b', h⟩ => by
      rw [List.mem_cons] at h
      rcases h with h | h
      · obtain ⟨c0, h0, hy⟩ := hst b'
        refine ⟨sx (32 * (i : ℤ)) c0, ?_, hy⟩
        rw [stations, ← h]
        exact List.mem_append_left _ (List.mem_map_of_mem h0)
      · obtain ⟨c, hc, hy⟩ := stations_ym1 hst (i + 1) t ⟨b', h⟩
        exact ⟨c, by rw [stations]; exact List.mem_append_right _ hc, hy⟩

/-- **The LIFT box is exact**: for `n ≥ 1` stations, the faces `x = -3`,
`x = 32n`, `y = 25`, `z = -1`, `z = 18` are attained, and `y = -1` as soon as a
station reads `0` (the stations reading `1` start at `y = 1`). -/
theorem lift_pass_extent_attained (odd : Bool) (sh : List (Bool × Bool)) :
    (∃ c ∈ liftPass odd sh, c.1 = -3) ∧
      (∃ c ∈ liftPass odd sh, c.1 = 32 * (sh.length : ℤ)) ∧
      (∃ c ∈ liftPass odd sh, c.2.1 = 25) ∧
      (∃ c ∈ liftPass odd sh, c.2.2 = -1) ∧
      (∃ c ∈ liftPass odd sh, c.2.2 = 18) ∧
      ((∃ b', (false, b') ∈ sh) → ∃ c ∈ liftPass odd sh, c.2.1 = -1) := by
  have hr : ∀ c, c ∈ route (liftPre odd) (liftSegE odd) (liftSegW odd) (liftHead odd) sh.length →
      c ∈ liftPass odd sh := fun c hc => List.mem_append_right _ hc
  have h1 : ((-2 : ℤ), (8 : ℤ), (6 : ℤ)) ∈ liftHead odd := by cases odd <;> decide
  have h2 : ((1 : ℤ), (2 : ℤ), (5 : ℤ)) ∈ liftPre odd := by cases odd <;> decide
  have h3 : ((-2 : ℤ), (25 : ℤ), (11 : ℤ)) ∈ liftHead odd := by cases odd <;> decide
  have h4 : ((-1 : ℤ), (12 : ℤ), (-1 : ℤ)) ∈ liftSegE odd := by cases odd <;> decide
  have h5 : ((-2 : ℤ), (13 : ℤ), (18 : ℤ)) ∈ liftHead odd := by cases odd <;> decide
  refine ⟨⟨_, hr _ (head_mem_route h1), by simp [sx]⟩,
    ⟨_, hr _ (pre_mem_route h2), by simp [sx]⟩,
    ⟨_, hr _ (head_mem_route h3), by simp [sx]⟩,
    ⟨_, hr _ (segE_mem_route h4), by simp [sx]⟩,
    ⟨_, hr _ (head_mem_route h5), by simp [sx]⟩, fun hb => ?_⟩
  have hst : ∀ b', ∃ c0 ∈ liftSt odd false b', c0.2.1 = -1 := by
    intro b'
    refine ⟨((0 : ℤ), (-1 : ℤ), (0 : ℤ)), ?_, rfl⟩
    cases odd <;> cases b' <;> decide
  obtain ⟨c, hc, hy⟩ := stations_ym1 hst 0 sh hb
  exact ⟨c, List.mem_append_left _ hc, hy⟩

/-- **The first LU of a LIFT pass is `(-1, 1, 1)`** (the head of every station
template, `generator check`: `LIFT station head is the LU`). -/
theorem liftFirstLU (odd b b' : Bool) (t : List (Bool × Bool)) :
    (liftPass odd ((b, b') :: t)).head? = some (-1, 1, 1) := by
  have h : (liftSt odd b b').head? = some ((-1 : ℤ), (1 : ℤ), (1 : ℤ)) := by
    cases odd <;> cases b <;> cases b' <;> rfl
  cases hs : liftSt odd b b' with
  | nil => rw [hs] at h; simp at h
  | cons c r =>
      rw [hs] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      simp [liftPass, stations, hs, h, sx]

/-- **The LIFT handoff**: the last cell of a LIFT pass is its gate `(-1, 18, 7)`,
whose `+z` neighbour `(-1, 18, 8) = (0, 17, 7) + (-1, 1, 1)` is the next pass's
LU (the `Leg.place` step `(0, 17, dz)`, `dz = 7`; generator check
`LIFT_2 gate zp is LIFT_3's LU zm`). -/
theorem lift_handoff (odd : Bool) (sh : List (Bool × Bool)) :
    (liftPass odd sh).getLast? = some (-1, 18, 7) := by
  have h : (liftHead odd).getLast? = some ((0 : ℤ), (18 : ℤ), (7 : ℤ)) := by
    cases odd <;> rfl
  simp [liftPass, route, List.getLast?_append, List.getLast?_map, h, sx]

/-! ## 4. OUT: the `bterm` return -/

def outPre (odd : Bool) : List Cell := if odd then outPreO else outPreE
def outSegE (odd : Bool) : List Cell := if odd then outSegEO else outSegEE
def outSegW (odd : Bool) : List Cell := if odd then outSegWO else outSegWE
def outHead (odd : Bool) : List Cell := if odd then outHeadO else outHeadE

/-- **OUT's `bterm` return** over `n` stations, in the leg frame
(`cbp_stock.keyed_route(M, pi, 'bterm', 32n - 1, 0, 0, n)`, generator-checked
for `n = 1 .. 8`; unsheared). -/
def outRoute (odd : Bool) (n : ℕ) : List Pt :=
  route (outPre odd) (outSegE odd) (outSegW odd) (outHead odd) n

theorem outPre_box : ∀ odd : Bool, (outPre odd).all (inB 0 1 2 8 0 5) = true := by
  decide +kernel

theorem outSegE_box : ∀ odd : Bool, (outSegE odd).all (inB (-32) 1 8 18 (-1) 9) = true := by
  decide +kernel

theorem outSegW_box : ∀ odd : Bool, (outSegW odd).all (inB (-32) 0 8 19 (-1) 9) = true := by
  decide +kernel

theorem outHead_box : ∀ odd : Bool, (outHead odd).all (inB (-2) 2 8 25 (-1) 11) = true := by
  decide +kernel

/-- **The `bterm` return over `n ≥ 1` stations lies in
`[-3, 32n] × [2, 25] × [-1, 11]`.** -/
theorem out_route_tight (odd : Bool) (n : ℕ) (hn : 1 ≤ n) :
    ∀ c ∈ outRoute odd n, Tight n 2 25 (-1) 11 c :=
  route_tight hn
    (inB_mono (outPre_box odd) le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num))
    (inB_mono (outSegE_box odd) le_rfl le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num))
    (inB_mono (outSegW_box odd) le_rfl le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num))
    (inB_mono (outHead_box odd) le_rfl le_rfl (by norm_num) le_rfl le_rfl le_rfl)

/-- The `bterm` return's faces `x = -3`, `x = 32n`, `y = 2`, `y = 25`, `z = -1`,
`z = 11` are attained. -/
theorem out_route_extent_attained (odd : Bool) (n : ℕ) :
    (∃ c ∈ outRoute odd n, c.1 = -3) ∧ (∃ c ∈ outRoute odd n, c.1 = 32 * (n : ℤ)) ∧
      (∃ c ∈ outRoute odd n, c.2.1 = 2) ∧ (∃ c ∈ outRoute odd n, c.2.1 = 25) ∧
      (∃ c ∈ outRoute odd n, c.2.2 = -1) ∧ (∃ c ∈ outRoute odd n, c.2.2 = 11) := by
  have h1 : ((-2 : ℤ), (8 : ℤ), (6 : ℤ)) ∈ outHead odd := by cases odd <;> decide
  have h2 : ((1 : ℤ), (2 : ℤ), (5 : ℤ)) ∈ outPre odd := by cases odd <;> decide
  have h3 : ((-2 : ℤ), (25 : ℤ), (4 : ℤ)) ∈ outHead odd := by cases odd <;> decide
  have h4 : ((1 : ℤ), (18 : ℤ), (-1 : ℤ)) ∈ outSegE odd := by cases odd <;> decide
  have h5 : ((-2 : ℤ), (8 : ℤ), (11 : ℤ)) ∈ outHead odd := by cases odd <;> decide
  exact ⟨⟨_, head_mem_route h1, by simp [sx]⟩, ⟨_, pre_mem_route h2, by simp [sx]⟩,
    ⟨_, pre_mem_route h2, by simp [sx]⟩, ⟨_, head_mem_route h3, by simp [sx]⟩,
    ⟨_, segE_mem_route h4, by simp [sx]⟩, ⟨_, head_mem_route h5, by simp [sx]⟩⟩

/-- **The `bterm` return starts at the OUT handoff cell** `(32n - 1, 2, 0)`: the
driver's handoff head `(31, 2, 0)` of the last station (`Data.exitMove true`),
in the leg frame (`out_handoff_legLocal`). -/
theorem outRoute_head (odd : Bool) (n : ℕ) :
    (outRoute odd n).head? = some (32 * (n : ℤ) - 1, 2, 0) := by
  have h : (outPre odd).head? = some ((0 : ℤ), (2 : ℤ), (0 : ℤ)) := by cases odd <;> rfl
  cases hs : outPre odd with
  | nil => rw [hs] at h; simp at h
  | cons c r =>
      rw [hs] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      simp [outRoute, route, hs, h, sx]

/-- **The `bterm` return ends at the gate `(-1, 18, 0)`**, whose `+z` neighbour
`(-1, 18, 1) = (0, 17, 0) + (-1, 1, 1)` is LIFT_1's first LU (generator check
`OUT bterm zp received by LIFT_1's LU`): the OUT leg hands off to pass `0` of
the LIFT leg, 17 rows up, same `z`. -/
theorem outRoute_last (odd : Bool) (n : ℕ) :
    (outRoute odd n).getLast? = some (-1, 18, 0) := by
  have h : (outHead odd).getLast? = some ((0 : ℤ), (18 : ℤ), (0 : ℤ)) := by
    cases odd <;> rfl
  simp [outRoute, route, List.getLast?_append, List.getLast?_map, h, sx]

/-! ## 5. OUT: the stations of the eight BF tables -/

/-- The data of the eight certified BF tables (sides `0..3`, parities `e`, `o`). -/
def bfData : List Data :=
  [PassDriverSelect.BF.data, PassDriverSelect.BF0o.data, PassDriverSelect.BF1e.data,
    PassDriverSelect.BF1o.data, PassDriverSelect.BF2e.data, PassDriverSelect.BF2o.data,
    PassDriverSelect.BF3e.data, PassDriverSelect.BF3o.data]

/-- The eight certified OUT tables. -/
def outTables : List PassDriverSelect.BFOutTable :=
  [PassDriverSelect.BF.outTable, PassDriverSelect.BF0o.outTable, PassDriverSelect.BF1e.outTable,
    PassDriverSelect.BF1o.outTable, PassDriverSelect.BF2e.outTable, PassDriverSelect.BF2o.outTable,
    PassDriverSelect.BF3e.outTable, PassDriverSelect.BF3o.outTable]

/-- The OUT tables run on the BF data. -/
theorem outTables_map_data : outTables.map (fun T => T.base.data) = bfData := rfl

theorem outTables_data : ∀ T ∈ outTables, T.base.data ∈ bfData := by
  intro T hT
  rw [← outTables_map_data]
  exact List.mem_map_of_mem hT

/-- The slot box of a BF station, and a slot at `y = -1` in both shapes reading `0`. -/
def slotsBoxB (D : Data) : Bool :=
  [false, true].all fun b => [false, true].all fun bp => (D.slots b bp).all fun x =>
    decide (-1 ≤ x.1 0) && decide (x.1 0 ≤ 31) && decide (-1 ≤ x.1 1) && decide (x.1 1 ≤ 20) &&
      decide (0 ≤ x.1 2) && decide (x.1 2 ≤ 7)

def slotsYm1B (D : Data) : Bool :=
  [false, true].all fun bp => (D.slots false bp).any fun x => decide (x.1 1 = -1)

theorem bfData_slots : bfData.all (fun D => slotsBoxB D && slotsYm1B D) = true := by
  decide +kernel

theorem slotsBox_mem {D : Data} (hD : slotsBoxB D = true) (b bp : Bool) {x : Slot}
    (hx : x ∈ D.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  simp only [slotsBoxB, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at hD
  cases b <;> cases bp
  · exact (by have := hD.1.1 x hx; tauto)
  · exact (by have := hD.1.2 x hx; tauto)
  · exact (by have := hD.2.1 x hx; tauto)
  · exact (by have := hD.2.2 x hx; tauto)

theorem shift_apply0 : (pos (-32) 0 0 : Position 3) 0 = -32 := rfl
theorem shift_apply1 : (pos (-32) 0 0 : Position 3) 1 = 0 := rfl
theorem shift_apply2 : (pos (-32) 0 0 : Position 3) 2 = 0 := rfl

theorem driver_shift (D : Data) : D.driver.shift = pos (-32) 0 0 := rfl

theorem tr_apply (v p : Position 3) (a : Fin 3) : Position.translate v p a = v a + p a := rfl

/-- **Every entry of a BF pass is a slot of a station, `32 k` west of the last
station**, `k <` the number of symbols. -/
theorem passSchedule_slot (D : Data) :
    ∀ (s : Fin D.n) (w : List (Bool × Bool)) (e : Entry 3 PassDriverSelect.Label),
      e ∈ D.driver.passSchedule s w →
      ∃ k : ℕ, k < w.length ∧ ∃ b bp : Bool, ∃ x ∈ D.slots b bp,
        e.1.1 = Position.translate (D.driver.origin k) x.1
  | _, [], e, h => by simp [Driver.passSchedule] at h
  | s, σ :: w, e, h => by
      rw [Driver.passSchedule_cons, List.mem_append] at h
      rcases h with h | h
      · simp only [Driver.placed, List.mem_map] at h
        obtain ⟨e0, he0, rfl⟩ := h
        obtain ⟨x, hx, rfl⟩ := he0
        exact ⟨w.length, by simp, _, _, x, hx, rfl⟩
      · obtain ⟨k, hk, b, bp, x, hx, he⟩ := passSchedule_slot D _ w e h
        exact ⟨k, by simp only [List.length_cons]; omega, b, bp, x, hx, he⟩

/-- **The leg frame of a pass of `L` symbols**: the driver frame (last station
at the origin, stations 32 apart towards `-x`) moved `32 (L - 1)` along `x`. -/
def legLocal (L : ℕ) (q : Position 3) : Pt := (q 0 + 32 * ((L : ℤ) - 1), q 1, q 2)

/-- **Every OUT station cell lies in `[-1, 32L - 1] × [-1, 20] × [0, 7]`** in
the leg frame, for every BF table, start state and word of `L` symbols. -/
theorem out_stations_tight (D : Data) (hD : D ∈ bfData) (s : Fin D.n) (w : List (Bool × Bool)) :
    ∀ e ∈ D.driver.passSchedule s w,
      let c := legLocal w.length e.1.1;
      -1 ≤ c.1 ∧ c.1 ≤ 32 * (w.length : ℤ) - 1 ∧ -1 ≤ c.2.1 ∧ c.2.1 ≤ 20 ∧
        0 ≤ c.2.2 ∧ c.2.2 ≤ 7 := by
  intro e he
  have hB : slotsBoxB D = true := by
    have := List.all_eq_true.mp bfData_slots D hD
    simp only [Bool.and_eq_true] at this
    exact this.1
  obtain ⟨k, hk, b, bp, x, hx, hpos⟩ := passSchedule_slot D s w e he
  have := slotsBox_mem hB b bp hx
  simp only [legLocal, hpos, tr_apply, Driver.origin_apply, shift_apply0,
    shift_apply1, shift_apply2]
  omega

/-- A station reading `0` writes `y = -1` (in both shapes reading `0`). -/
theorem out_station_ym1 (D : Data) (hD : D ∈ bfData) :
    ∀ (s : Fin D.n) (w : List (Bool × Bool)), (∃ a, (false, a) ∈ w) →
      ∃ e ∈ D.driver.passSchedule s w, e.1.1 1 = -1
  | _, [], ⟨_, h⟩ => by simp at h
  | s, σ :: w, ⟨a, h⟩ => by
      rw [List.mem_cons] at h
      rw [Driver.passSchedule_cons]
      rcases h with h | h
      · have hY : slotsYm1B D = true := by
          have := List.all_eq_true.mp bfData_slots D hD
          simp only [Bool.and_eq_true] at this
          exact this.2
        simp only [slotsYm1B, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          List.any_eq_true, decide_eq_true_eq] at hY
        have hσ : σ.1 = false := by rw [← h]
        have hx : ∃ x ∈ D.slots σ.1 (D.pick s σ.1 σ.2).1, x.1 1 = -1 := by
          rw [hσ]; cases (D.pick s false σ.2).1
          · exact hY.1
          · exact hY.2
        obtain ⟨x, hx, hy⟩ := hx
        refine ⟨translateEntry (D.driver.origin w.length)
          (D.slotEntry (D.rowOf s σ.1 σ.2) (D.altOf s σ.1 σ.2) x), ?_, ?_⟩
        · refine List.mem_append_left _ ?_
          simp only [Driver.placed, List.mem_map]
          refine ⟨_, ?_, rfl⟩
          exact ⟨x, hx, rfl⟩
        · simp only [translateEntry, translateMove, Data.slotEntry, tr_apply, Driver.origin_apply,
            shift_apply1, hy]
          ring
      · obtain ⟨e, he, hy⟩ := out_station_ym1 D hD _ w ⟨a, h⟩
        exact ⟨e, List.mem_append_right _ he, hy⟩

/-- **The first LU of a BF pass is `(-1, 1, 1)`** in the leg frame: the first
station (`w.length` symbols after it) has its template head, the LU slot
`(-1, 1, 1)` (`Data.WF.head`), at `origin w.length`. -/
theorem firstLU_legLocal (D : Data) (hwf : D.WF) (s : Fin D.n) (σ : Bool × Bool)
    (w : List (Bool × Bool)) :
    ((D.driver.passSchedule s (σ :: w)).head?.map fun e => legLocal (w.length + 1) e.1.1) =
      some (-1, 1, 1) := by
  have hh := hwf.head σ.1 (D.pick s σ.1 σ.2).1
  rw [Driver.passSchedule_cons]
  cases hsl : D.slots σ.1 (D.pick s σ.1 σ.2).1 with
  | nil => rw [hsl] at hh; simp at hh
  | cons x r =>
      rw [hsl] at hh
      simp only [List.head?_cons, Option.some.injEq] at hh
      simp only [Driver.placed, Data.driver, hsl, List.map_cons, List.cons_append,
        List.head?_cons, Option.map_some, Option.some.injEq]
      simp only [legLocal, translateEntry, translateMove, Data.slotEntry, hh, tr_apply,
        Driver.origin_apply, shift_apply0, shift_apply1, shift_apply2]
      simp only [PassDriverSelect.pos, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

/-- **The OUT handoff cell** (`Data.exitMove true` of the last station:
`(31, 2, 0)` at `origin 0`) is `(32L - 1, 2, 0)` in the leg frame, the first
cell of `outRoute` (`outRoute_head`). -/
theorem out_handoff_legLocal (L : ℕ) :
    legLocal L (pos 31 2 0) = (32 * (L : ℤ) - 1, 2, 0) := by
  simp only [legLocal, PassDriverSelect.pos, Prod.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  simp; ring

/-- **The OUT pass**: the leg-frame cells of the BF stations (every entry of
`passSchedule s w`) and of the `bterm` return of parity `odd`. -/
def outPassCells (D : Data) (odd : Bool) (s : Fin D.n) (w : List (Bool × Bool)) : List Pt :=
  (D.driver.passSchedule s w).map (fun e => legLocal w.length e.1.1) ++ outRoute odd w.length

/-- **Every cell of the OUT pass lies in `[-3, 32L] × [-1, 25] × [-1, 11]`**
(`L ≥ 1` symbols). -/
theorem out_pass_tight (D : Data) (hD : D ∈ bfData) (odd : Bool) (s : Fin D.n)
    (w : List (Bool × Bool)) (hn : w ≠ []) :
    ∀ c ∈ outPassCells D odd s w, Tight w.length (-1) 25 (-1) 11 c := by
  have hn1 : 1 ≤ w.length := List.length_pos_iff.mpr hn
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := out_stations_tight D hD s w e he
    unfold Tight; omega
  · have := out_route_tight odd w.length hn1 c hc
    unfold Tight at this ⊢; omega

/-- **The OUT pass over a word of `Lz n` symbols lies in
`R5ChainFootprint.stdBox n`** in its leg frame: every BF table (the data of
every `BF{d}{p}.outTable`), every start state (in particular `outS`), either
parity of the `bterm` return. -/
theorem out_pass_stdBox (n : ℕ) (D : Data) (hD : D ∈ bfData) (odd : Bool) (s : Fin D.n)
    (w : List (Bool × Bool)) (hL : (w.length : ℤ) = RetentionR5Home.Lz n) :
    ∀ c ∈ outPassCells D odd s w, R5ChainFootprint.stdBox n c := by
  have hL1 := (R5ChainFootprint.params n).2.2.2.2.2
  have hn : w ≠ [] := by
    intro h; rw [h] at hL; simp at hL; omega
  intro c hc
  have := out_pass_tight D hD odd s w hn c hc
  unfold Tight at this
  unfold R5ChainFootprint.stdBox
  rw [← hL]
  omega

/-- The OUT pass of each certified OUT table, from its OUT start state, lies in
`stdBox n`. -/
theorem outTable_pass_stdBox (n : ℕ) (T : PassDriverSelect.BFOutTable) (hT : T ∈ outTables)
    (odd : Bool) (w : List (Bool × Bool)) (hL : (w.length : ℤ) = RetentionR5Home.Lz n) :
    ∀ c ∈ outPassCells T.base.data odd T.outS w, R5ChainFootprint.stdBox n c :=
  out_pass_stdBox n T.base.data (outTables_data T hT) odd T.outS w hL

/-! ## 6. The chain legs -/

/-- The OUT and LIFT legs of chains 0, 1, 3 are the first two legs, both of
kind `.std`, at the bay `Z_k`: OUT one pass (`dz = 0`) at row `yF - 17`, LIFT
three passes (`dz = 7`) from row `yF`, same `ox = P`. -/
theorem chain_out_lift_legs (n : ℕ) :
    (∃ t, R5ChainFootprint.chain0 n =
      ⟨⟨ScaleR5.px (RetentionR5Home.Lz n), R5ChainFootprint.yF n - 17, 63, 0, (0, 0, 0), 0, 0, 0⟩, .std⟩ ::
      ⟨⟨ScaleR5.px (RetentionR5Home.Lz n), R5ChainFootprint.yF n, 63, 0, (0, 0, 0), 7, 0, 2⟩, .std⟩ :: t) ∧
    (∃ t, R5ChainFootprint.chain1 n =
      ⟨⟨ScaleR5.px (RetentionR5Home.Lz n), R5ChainFootprint.yF n - 17, 42, 0, (0, 0, 0), 0, 0, 0⟩, .std⟩ ::
      ⟨⟨ScaleR5.px (RetentionR5Home.Lz n), R5ChainFootprint.yF n, 42, 0, (0, 0, 0), 7, 0, 2⟩, .std⟩ :: t) ∧
    (∃ t, R5ChainFootprint.chain3 n =
      ⟨⟨ScaleR5.px (RetentionR5Home.Lz n), R5ChainFootprint.yF n - 17, 21, 0, (0, 0, 0), 0, 0, 0⟩, .std⟩ ::
      ⟨⟨ScaleR5.px (RetentionR5Home.Lz n), R5ChainFootprint.yF n, 21, 0, (0, 0, 0), 7, 0, 2⟩, .std⟩ :: t) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- **The OUT → LIFT and LIFT → LIFT handoffs are the `Leg.place` steps.**  The
OUT gate `(-1, 18, 0)` placed by the OUT leg (row `y - 17`, bay `z`) is
`(ox - 1, y + 1, z)`, directly below (`-z`) LIFT_1's LU `(-1, 1, 1)` placed by
pass `0` of the LIFT leg (row `y`, same `ox`, `z`), `(ox - 1, y + 1, z + 1)`; the
LIFT gate `(-1, 18, 7)` of pass `i` is directly below pass `i + 1`'s LU. -/
theorem handoff_place (ox y z i : ℤ) :
    RetentionR5Home.Leg.place ⟨ox, y - 17, z, 0, (0, 0, 0), 0, 0, 0⟩ 0 (-1, 18, 0) =
        (ox - 1, y + 1, z) ∧
      RetentionR5Home.Leg.place ⟨ox, y, z, 0, (0, 0, 0), 7, 0, 2⟩ 0 (-1, 1, 1) =
        (ox - 1, y + 1, z + 1) ∧
      RetentionR5Home.Leg.place ⟨ox, y, z, 0, (0, 0, 0), 7, 0, 2⟩ i (-1, 18, 7) =
        (ox - 1, y + 17 * i + 18, z + 7 * i + 7) ∧
      RetentionR5Home.Leg.place ⟨ox, y, z, 0, (0, 0, 0), 7, 0, 2⟩ (i + 1) (-1, 1, 1) =
        (ox - 1, y + 17 * i + 18, z + 7 * i + 8) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [RetentionR5Home.Leg.place, ScaleR5.rot] <;> omega

end Tile.Section4.Round3.R5ChainLiftOutBox

#print axioms Tile.Section4.Round3.R5ChainLiftOutBox.lift_pass_tight
#print axioms Tile.Section4.Round3.R5ChainLiftOutBox.lift_pass_stdBox
#print axioms Tile.Section4.Round3.R5ChainLiftOutBox.lift_pass_extent_attained
#print axioms Tile.Section4.Round3.R5ChainLiftOutBox.liftFirstLU
#print axioms Tile.Section4.Round3.R5ChainLiftOutBox.lift_handoff
#print axioms Tile.Section4.Round3.R5ChainLiftOutBox.out_route_tight
#print axioms Tile.Section4.Round3.R5ChainLiftOutBox.out_route_extent_attained
#print axioms Tile.Section4.Round3.R5ChainLiftOutBox.outRoute_head
#print axioms Tile.Section4.Round3.R5ChainLiftOutBox.outRoute_last
#print axioms Tile.Section4.Round3.R5ChainLiftOutBox.outTables_data
#print axioms Tile.Section4.Round3.R5ChainLiftOutBox.out_stations_tight
#print axioms Tile.Section4.Round3.R5ChainLiftOutBox.out_station_ym1
#print axioms Tile.Section4.Round3.R5ChainLiftOutBox.firstLU_legLocal
#print axioms Tile.Section4.Round3.R5ChainLiftOutBox.out_handoff_legLocal
#print axioms Tile.Section4.Round3.R5ChainLiftOutBox.out_pass_tight
#print axioms Tile.Section4.Round3.R5ChainLiftOutBox.out_pass_stdBox
#print axioms Tile.Section4.Round3.R5ChainLiftOutBox.outTable_pass_stdBox
#print axioms Tile.Section4.Round3.R5ChainLiftOutBox.chain_out_lift_legs
#print axioms Tile.Section4.Round3.R5ChainLiftOutBox.handoff_place
