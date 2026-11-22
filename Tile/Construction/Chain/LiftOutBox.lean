/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.ShearRule
public import Tile.Construction.Passes.Tdn.TDNKCellsGenerated
public import Tile.Construction.Chain.Footprint
public import Tile.Construction.Select.BF0eOut
public import Tile.Construction.Select.BF0oOut
public import Tile.Construction.Select.BF1eOut
public import Tile.Construction.Select.BF1oOut
public import Tile.Construction.Select.BF2eOut
public import Tile.Construction.Select.BF2oOut
public import Tile.Construction.Select.BF3eOut
public import Tile.Construction.Select.BF3oOut
public import Tile.Construction.Family.SelectStock
public import Tile.Geometry.SegmentCorners
import Tile.Construction.Select.SlotGeometry
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Chain.ShearRule
import all Init.Prelude
import all Init.Core

@[expose] public section


/-!
# The OUT and LIFT legs of the R5 output chains lie in the R1 pass box

`Tile.Construction.Chain.Footprint.chain0/1/3` begin with two legs of kind `.std`:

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
  `s = outS` (`Tile.Construction.Select.OutTable.out_render_physical`).  The station with
  `k` symbols still to read sits at `origin k = k • (-32, 0, 0)`;
  `legLocal L q = q + (32 (L - 1), 0, 0)` is the leg frame
  (`firstLU_legLocal`).
* **OUT's `bterm` return** (the keyed route from the handoff head
  `(31, 2, 0)` of the last station back west to the gate that launches
  LIFT_1): the unsheared serial route of `Tile.Construction.Chain.TrvRouteBox` (`outPre`, `outSegE`,
  `outSegW`, `outHead`: polylines through `Rule.tailCorners`, `lowerCorners`,
  `headCorners`), the cells of `cbp_stock.keyed_route(M, pi, 'bterm', ..)`, and
  `outRoute` assembles them (`outRoute_head`: it starts at the handoff
  cell `(32L - 1, 2, 0)`; `outRoute_last`: it ends at the gate
  `(-1, 18, 0)`, below LIFT_1's LU `(-1, 18, 1) = (0, 17, 0) + (-1, 1, 1)`).
* **LIFT_j**: `liftPass` assembles the `+7`-sheared pieces of
  `lift_r5.lift_pass('lft', j, ..)`: one station template per (parity, read bit,
  written bit), then the keyed return, each the polyline through its corners
  (`Tile.Construction.Chain.ShearRule.stationTurnsD 7`, `segTurnsD 0 7`, `headTurnsD 0 7`; the
  prefix is `Rule.tailCorners`, below the cut).  `R5LiftOutNumericBridge` proves that these are
  the former generated tables `PassDriverLiftOutGenerated.lift*` and `out*`, whose
  generator checks that `liftPass` reproduces the positions of
  `lift_r5.lift_pass` exactly (in order) for LIFT_1 on every full ABI word of
  `lift.lift1_shapes()` and LIFT_2/3 on every word of length `≤ 6`, both
  parities and modes.  The pieces are geometric (cells only): the LIFT stock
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

namespace Tile.Construction.Chain.LiftOutBox

open Tile.ATAM Tile.Geometry
open Tile.Construction.Select.Select
open Tile.Construction.Passes.Choice
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Model.Scale (Pt)

/-! ## 1. Assembling a pass from its pieces -/

/-- A piece cell moved `d` along `x`. -/
def sx (d : ℤ) (c : Pt) : Pt := (c.1 + d, c.2.1, c.2.2)

/-- The stations of a pass: station `i` (from the west) with shape `(b, b')`
has the template `st b b'` moved `32 i` east. -/
def stations (st : Bool → Bool → List Pt) : ℕ → List (Bool × Bool) → List Pt
  | _, [] => []
  | i, sh :: t => (st sh.1 sh.2).map (sx (32 * (i : ℤ))) ++ stations st (i + 1) t

/-- The keyed return of a pass over `n` stations: `pre` and the east segment at
`32 n - 1`, the west segments at `32 jj - 1` (`jj = n - 1, …, 1`), the head at
`-1` (`lift.keyed_route`). -/
def route (pre segE segW head : List Pt) (n : ℕ) : List Pt :=
  pre.map (sx (32 * (n : ℤ) - 1)) ++ segE.map (sx (32 * (n : ℤ) - 1)) ++
    ((List.range (n - 1)).reverse.flatMap fun (k : ℕ) => segW.map (sx (32 * ((k : ℤ) + 1) - 1))) ++
    head.map (sx (-1))

theorem mem_stations {st : Bool → Bool → List Pt} :
    ∀ (i : ℕ) (sh : List (Bool × Bool)) (c : Pt), c ∈ stations st i sh →
      ∃ k : ℕ, i ≤ k ∧ k < i + sh.length ∧ ∃ b b' : Bool, ∃ c0 ∈ st b b', c = sx (32 * (k : ℤ)) c0
  | _, [], c, h => by simp [stations] at h
  | i, sh :: t, c, h => by
      rw [stations, List.mem_append, List.mem_map] at h
      rcases h with ⟨c0, h0, rfl⟩ | h
      · exact ⟨i, le_rfl, by simp, sh.1, sh.2, c0, h0, rfl⟩
      · obtain ⟨k, h1, h2, b, b', c0, h0, rfl⟩ := mem_stations (i + 1) t c h
        exact ⟨k, by omega, by simp only [List.length_cons]; omega, b, b', c0, h0, rfl⟩

theorem mem_route {pre segE segW head : List Pt} {n : ℕ} {c : Pt}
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
def inB (x0 x1 y0 y1 z0 z1 : ℤ) (c : Pt) : Bool :=
  decide (x0 ≤ c.1) && decide (c.1 ≤ x1) && decide (y0 ≤ c.2.1) && decide (c.2.1 ≤ y1) &&
    decide (z0 ≤ c.2.2) && decide (c.2.2 ≤ z1)

theorem inB_iff {x0 x1 y0 y1 z0 z1 : ℤ} {c : Pt} :
    inB x0 x1 y0 y1 z0 z1 c = true ↔
      x0 ≤ c.1 ∧ c.1 ≤ x1 ∧ y0 ≤ c.2.1 ∧ c.2.1 ≤ y1 ∧ z0 ≤ c.2.2 ∧ c.2.2 ≤ z1 := by
  simp [inB, and_assoc]

theorem of_all {l : List Pt} {x0 x1 y0 y1 z0 z1 : ℤ} (h : l.all (inB x0 x1 y0 y1 z0 z1) = true)
    {c : Pt} (hc : c ∈ l) :
    x0 ≤ c.1 ∧ c.1 ≤ x1 ∧ y0 ≤ c.2.1 ∧ c.2.1 ≤ y1 ∧ z0 ≤ c.2.2 ∧ c.2.2 ≤ z1 :=
  inB_iff.mp (List.all_eq_true.mp h c hc)

/-! ## 3. LIFT -/

/-- The LIFT station template of parity `odd`, read bit `b`, written bit `b'`: the polyline
through the station corners sheared `+7` (`Tile.Construction.Chain.ShearRule.stationTurnsD 7`). -/
def liftSt (odd : Bool) (b b' : Bool) : List Pt :=
  Tile.Geometry.Segments.polyline (Tile.Construction.Chain.ShearRule.stationTurnsD 7 odd b b')

/-! The LIFT route pieces, in the frame of `route` (prefix and segments at `32 n - 1`, head at
`-1`): the serial route corners sheared `+7` (the prefix lies below the cut).  The same for
both parities; the parity argument is kept for the statements. -/

def liftPre (_odd : Bool) : List Pt :=
  Tile.Geometry.Segments.polyline
    (Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.tailCorners 0 0 ++ [((0, 8, 5) : Pt)])
def liftSegE (_odd : Bool) : List Pt :=
  Tile.Geometry.Segments.polyline (Tile.Construction.Chain.ShearRule.segTurnsD 0 7 true)
def liftSegW (_odd : Bool) : List Pt :=
  Tile.Geometry.Segments.polyline (Tile.Construction.Chain.ShearRule.segTurnsD 0 7 false)
def liftHead (_odd : Bool) : List Pt :=
  Tile.Geometry.Segments.polyline (Tile.Construction.Chain.ShearRule.headTurnsD 0 7)

/-- **One LIFT pass** (`LIFT_1`, `LIFT_2` or `LIFT_3`) over the station shapes
`sh` (read bit, written bit), in the leg frame: stations, then the keyed return,
sheared `+7` (`lift_r5.lift_pass('lft', j, ..)`; `R5LiftOutNumericBridge` proves that the pieces
are the former generated tables). -/
def liftPass (odd : Bool) (sh : List (Bool × Bool)) : List Pt :=
  stations (liftSt odd) 0 sh ++ route (liftPre odd) (liftSegE odd) (liftSegW odd) (liftHead odd)
      sh.length

/-- A polyline lies in a box when its segment boxes do (a test on the corners). -/
theorem all_inB_polyline {xs : List Pt} {x0 x1 y0 y1 z0 z1 : ℤ}
    (h : ∀ bx ∈ Tile.Geometry.Segments.pieceBoxes xs,
      Tile.Geometry.Segments.BoxIn x0 x1 y0 y1 z0 z1 bx) :
    (Tile.Geometry.Segments.polyline xs).all (inB x0 x1 y0 y1 z0 z1) = true := by
  refine List.all_eq_true.mpr fun c hc => inB_iff.mpr ?_
  have := Tile.Geometry.Segments.region_of_covers (Tile.Geometry.Segments.covers_polyline xs) h c hc
  unfold Tile.Geometry.Segments.InReg at this
  exact this

/-- Local piece extents (both parities), read off the corners. -/
theorem liftSt_box : ∀ odd b b' : Bool, (liftSt odd b b').all (inB (-1) 31 (-1) 20 0 10) =
    true := by
  intro odd b b'
  exact all_inB_polyline (by cases odd <;> cases b <;> cases b' <;> decide +kernel)

theorem liftPre_box : ∀ odd : Bool, (liftPre odd).all (inB 0 1 2 8 0 5) = true :=
  fun _ => all_inB_polyline (by decide +kernel)

theorem liftSegE_box : ∀ odd : Bool, (liftSegE odd).all (inB (-32) 1 8 18 (-1) 16) = true :=
  fun _ => all_inB_polyline (by decide +kernel)

theorem liftSegW_box : ∀ odd : Bool, (liftSegW odd).all (inB (-32) 0 8 19 (-1) 16) = true :=
  fun _ => all_inB_polyline (by decide +kernel)

theorem liftHead_box : ∀ odd : Bool, (liftHead odd).all (inB (-2) 2 8 25 6 18) = true :=
  fun _ => all_inB_polyline (by decide +kernel)

/-- The tight box of a pass over `n` stations: `[-3, 32n] × [y0, y1] × [z0, z1]`. -/
def Tight (n : ℕ) (y0 y1 z0 z1 : ℤ) (c : Pt) : Prop :=
  -3 ≤ c.1 ∧ c.1 ≤ 32 * (n : ℤ) ∧ y0 ≤ c.2.1 ∧ c.2.1 ≤ y1 ∧ z0 ≤ c.2.2 ∧ c.2.2 ≤ z1

/-- The route of a pass over `n ≥ 1` stations lies in `[-3, 32n]` along `x`
when its pieces have the local `x` extents of the generated tables. -/
theorem route_tight {pre segE segW head : List Pt} {n : ℕ} (hn : 1 ≤ n) {y0 y1 z0 z1 : ℤ}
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

theorem inB_mono {l : List Pt} {x0 x1 y0 y1 z0 z1 x0' x1' y0' y1' z0' z1' : ℤ}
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
      (inB_mono (liftPre_box odd) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
          (by norm_num))
      (inB_mono (liftSegE_box odd) le_rfl le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num))
      (inB_mono (liftSegW_box odd) le_rfl le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num))
      (inB_mono (liftHead_box odd) le_rfl le_rfl (by norm_num) le_rfl (by norm_num) le_rfl) c hc

/-- **A LIFT pass (`LIFT_1`, `LIFT_2`, `LIFT_3`) over a word of `Lz n` stations
lies in `Tile.Construction.Chain.Footprint.stdBox n`** in its leg frame. -/
theorem lift_pass_stdBox (n : ℕ) (odd : Bool) (sh : List (Bool × Bool))
    (hL : (sh.length : ℤ) = Tile.Construction.Chain.RetentionHome.Lz n) :
    ∀ c ∈ liftPass odd sh, Tile.Construction.Chain.Footprint.stdBox n c := by
  have hL1 := (Tile.Construction.Chain.Footprint.params n).2.2.2.2.2
  have hn : sh ≠ [] := by
    intro h; rw [h] at hL; simp at hL; omega
  intro c hc
  have := lift_pass_tight odd sh hn c hc
  unfold Tight at this
  unfold Tile.Construction.Chain.Footprint.stdBox
  rw [← hL]
  omega

/-! ### Membership witnesses, first LU and handoff -/

/-! ## 4. OUT: the `bterm` return -/

/-! The OUT `bterm` pieces, in the frame of `route`: the unsheared serial route corners
(`Tile.Construction.Chain.TrvRouteBox.preCells`, `segCells`, `headCells` moved by `-31`, resp.
`+1`).  The same for both parities; the parity argument is kept for the statements. -/

def outPre (_odd : Bool) : List Pt :=
  Tile.Geometry.Segments.polyline
    (Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.tailCorners 0 0 ++ [((0, 8, 5) : Pt)])
def outSegE (_odd : Bool) : List Pt :=
  Tile.Geometry.Segments.polyline
    (Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.lowerCorners 0 0 true ++ [((-32, 8, 5) : Pt)])
def outSegW (_odd : Bool) : List Pt :=
  Tile.Geometry.Segments.polyline
    (Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.lowerCorners 0 0 false ++ [((-32, 8, 5) : Pt)])
def outHead (_odd : Bool) : List Pt :=
  Tile.Geometry.Segments.polyline (Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.headCorners 0 0)

/-- **OUT's `bterm` return** over `n` stations, in the leg frame
(`cbp_stock.keyed_route(M, pi, 'bterm', 32n - 1, 0, 0, n)`, generator-checked
for `n = 1 .. 8`; unsheared). -/
def outRoute (odd : Bool) (n : ℕ) : List Pt :=
  route (outPre odd) (outSegE odd) (outSegW odd) (outHead odd) n

theorem outPre_box : ∀ odd : Bool, (outPre odd).all (inB 0 1 2 8 0 5) = true :=
  fun _ => all_inB_polyline (by decide +kernel)

theorem outSegE_box : ∀ odd : Bool, (outSegE odd).all (inB (-32) 1 8 18 (-1) 9) = true :=
  fun _ => all_inB_polyline (by decide +kernel)

theorem outSegW_box : ∀ odd : Bool, (outSegW odd).all (inB (-32) 0 8 19 (-1) 9) = true :=
  fun _ => all_inB_polyline (by decide +kernel)

theorem outHead_box : ∀ odd : Bool, (outHead odd).all (inB (-2) 2 8 25 (-1) 11) = true :=
  fun _ => all_inB_polyline (by decide +kernel)

/-- **The `bterm` return over `n ≥ 1` stations lies in
`[-3, 32n] × [2, 25] × [-1, 11]`.** -/
theorem out_route_tight (odd : Bool) (n : ℕ) (hn : 1 ≤ n) :
    ∀ c ∈ outRoute odd n, Tight n 2 25 (-1) 11 c :=
  route_tight hn
    (inB_mono (outPre_box odd) le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num))
    (inB_mono (outSegE_box odd) le_rfl le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num))
    (inB_mono (outSegW_box odd) le_rfl le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num))
    (inB_mono (outHead_box odd) le_rfl le_rfl (by norm_num) le_rfl le_rfl le_rfl)

/-! ## 5. OUT: the stations of the eight BF tables -/

/-- The data of the eight certified BF tables (sides `0..3`, parities `e`, `o`). -/
def bfData : List Data :=
  [Tile.Construction.Select.Select.BF.data, Tile.Construction.Select.Select.BF0o.data,
      Tile.Construction.Select.Select.BF1e.data,
    Tile.Construction.Select.Select.BF1o.data, Tile.Construction.Select.Select.BF2e.data,
        Tile.Construction.Select.Select.BF2o.data,
    Tile.Construction.Select.Select.BF3e.data, Tile.Construction.Select.Select.BF3o.data]

/-- The eight certified OUT tables. -/
def outTables : List Tile.Construction.Select.Select.BFOutTable :=
  [Tile.Construction.Select.Select.BF.outTable, Tile.Construction.Select.Select.BF0o.outTable,
      Tile.Construction.Select.Select.BF1e.outTable,
    Tile.Construction.Select.Select.BF1o.outTable, Tile.Construction.Select.Select.BF2e.outTable,
        Tile.Construction.Select.Select.BF2o.outTable,
    Tile.Construction.Select.Select.BF3e.outTable, Tile.Construction.Select.Select.BF3o.outTable]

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

/-- The two shape checks read only the shapes. -/
theorem slotsB_congr {D E : Data} (h : D.slots = E.slots) :
    (slotsBoxB D && slotsYm1B D) = (slotsBoxB E && slotsYm1B E) := by
  unfold slotsBoxB slotsYm1B
  rw [h]

/-- The slot box check from a bound on every slot. -/
theorem slotsBoxB_of {D : Data}
    (h : ∀ b bp : Bool, ∀ x ∈ D.slots b bp,
      -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7) :
    slotsBoxB D = true := by
  unfold slotsBoxB
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  intro b _ bp _ x hx
  exact h b bp x hx

/-- The `y = -1` check from a slot at `y = -1` in each shape reading `0`. -/
theorem slotsYm1B_of {D : Data} (h : ∀ bp : Bool, ∃ x ∈ D.slots false bp, x.1 1 = -1) :
    slotsYm1B D = true := by
  unfold slotsYm1B
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  intro bp _
  exact h bp

/-- The tables of sides `1`, `2`, `3` have the shapes of the side-`0` table of their parity
(`Tile.Construction.Family.SelectStock`), so the check is made on `BF` and `BF0o` only, whose slot
positions are read off the station corners (`Tile.Construction.Select.SlotGeometry`). -/
theorem bfData_slots : bfData.all (fun D => slotsBoxB D && slotsYm1B D) = true := by
  have he :
      (slotsBoxB Tile.Construction.Select.Select.BF.data &&
          slotsYm1B Tile.Construction.Select.Select.BF.data) = true := by
    rw [Bool.and_eq_true]
    refine ⟨slotsBoxB_of fun b bp x hx => ?_, slotsYm1B_of
        Tile.Construction.Select.SlotGeometry.even_ym1⟩
    have := Tile.Construction.Select.SlotGeometry.even_slot_box b bp x hx
    omega
  have ho :
      (slotsBoxB Tile.Construction.Select.Select.BF0o.data &&
          slotsYm1B Tile.Construction.Select.Select.BF0o.data) = true := by
    rw [Bool.and_eq_true]
    exact ⟨slotsBoxB_of Tile.Construction.Select.SlotGeometry.odd_slot_box,
      slotsYm1B_of Tile.Construction.Select.SlotGeometry.odd_ym1⟩
  rw [List.all_eq_true]
  intro D hD
  simp only [bfData, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact he
  · exact ho
  · exact (slotsB_congr BF1e.slots_eq).trans he
  · exact (slotsB_congr BF1o.slots_eq).trans ho
  · exact (slotsB_congr BF2e.slots_eq).trans he
  · exact (slotsB_congr BF2o.slots_eq).trans ho
  · exact (slotsB_congr BF3e.slots_eq).trans he
  · exact (slotsB_congr BF3o.slots_eq).trans ho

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
    ∀ (s : Fin D.n) (w : List (Bool × Bool)) (e : Entry 3 Tile.Construction.Select.Select.Label),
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
`Tile.Construction.Chain.Footprint.stdBox n`** in its leg frame: every BF table (the data of
every `BF{d}{p}.outTable`), every start state (in particular `outS`), either
parity of the `bterm` return. -/
theorem out_pass_stdBox (n : ℕ) (D : Data) (hD : D ∈ bfData) (odd : Bool) (s : Fin D.n)
    (w : List (Bool × Bool)) (hL : (w.length : ℤ) = Tile.Construction.Chain.RetentionHome.Lz n) :
    ∀ c ∈ outPassCells D odd s w, Tile.Construction.Chain.Footprint.stdBox n c := by
  have hL1 := (Tile.Construction.Chain.Footprint.params n).2.2.2.2.2
  have hn : w ≠ [] := by
    intro h; rw [h] at hL; simp at hL; omega
  intro c hc
  have := out_pass_tight D hD odd s w hn c hc
  unfold Tight at this
  unfold Tile.Construction.Chain.Footprint.stdBox
  rw [← hL]
  omega

/-- The OUT pass of each certified OUT table, from its OUT start state, lies in
`stdBox n`. -/
theorem outTable_pass_stdBox (n : ℕ) (T : Tile.Construction.Select.Select.BFOutTable)
    (hT : T ∈ outTables)
    (odd : Bool) (w : List (Bool × Bool)) (hL : (w.length : ℤ) =
        Tile.Construction.Chain.RetentionHome.Lz n) :
    ∀ c ∈ outPassCells T.base.data odd T.outS w, Tile.Construction.Chain.Footprint.stdBox n c :=
  out_pass_stdBox n T.base.data (outTables_data T hT) odd T.outS w hL

/-! ## 6. The chain legs -/

end Tile.Construction.Chain.LiftOutBox

#print axioms Tile.Construction.Chain.LiftOutBox.lift_pass_tight
#print axioms Tile.Construction.Chain.LiftOutBox.lift_pass_stdBox
#print axioms Tile.Construction.Chain.LiftOutBox.out_route_tight
#print axioms Tile.Construction.Chain.LiftOutBox.outTables_data
#print axioms Tile.Construction.Chain.LiftOutBox.out_stations_tight
#print axioms Tile.Construction.Chain.LiftOutBox.out_pass_tight
#print axioms Tile.Construction.Chain.LiftOutBox.out_pass_stdBox
#print axioms Tile.Construction.Chain.LiftOutBox.outTable_pass_stdBox
