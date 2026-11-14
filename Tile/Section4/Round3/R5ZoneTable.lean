/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainTemplatesAll
public import Tile.Section4.Round3.MacroSeedR5Census
public import Tile.Section4.Round3.MacroSeedR5Lane
public import Tile.Section4.Round3.R5AttributionSlots2
public import Tile.Section4.Round3.R5NativeWritersFull
public import Tile.Section4.Round3.R5FamNativeSelected2
public import Tile.Section4.Round3.R5IntakeTailConcrete
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData

@[expose] public section


/-!
# The static zone table of an R5 block (Z1/Z2 of `WORLD-STEP-ARCHITECTURE` §3)

# The static zone table of an R5 block (Z1/Z2 of `WORLD-STEP-ARCHITECTURE` §3)

Every zone is a box in the centred frame of its block (`cellAt n b w = at_ n (embed b) w`),
turned by a side; none depends on free schedule data.

## Zones (§2, §4)

* `centreZone`: `C7Box`, `|x|, |y| ≤ 1`, `z ∈ [-15, -13]` around the centre `(0, 0, -14)`
  (`centre_eq`, under `CentreIsRace`, which holds by `rfl` for the native data:
  `centreIsRace_nD`).  It holds the centre, the four tips and the two vertical cells
  (`centre_mem_centreZone`, `tip_mem_centreZone`, `vcell_mem_centreZone`).
* `outZone`: the in-block own-chain cells `chainCells` (OUT, LIFT, TRAVEL, DELAY, TDM, TDN legs
  of chains 0, 1, 3, all four sides, `R5ChainFootprint.chainLegs`), any `ChainTemplates`.
* `selZone n b d`: `SelBox0` turned by `d`, the unwound `R5SelectFits.fits_cell` box
  (`x ∈ [-32L-77, 11]`, `y ∈ [-a-42, -a+138]`, `z ∈ [-60, 60]`, `a = 17h + 57`);
  `selZoneD`: the same with `y ≥ -a + 17`.
* `q6Zone n b k`: `Q6Box0` turned by `k`, the Q6SER band of a lane turned by `k`
  (`x ∈ [-32L-115, -18]`, `y ∈ [-17h-57, -17h-31]`, `z ∈ [-18, 7]`).

## Containment of the concrete schedules (§6, §9, §10)

* `schedJ_mem_selZone`: every SELECT row cell of argument `a` is in `selZone D.n b a.d`;
  `exitMoveJ_mem_selZone`: so is SELECT's final exit (so `VJ ⊆ selZone`);
  `schedJ_mem_selZoneD` under the carried table fact `SelSlotsLow`.
* `wSched_mem_q6Zone`: the world Q6SER part of the intake of `(b, s)` is in
  `q6Zone n b (opp s)`; `recvCell_q6` for any odd Q6SER geometry cell.
* the centre's seven cells: §6.

## Z1 (one block) — proved

`centre_sel_disjoint`, `centre_q6_disjoint`, `centre_out_disjoint` (chains stay at `z ≥ -1`),
`out_sel_disjoint`, `out_q6_disjoint` (per leg: `chainLegs_zone`, `omega` on the `ScaleR5`
closed forms, every `n`, all 16 side/turn pairs), `sel_sel_disjoint`, `q6_q6_disjoint`,
`sel_q6_disjoint` (`d ≠ k`).  **The one box contact**: `sel_q6_meet`, the SELECT box of side `d`
meets the Q6SER band turned by `d` (the SELECT row is the pass 17 rows above the Q6SER row of
that lane, columns aligned).  It is not on the designated list of §2; it is the contact of the
selected job with its own backing lane, which has retired before the claim.  At template level
the two rows share the chain-frame cells `cp i (-1, 16..19, 2)`, `cp i (2, 17, 0)`,
`cp i (2, 19, 0)`, `cp i (5, 18..20, 3)` of a column `i` (off-line union over the 8 SELECT
tables and the 7 odd Q6SER geometries); whether a pair is realised depends on the bits.

## Z2 (across blocks) — proved for the concrete zones

* `chainLegs_strip`: an own-chain pass cell outside its home cube is in a receiving strip of the
  neighbour (every leg, every side, every `n`).
* `q6_chain_only_sender`: **an own-chain cell of any block `c` in the Q6SER zone of the intake
  of `(b, s)` is a chain cell of its sender `(incoming b s).1`** (`q6_chain_sender`,
  `q6_strip_face`).
* `centre_chain_disjoint`, `selD_chain_disjoint`: no chain of any block meets a centre zone or
  a deep SELECT zone (`zone_chain_disjoint`).
* `zoneOf_disjoint_of_ne`, `outZone_disjoint_of_ne`, `zoneOf_out_disjoint_of_ne`: in-cube zones
  of different blocks are disjoint.

## The selected window of `R5FamNativeSelected2` (§10, §11)

* `centre_not_mem_V2`: **the centre is not in `V2 = cells (retNativeS ++ cdFullJ) ∪ VJ`**
  (under `CentreIsRace` only): RET's frame hits the centre only at the claim position, a
  blocker distinct from every walk cell (`PassDriverReturn.nodup_all`); every C′/D′ cell has
  RET-frame `x ≤ -1 < 32n + 49` (`cellsK_x`); the SELECT row and its exit lie in `selZone`.
* `retWalk_q6_contact`: the only template-level coincidence of a RET walk with any concrete
  zone other than `vcell b zp` (off-line census against the centre's seven cells, all Q6SER and
  SELECT template cells of all four turns and all own-chain boxes): the route-B cell
  `b₀ + (-2, 3, 0)` is the lane cell `cp (C - M) (-2, 20, -14)`, a cell of Q6SER geometry `4`
  only, which the Q6SER automaton never uses at stations `M`, `M + 1` (it is reached only at
  stations `≡ 3 mod 6`, `M = 17 + 6 wh ≡ 5`).  RET walks of different sides share the start
  column `(0, 0, -13 .. -2)`; that is harmless for `RetIdle` (all are required vacant).

## Intake tail and dispatch zones (§13, §14)

* `tailZone n b k`: the lane home quadrant `x ≤ 0`, `y < 0` (open towards the cube), turned by
  `k`.  `tail_tail_disjoint`;
  `tail_chain_only_sender` (Z2: a chain cell of another block in the tail zone of `(b, s)` is
  the sender's); `apexCell_mem_tailZone` (every RACE55 bridge cell, `apexCell_local`:
  `(apexOff k, -14)` turned by `opp s`); `tip_local` (`tip D 2 b s` is `(0, -1, -14)` turned by
  `opp s`); `tailZone_seven`: of the centre, the four tips and the two vertical cells only the
  own tip is in the tail zone.  Carried: `P5InTail` (the `x`-half follows from
  `ProbeScheduleIdx.schedCell_bounds`; no Lean `y`-bound of the complete P5 schedule exists).
  The tail zone is **not** separated from the own chains (`z` is free in it; the P5 chain pieces
  have no `z`-bound) — that row stays in `TailContacts.own_chain`.
* `dispZone n b Z` (`Z` carried, `DispatchZoned`/`DispatchContacts`): `disp_chain_own` (no
  foreign chain reaches it), `disp_centre_disjoint`.

## Carried (named, §9, §12)

`SelSlotsLow` (table fact, off-line `y ∈ [-1, 20]`); `IntakeTailZoned` + `TailContacts`
(the PROBE/bridge tail is free `IntakeLaw.tail`; includes the tip identification C1b);
`DispatchZoned` + `DispatchContacts` (`DispData.u, V, Vg` are free); `TailOffRetWalk` (no tail
writes a RET-walk cell; needed by `RetIdle`).

No `sorry`, `axiom` or `native_decide`; no `decide` over a stock or generated table (the
`decide`s inherited from `R5SelectFits.slotBox_all`, `P7RegionShallow.qGeoBoxOK_true`,
`R5CdNativeJ.head_geom`/`per_geom`/`tail_geom`, `PassDriverReturn.nodup_all` are upstream).
-/

open Tile.Section4.Round3.R5CdNativeJ (cdFullJ cellsK cdOff cdFull_cell mem_persC head_geom per_geom tail_geom sh)
set_option autoImplicit false

namespace Tile.Section4.Round3.R5ZoneTable

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open Tile.ATAM.R5Service (Macro Side Edge Cell)
open Tile.Section4.Round3.RetentionR5Commit (InCube at_)
open Tile.Section4.Round3.RetentionR5Home (Lz hz vec place Leg)
open Tile.Section4.Round3.ScaleR5 (Pt rot rot1)
open Tile.Section4.Round3.R5ChainFootprint (chainLegs chainCells ChainLeg kindBox stdBox dlyBox)
open Tile.Section4.U4 (Race55Source.zp Race55Source.zm)

/-! ## 0. Cells of a block in its centred frame -/

/-- The cell of block `b` at centred offset `w`. -/
abbrev cellAt (n : ℕ) (b : Macro) (w : Pt) : Cell := at_ n (Paper.GridLayout.slice.embed b) w

/-- A unit translation of a centred cell is the centred cell of the translated offset. -/
theorem translate_cellAt (n : ℕ) (b : Macro) (w v : Pt) :
    Position.translate (vec v) (cellAt n b w) = cellAt n b (w + v) := by
  funext k
  simp only [cellAt, at_, Position.translate, Pi.add_apply, vec]
  fin_cases k <;> simp <;> ring

/-! ## 1. The centre's seven cells -/

section Centre

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode)

/-- The static fact that `D`'s decoder centre is R5's race centre `ReprR5.centerOff`
(true by `rfl` for the native all-code data, `R5NativeSeedFields`). -/
def CentreIsRace : Prop :=
  ∀ i, ((D.center i : Fin D.scale) : ℕ) = ((ReprR5.centerOff D.n i : Fin _) : ℕ)

end Centre

/-! ## 2. The local boxes of the concrete zones (centred frame, before the side turn) -/

/-- `rot` as a function of the side, unfolded. -/
theorem rot_cases (v : Pt) (d : Fin 4) :
    rot v d = match d with
      | 0 => v
      | 1 => (v.2.1, -v.1, v.2.2)
      | 2 => (-v.1, -v.2.1, v.2.2)
      | 3 => (-v.2.1, v.1, v.2.2) := by
  obtain ⟨x, y, z⟩ := v
  fin_cases d <;> simp [rot, rot1]

/-- The centre's seven cells, boxed: `|x|, |y| ≤ 1`, `z ∈ [-15, -13]`. -/
def C7Box (w : Pt) : Prop :=
  -1 ≤ w.1 ∧ w.1 ≤ 1 ∧ -1 ≤ w.2.1 ∧ w.2.1 ≤ 1 ∧ -15 ≤ w.2.2 ∧ w.2.2 ≤ -13

/-- **The SELECT row box** of side `0` (`R5SelectFits.fits_cell` unwound): the selected
row's origin `(-(32L + 17) + 32(len - 1), -a + 18, 0)` plus a station offset `(-32m, 0, 0)`,
`m < len ≤ L`, plus a slot cell of `R5SelectFits.InBox`; `a = 17h + 57`. -/
def SelBox0 (n : ℕ) (v : Pt) : Prop :=
  -32 * Lz n - 77 ≤ v.1 ∧ v.1 ≤ 11 ∧ -(17 * hz n + 57) - 42 ≤ v.2.1 ∧
    v.2.1 ≤ -(17 * hz n + 57) + 138 ∧ -60 ≤ v.2.2 ∧ v.2.2 ≤ 60

/-- **The Q6SER band** of a lane, in the receiver's frame before the side turn:
`laneCell`'s offset `(gX + x + 1, gY + y - 1, z)` of a column `j < L` cell `cp j q`,
`q` in the odd Q6SER geometry box `x ∈ [-98, 31]`, `y ∈ [-1, 25]`, `z ∈ [-18, 7]`
(`P7RegionShallow.qGeoBoxOK`). -/
def Q6Box0 (n : ℕ) (v : Pt) : Prop :=
  -32 * Lz n - 115 ≤ v.1 ∧ v.1 ≤ -18 ∧ -(17 * hz n) - 57 ≤ v.2.1 ∧ v.2.1 ≤ -(17 * hz n) - 31 ∧
    -18 ≤ v.2.2 ∧ v.2.2 ≤ 7

/-- A box turned to side `d`. -/
def Turned (B : Pt → Prop) (d : Fin 4) (w : Pt) : Prop := ∃ v, B v ∧ w = rot v d

/-! ## 3. Own chains (OUT): every in-block cell avoids the centre, SELECT and Q6SER boxes -/

/-- The per-leg zone property: no pass cell of the leg, on any side, is in the centre box,
any turned SELECT box or any turned Q6SER box. -/
def LegZoneOK (n : ℕ) (l : ChainLeg) : Prop :=
  ∀ (side : Fin 4) (i : ℤ) (u : Pt), l.leg.lo ≤ i → i ≤ l.leg.hi → kindBox n l.kind u →
    -1 ≤ (rot (l.leg.place i u) side).2.2 ∧
    (∀ d : Fin 4, ∀ v, SelBox0 n v → rot (l.leg.place i u) side ≠ rot v d) ∧
    (∀ d : Fin 4, ∀ v, Q6Box0 n v → rot (l.leg.place i u) side ≠ rot v d)

open Tile.Section4.Round3.R5ChainFootprint (params dlyLast_le yF T1 T31 T32 T33 chain0 chain1 chain3)

macro "zone_ok " n:term : tactic => `(tactic| (
  intro side i u hlo hhi hu
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  have hD := dlyLast_le $n
  obtain ⟨x, y, z⟩ := u
  simp only [kindBox, stdBox, dlyBox] at hu
  refine ⟨?_, ?_, ?_⟩
  · fin_cases side <;>
      simp [Leg.place, rot, rot1, T1, T31, T32, T33, yF, ScaleR5.px] at hlo hhi ⊢ <;> omega
  · intro d v hv
    obtain ⟨v1, v2, v3⟩ := v
    simp only [SelBox0] at hv
    intro heq
    fin_cases side <;> fin_cases d <;>
      simp [Leg.place, rot, rot1, T1, T31, T32, T33, yF, ScaleR5.px] at hlo hhi heq <;> omega
  · intro d v hv
    obtain ⟨v1, v2, v3⟩ := v
    simp only [Q6Box0] at hv
    intro heq
    fin_cases side <;> fin_cases d <;>
      simp [Leg.place, rot, rot1, T1, T31, T32, T33, yF, ScaleR5.px] at hlo hhi heq <;> omega))

open Tile.Section4.Round3.R5ServiceInstallLayout (embed_injective)

/-- The zone of block `b` with local box `B`: the cells `cellAt n b w`, `B w`. -/
def zoneOf (n : ℕ) (b : Macro) (B : Pt → Prop) : Set Cell := {p | ∃ w, B w ∧ p = cellAt n b w}

/-- **Centre zone** of `b`: the centre box around `(0, 0, -14)`. -/
def centreZone (n : ℕ) (b : Macro) : Set Cell := zoneOf n b C7Box

/-- **SELECT zone** of `b` on side `d`. -/
def selZone (n : ℕ) (b : Macro) (d : Fin 4) : Set Cell := zoneOf n b (Turned (SelBox0 n) d)

/-- **Q6SER lane zone** of `b` for a lane turned by `k` (the intake of slot `s` is turned by
`(incoming b s).2 = opp s`). -/
def q6Zone (n : ℕ) (b : Macro) (k : Fin 4) : Set Cell := zoneOf n b (Turned (Q6Box0 n) k)

/-- **OUT zone** of `b` (in-block part): own-chain cells of `b` lying in `b`'s block. -/
def outZone (n : ℕ) (tpl : R5ChainFootprint.ChainTemplates n) (b : Macro) : Set Cell :=
  {p | p ∈ chainCells n tpl (Paper.GridLayout.slice.embed b) ∧
    blockIndex (ReprR5.blockScale n) p = Paper.GridLayout.slice.embed b}

theorem c7_inCube (n : ℕ) {w : Pt} (h : C7Box w) : InCube (ReprR5.halfScale n) w := by
  have := RetentionR5Commit.half_ge n
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem sel_inCube (n : ℕ) {d : Fin 4} {w : Pt} (h : Turned (SelBox0 n) d w) :
    InCube (ReprR5.halfScale n) w := by
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
  obtain ⟨⟨x, y, z⟩, ⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩ := h
  rw [hH]
  fin_cases d <;> simp [InCube, rot, rot1] at * <;> omega

theorem q6_inCube (n : ℕ) {k : Fin 4} {w : Pt} (h : Turned (Q6Box0 n) k w) :
    InCube (ReprR5.halfScale n) w := by
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
  obtain ⟨⟨x, y, z⟩, ⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩ := h
  rw [hH]
  fin_cases k <;> simp [InCube, rot, rot1] at * <;> omega

/-- Two in-cube zone cells of blocks `b, c` agree only for `b = c` and the same offset. -/
theorem cellAt_inj (n : ℕ) {b c : Macro} {w w' : Pt} (hw : InCube (ReprR5.halfScale n) w)
    (hw' : InCube (ReprR5.halfScale n) w') (h : cellAt n b w = cellAt n c w') : b = c ∧ w = w' := by
  obtain ⟨hb, hww⟩ := RetentionR5Commit.at_injective n hw hw' h
  exact ⟨embed_injective hb, hww⟩

/-- An in-block own-chain cell is the cell of an in-cube own-chain offset. -/
theorem outZone_local {n : ℕ} {tpl : R5ChainFootprint.ChainTemplates n} {b : Macro} {p : Cell}
    (hp : p ∈ outZone n tpl b) :
    ∃ (side : Fin 4) (l : ChainLeg) (_ : l ∈ chainLegs n) (i : ℤ) (u : Pt),
      l.leg.lo ≤ i ∧ i ≤ l.leg.hi ∧ kindBox n l.kind u ∧
      InCube (ReprR5.halfScale n) (rot (l.leg.place i u) side) ∧
      p = cellAt n b (rot (l.leg.place i u) side) := by
  obtain ⟨⟨side, l, hl, i, hlo, hhi, u, hu, rfl⟩, hb⟩ := hp
  rw [RetentionR5Commit.place_eq_at] at hb ⊢
  exact ⟨side, l, hl, i, u, hlo, hhi, tpl.box l i u hu,
    R5ChainFootprint.inCube_of_blockIndex n _ _ hb, rfl⟩

/-! ## 5. Z1: the concrete zones of one block -/

/-- The centre zone misses the SELECT zones. -/
theorem centre_sel_disjoint (n : ℕ) (b : Macro) (d : Fin 4) :
    Disjoint (centreZone n b) (selZone n b d) := by
  rw [Set.disjoint_left]
  rintro p ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
  obtain ⟨-, rfl⟩ := cellAt_inj n (c7_inCube n hw) (sel_inCube n hw') he
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
  obtain ⟨⟨x, y, z⟩, ⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩ := hw'
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hw
  fin_cases d <;> simp [rot, rot1] at * <;> omega

/-- The centre zone misses the Q6SER zones. -/
theorem centre_q6_disjoint (n : ℕ) (b : Macro) (k : Fin 4) :
    Disjoint (centreZone n b) (q6Zone n b k) := by
  rw [Set.disjoint_left]
  rintro p ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
  obtain ⟨-, rfl⟩ := cellAt_inj n (c7_inCube n hw) (q6_inCube n hw') he
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
  obtain ⟨⟨x, y, z⟩, ⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩ := hw'
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hw
  fin_cases k <;> simp [rot, rot1] at * <;> omega

/-- SELECT zones of different sides are disjoint. -/
theorem sel_sel_disjoint (n : ℕ) (b : Macro) {d d' : Fin 4} (hd : d ≠ d') :
    Disjoint (selZone n b d) (selZone n b d') := by
  rw [Set.disjoint_left]
  rintro p ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
  obtain ⟨-, rfl⟩ := cellAt_inj n (sel_inCube n hw) (sel_inCube n hw') he
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
  obtain ⟨⟨x, y, z⟩, ⟨h1, h2, h3, h4, h5, h6⟩, he1⟩ := hw'
  obtain ⟨⟨x', y', z'⟩, ⟨g1, g2, g3, g4, g5, g6⟩, rfl⟩ := hw
  fin_cases d <;> fin_cases d' <;> simp [rot, rot1] at * <;> omega

/-- Q6SER zones of different turns are disjoint. -/
theorem q6_q6_disjoint (n : ℕ) (b : Macro) {k k' : Fin 4} (hk : k ≠ k') :
    Disjoint (q6Zone n b k) (q6Zone n b k') := by
  rw [Set.disjoint_left]
  rintro p ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
  obtain ⟨-, rfl⟩ := cellAt_inj n (q6_inCube n hw) (q6_inCube n hw') he
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
  obtain ⟨⟨x, y, z⟩, ⟨h1, h2, h3, h4, h5, h6⟩, he1⟩ := hw'
  obtain ⟨⟨x', y', z'⟩, ⟨g1, g2, g3, g4, g5, g6⟩, rfl⟩ := hw
  fin_cases k <;> fin_cases k' <;> simp [rot, rot1] at * <;> omega

/-- A SELECT zone misses the Q6SER zones of the other three turns. -/
theorem sel_q6_disjoint (n : ℕ) (b : Macro) {d k : Fin 4} (hdk : d ≠ k) :
    Disjoint (selZone n b d) (q6Zone n b k) := by
  rw [Set.disjoint_left]
  rintro p ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
  obtain ⟨-, rfl⟩ := cellAt_inj n (sel_inCube n hw) (q6_inCube n hw') he
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
  obtain ⟨⟨x, y, z⟩, ⟨h1, h2, h3, h4, h5, h6⟩, he1⟩ := hw'
  obtain ⟨⟨x', y', z'⟩, ⟨g1, g2, g3, g4, g5, g6⟩, rfl⟩ := hw
  fin_cases d <;> fin_cases k <;> simp [rot, rot1] at * <;> omega

/-! ## 6. The concrete schedules lie in their zones -/

section CentreCells

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode)

/-- A unit step has coordinates in `[-1, 1]`. -/
theorem step_bounds (e : Direction 3) (i : Fin 3) : -1 ≤ e.step i ∧ e.step i ≤ 1 := by
  obtain ⟨ax, sg⟩ := e
  cases sg <;> fin_cases ax <;> fin_cases i <;>
    simp [Direction.step, AxisSign.coefficient]

end CentreCells

section Select

open Tile.Section4.Round3.PassDriverChoice
open Tile.Section4.Round3.PassDriverSelect

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode)

/-- `rotQn` is `rot` on coordinates. -/
theorem rotQn_eq_vec_rot (d : Fin 4) (p : Position 3) :
    R5SelectSites.rotQn (d : ℕ) p = vec (rot (p 0, p 1, p 2) d) := by
  fin_cases d <;> funext i <;> fin_cases i <;>
    simp [R5SelectSites.rotQn, R5SelectSites.rotQ, rot, rot1, vec, PassDriverRaceGenerated.pos]

end Select

section Intake

open Tile.Section4.Round3.Q6serRetFrame (qFrame)
open Tile.Section4.Round3.R5PayloadScale (r5C)
open Tile.Section4.Round3.R5ServiceInstallLayout (incoming destination_incoming rotSide
  rot_eq_rotSide gX gY opp)

variable {SL : Type} [DecidableEq SL] {U : System 3 SL}

/-- A receiver cell `recvCell n e (cp j q)` of a Q6SER geometry cell is the turned centred
cell of `Q6Box0`. -/
theorem recvCell_q6 (n : ℕ) (e : Edge) {j g : ℕ} (hj : j < ScaleR5.wordLengthR5 n) (hg : g < 7)
    {q : ℤ × ℤ × ℤ} (hq : q ∈ R5ServiceSeam.qGeo true g) :
    R5ServiceSeam.recvCell n e (PassDriverChain.cp (j : ℤ) q) ∈
      q6Zone n (R5ServiceInstallLayout.destination e) e.2 := by
  have hbox := P7RegionShallow.qGeoBoxOK_true
  simp only [P7RegionShallow.qGeoBoxOK, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hbox
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hbox g hg q hq
  obtain ⟨c0, c1, c2⟩ := R5ServiceSeam.cp_coords (j : ℤ) q
  refine ⟨_, ⟨(gX n + PassDriverChain.cp (j : ℤ) q 0 + 1, gY n + PassDriverChain.cp (j : ℤ) q 1 - 1,
    PassDriverChain.cp (j : ℤ) q 2), ?_, (rot_eq_rotSide e.2 _).symm⟩, rfl⟩
  have hL : (j : ℤ) + 1 ≤ Lz n := by unfold Lz; omega
  simp only [Q6Box0, gX, gY, c0, c1, c2]
  omega

end Intake

/-! ## 7. Z2: across blocks -/

open Tile.Section4.Round3.RetentionR5Commit (InStrip recv dirOf)

/-- The strip property of one leg: a pass cell outside the home cube lies in the receiving strip
of face `side + j` (`j` the leg's frame turn) of the neighbour across that face. -/
def LegStripOK (n : ℕ) (l : ChainLeg) : Prop :=
  ∀ (side : Fin 4) (i : ℤ) (u : Pt), l.leg.lo ≤ i → i ≤ l.leg.hi → kindBox n l.kind u →
    ¬ InCube (ReprR5.halfScale n) (rot (l.leg.place i u) side) →
    ∃ f : Fin 4, InStrip (ReprR5.halfScale n) f
      (recv (ScaleR5.scaleR5 n) f (rot (l.leg.place i u) side))

macro "strip_ok " n:term : tactic => `(tactic| (
  intro side i u hlo hhi hu hout
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  have hc := RetentionR5Home.scale_eq $n
  have hD := dlyLast_le $n
  obtain ⟨x, y, z⟩ := u
  simp only [kindBox, stdBox, dlyBox] at hu
  rw [hH] at hout
  fin_cases side <;>
    simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF,
      ScaleR5.px] at hlo hhi hout <;>
    first
    | exact ⟨0, by rw [hH, hc]; simp [InStrip, recv, dirOf, Leg.place, rot, rot1, T1, T31, T32, T33, yF, ScaleR5.px]; omega⟩
    | exact ⟨1, by rw [hH, hc]; simp [InStrip, recv, dirOf, Leg.place, rot, rot1, T1, T31, T32, T33, yF, ScaleR5.px]; omega⟩
    | exact ⟨2, by rw [hH, hc]; simp [InStrip, recv, dirOf, Leg.place, rot, rot1, T1, T31, T32, T33, yF, ScaleR5.px]; omega⟩
    | exact ⟨3, by rw [hH, hc]; simp [InStrip, recv, dirOf, Leg.place, rot, rot1, T1, T31, T32, T33, yF, ScaleR5.px]; omega⟩))

/-- A Q6SER zone offset turned by `k` lies in no receiving strip but strip `k`. -/
theorem q6_strip_face (n : ℕ) {k f : Fin 4} {w : Pt} (hw : Turned (Q6Box0 n) k w)
    (hs : InStrip (ReprR5.halfScale n) f w) : f = k := by
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
  obtain ⟨⟨x, y, z⟩, ⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩ := hw
  rw [hH] at hs
  fin_cases k <;> fin_cases f <;> simp [rot, rot1, InStrip] at * <;> omega

open Tile.Section4.Round3.R5ServiceInstallLayout (incoming destination destination_incoming
  embed_destination)

/-- **Z2, in-cube zones**: zones of two different blocks with in-cube local boxes are
disjoint (`cellAt_inj`). -/
theorem zoneOf_disjoint_of_ne (n : ℕ) {b c : Macro} (hbc : b ≠ c) {B B' : Pt → Prop}
    (hB : ∀ w, B w → InCube (ReprR5.halfScale n) w)
    (hB' : ∀ w, B' w → InCube (ReprR5.halfScale n) w) :
    Disjoint (zoneOf n b B) (zoneOf n c B') := by
  rw [Set.disjoint_left]
  rintro p ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
  exact hbc (cellAt_inj n (hB w hw) (hB' w' hw') he).1

/-- **Z2, OUT in-block parts of different blocks are disjoint** (block index). -/
theorem outZone_disjoint_of_ne (n : ℕ) (tpl : R5ChainFootprint.ChainTemplates n) {b c : Macro}
    (hbc : b ≠ c) : Disjoint (outZone n tpl b) (outZone n tpl c) := by
  rw [Set.disjoint_left]
  rintro p ⟨-, hb⟩ ⟨-, hc⟩
  exact hbc (embed_injective (hb.symm.trans hc))

/-- An in-cube zone of `b` misses the in-block OUT zone of every other block. -/
theorem zoneOf_out_disjoint_of_ne (n : ℕ) (tpl : R5ChainFootprint.ChainTemplates n)
    {b c : Macro} (hbc : b ≠ c) {B : Pt → Prop} (hB : ∀ w, B w → InCube (ReprR5.halfScale n) w) :
    Disjoint (zoneOf n b B) (outZone n tpl c) := by
  rw [Set.disjoint_left]
  rintro p ⟨w, hw, rfl⟩ ⟨-, hc⟩
  rw [RetentionR5Commit.blockIndex_at n _ (hB w hw)] at hc
  exact hbc (embed_injective hc)

/-! ## 8. The one box contact among the concrete zones -/

/-- **The SELECT box of side `d` meets the Q6SER box turned by `d`** (box level): the centred
cell `rot (-18, -17h - 40, 0) d` is in both.  The SELECT row sits one 17-row pass above the
Q6SER row of the lane turned by `d` (`SelBox0`'s `y`-origin `-a + 18 = gY + 16 + 1`, columns
aligned at `x = -32L - 17 + 32j`). -/
theorem sel_q6_meet (n : ℕ) (b : Macro) (d : Fin 4) :
    cellAt n b (rot (-18, -(17 * hz n) - 40, 0) d) ∈ selZone n b d ∩ q6Zone n b d := by
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
  refine ⟨⟨_, ⟨_, ?_, rfl⟩, rfl⟩, ⟨_, ⟨_, ?_, rfl⟩, rfl⟩⟩ <;>
    simp only [SelBox0, Q6Box0] <;> omega

/-! ## 9. Zones that no chain of any block reaches -/

/-- The SELECT row box with the slot rows `y ≥ -1` (`SelSlotsLow`): `y ≥ -a + 17`. -/
def SelBoxD0 (n : ℕ) (v : Pt) : Prop := SelBox0 n v ∧ -(17 * hz n + 57) + 17 ≤ v.2.1

/-- **The deep SELECT zone** of `b` on side `d`. -/
def selZoneD (n : ℕ) (b : Macro) (d : Fin 4) : Set Cell := zoneOf n b (Turned (SelBoxD0 n) d)

section Selected2

open Tile.Section4.Round3.R5OutBtermLiftJ (P)
open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode)

/-- The C′/D′ cells of entry station `k` have `x ≤ 32k - 1`. -/
theorem cellsK_x (k : ℕ) : ∀ c ∈ cellsK k, c.1 ≤ 32 * (k : ℤ) - 1 := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    have := (head_geom.2.1 h hh).2.1
    obtain ⟨x, y, z⟩ := h
    simp [sh] at this ⊢
    omega
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, -, hj, c0, hc0, rfl⟩ := mem_persC hc
    have := (per_geom.2 c0 hc0).2.1
    obtain ⟨x, y, z⟩ := c0
    simp [sh] at this ⊢
    omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have := (tail_geom.2 t ht).1
    obtain ⟨x, y, z⟩ := t
    simp [sh] at this ⊢
    omega

end Selected2

/-! ## 11. The RET walk of a side against its own lane's Q6SER row (check (2)) -/


/-- **`CentreIsRace` holds for the native all-code data** (definitional). -/
theorem centreIsRace_nD (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ)) :
    CentreIsRace (R5NativeKeysClaims.nD code hcode hseed scalePred decoder) :=
  fun _ => rfl

/-! ## 12. The carried rows of the table (free schedule data), stated -/

section Carried

open Tile.Section4.Round3.Q6serRetFrame (qFrame)
open Tile.Section4.Round3.R5PayloadScale (r5C)
open Tile.Section4.Round3.R5ServiceInstallLayout (opp)

variable {SL : Type} [DecidableEq SL] {U : System 3 SL}

/-- **The static contact rows of a tail zone** (Z1/Z2 for the free tail), in the local frame:
in the cube; in no receiving strip but its own sender's; off every own-chain pass; tails of
different turns apart; off the SELECT boxes and Q6SER bands of the other turns; inside the
centre box only at the tip `tipPt k` (C1b: the intake's last placement is `tip b s`). -/
structure TailContacts (n : ℕ) (Z : Fin 4 → Pt → Prop) (tipPt : Fin 4 → Pt) : Prop where
  cube : ∀ k w, Z k w → InCube (ReprR5.halfScale n) w
  strip : ∀ k w f, Z k w → InStrip (ReprR5.halfScale n) f w → f = k
  own_chain : ∀ l ∈ chainLegs n, ∀ (side : Fin 4) (i : ℤ) (u : Pt), l.leg.lo ≤ i →
    i ≤ l.leg.hi → kindBox n l.kind u → ∀ k, ¬ Z k (rot (l.leg.place i u) side)
  tail_tail : ∀ k k', k ≠ k' → ∀ w, Z k w → ¬ Z k' w
  tail_sel : ∀ k d, k ≠ d → ∀ w, Z k w → ¬ Turned (SelBox0 n) d w
  tail_q6 : ∀ k k', k ≠ k' → ∀ w, Z k w → ¬ Turned (Q6Box0 n) k' w
  tail_centre : ∀ k w, Z k w → C7Box w → w = tipPt k

/-- **The static contact rows of a dispatch zone**: in the cube and in no receiving strip; off
the centre box, every SELECT box, every Q6SER band and every tail zone; meeting the own chains
only at the gate cells of the forks (`DispData.gateIn`, the designated launch contact). -/
structure DispatchContacts (n : ℕ) (Z : Pt → Prop) (tail : Fin 4 → Pt → Prop)
    (gate : Pt → Prop) : Prop where
  cube : ∀ w, Z w → InCube (ReprR5.halfScale n) w
  strip : ∀ w f, Z w → ¬ InStrip (ReprR5.halfScale n) f w
  centre : ∀ w, Z w → ¬ C7Box w
  sel : ∀ d w, Z w → ¬ Turned (SelBox0 n) d w
  q6 : ∀ k w, Z w → ¬ Turned (Q6Box0 n) k w
  tail : ∀ k w, Z w → ¬ tail k w
  out : ∀ l ∈ chainLegs n, ∀ (side : Fin 4) (i : ℤ) (u : Pt), l.leg.lo ≤ i →
    i ≤ l.leg.hi → kindBox n l.kind u → Z (rot (l.leg.place i u) side) →
      gate (rot (l.leg.place i u) side)

end Carried


/-! ## 13. The intake-tail zone: P5 rows and the RACE55 bridge (the lane's home quadrant) -/

/-- **The lane home** before the side turn: the half-open quadrant `x ≤ 0`, `y < 0` of the cube. -/
def QuadBox0 (n : ℕ) (v : Pt) : Prop :=
  v.1 ≤ 0 ∧ v.2.1 < 0 ∧ -ReprR5.halfScale n < v.1 ∧ -ReprR5.halfScale n < v.2.1 ∧
    -ReprR5.halfScale n ≤ v.2.2 ∧ v.2.2 < ReprR5.halfScale n

/-- **The intake-tail zone** of `b` for a lane turned by `k` (the intake of slot `s` is turned by
`opp s`). -/
def tailZone (n : ℕ) (b : Macro) (k : Fin 4) : Set Cell := zoneOf n b (Turned (QuadBox0 n) k)

theorem quad_inCube (n : ℕ) {k : Fin 4} {w : Pt} (h : Turned (QuadBox0 n) k w) :
    InCube (ReprR5.halfScale n) w := by
  obtain ⟨⟨x, y, z⟩, ⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩ := h
  fin_cases k <;> simp [InCube, rot, rot1] at * <;> omega

/-- **Tail zones of different turns are disjoint** (the four quadrants). -/
theorem tail_tail_disjoint (n : ℕ) (b : Macro) {k k' : Fin 4} (hk : k ≠ k') :
    Disjoint (tailZone n b k) (tailZone n b k') := by
  rw [Set.disjoint_left]
  rintro p ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
  obtain ⟨-, rfl⟩ := cellAt_inj n (quad_inCube n hw) (quad_inCube n hw') he
  obtain ⟨⟨x, y, z⟩, ⟨h1, h2, -⟩, he1⟩ := hw'
  obtain ⟨⟨x', y', z'⟩, ⟨g1, g2, -⟩, rfl⟩ := hw
  fin_cases k <;> fin_cases k' <;> simp [rot, rot1] at * <;> omega

/-- A tail-zone offset turned by `k` lies in no receiving strip but strip `k`. -/
theorem quad_strip_face (n : ℕ) {k f : Fin 4} {w : Pt} (hw : Turned (QuadBox0 n) k w)
    (hs : InStrip (ReprR5.halfScale n) f w) : f = k := by
  have hH := RetentionR5Commit.half_ge n
  obtain ⟨⟨x, y, z⟩, ⟨h1, h2, -⟩, rfl⟩ := hw
  fin_cases k <;> fin_cases f <;> simp [rot, rot1, InStrip] at * <;> omega

section TailCells

open Tile.Section4.Round3.R5IntakeTailConcrete (apexOff apexCell)
open Tile.Section4.Round3.R5ServiceInstallLayout (incoming opp)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode)

/-- **The bridge cell `k` is the turned centred cell `(apexOff k, -14)`** (any `C, M` with
`C + 2 = L`, `m = h`). -/
theorem apexCell_local {C M m : ℕ} (hC : (C : ℤ) + 2 = Lz D.n) (hm : (m : ℤ) = hz D.n)
    (b : Macro) (s : Side) (k : Fin 55) :
    apexCell D C M m b s k = cellAt D.n b (rot (apexOff k 0, apexOff k 1, -14) (opp s)) := by
  unfold apexCell
  change R5LaneR5.laneCell D.n (incoming b s) _ = _
  unfold R5LaneR5.laneCell R5LaneR5.lanePt
  rw [(R5ServiceInstallLayout.destination_incoming b s).1, ← R5ServiceInstallLayout.rot_eq_rotSide]
  congr 2
  simp only [Position.translate, Q6serRetFrame.retBase, R5RetNativeJ.claimPos,
    PassDriverReturn.addCell, PassDriverReturn.aAnchor, PassDriverReturn.claimCell,
    PassDriverReturnGenerated.claimEntry, PassDriverReturnGenerated.Entry.cell,
    PassDriverReturnGenerated.cellPos, PassDriverReturnGenerated.pos,
    R5ServiceInstallLayout.gX, R5ServiceInstallLayout.gY, Pi.add_apply,
    Tile.Checker.TreeStock.pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hC' : (C : ℤ) = Lz D.n - 2 := by omega
  have hz2 : apexOff k 2 = 0 := by unfold apexOff; split_ifs <;> rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hz2] <;> push_cast <;> omega

/-- `apexOff` stays in `x ∈ [-18, 0]`, `y ∈ [-37, -1]`. -/
theorem apexOff_bounds (k : Fin 55) :
    -18 ≤ apexOff k 0 ∧ apexOff k 0 ≤ 0 ∧ -37 ≤ apexOff k 1 ∧ apexOff k 1 ≤ -1 := by
  obtain ⟨k, hk⟩ := k
  unfold apexOff
  by_cases h : k ≤ 18 <;> simp [h] <;> omega

/-- **Every bridge cell of the intake of `(b, s)` is in the tail zone turned by `opp s`.** -/
theorem apexCell_mem_tailZone {C M m : ℕ} (hC : (C : ℤ) + 2 = Lz D.n) (hm : (m : ℤ) = hz D.n)
    (b : Macro) (s : Side) (k : Fin 55) :
    apexCell D C M m b s k ∈ tailZone D.n b (opp s) := by
  rw [apexCell_local D hC hm]
  refine ⟨_, ⟨_, ?_, rfl⟩, rfl⟩
  obtain ⟨a1, a2, a3, a4⟩ := apexOff_bounds k
  obtain ⟨hH, hR14, hRh, -⟩ := params D.n
  refine ⟨a2, by simpa using (show apexOff k 1 < 0 by omega), ?_⟩
  rw [hH]
  simp only [InCube]
  omega

end TailCells

/-- **Carried containment (P5 part of the tail)**: every P5 schedule cell of the intake of
`(b, s)` is in the tail zone turned by `opp s`.  Its `x`-half (`X = gX + q₀ + 1 ≤ -16`) follows
from `ProbeScheduleIdx.schedCell_bounds` (`q₀ ≤ 32 (C + 2) + 1`); the `y`-half (`Y < 0`, i.e.
chain `y < 17h + 56`) has no Lean bound yet. -/
def P5InTail {code : CanonicalTargetCode 2} {hcode : code.Valid}
    (D : R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode)
    (fP : Tile.Section4.Round3.P5LawU.PTile → Tile.ATAM.R5Service.Tile3 String) (C M : ℕ) : Prop :=
  ∀ ds b s, ∀ pl ∈ R5IntakeTailConcrete.tailP5 D fP C M ds b s,
    pl.position ∈ tailZone D.n b (R5ServiceInstallLayout.opp s)

/-! ## 14. The dispatch zone -/

/-- **The dispatch zone** of `b` with local box `Z` (`DispatchZoned`, `DispatchContacts`). -/
def dispZone (n : ℕ) (b : Macro) (Z : Pt → Prop) : Set Cell := zoneOf n b Z

/-- **The dispatch zone misses the centre zone** under the static row `DispatchContacts.centre`
(and every in-cube zone of every other block, `zoneOf_disjoint_of_ne`). -/
theorem disp_centre_disjoint (n : ℕ) (b : Macro) {Z : Pt → Prop}
    (hcube : ∀ w, Z w → InCube (ReprR5.halfScale n) w) (hc : ∀ w, Z w → ¬ C7Box w) :
    Disjoint (dispZone n b Z) (centreZone n b) := by
  rw [Set.disjoint_left]
  rintro p ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
  obtain ⟨-, rfl⟩ := cellAt_inj n (hcube w hw) (c7_inCube n hw') he
  exact hc w hw hw'

#print axioms centreIsRace_nD
#print axioms centre_sel_disjoint
#print axioms centre_q6_disjoint
#print axioms sel_sel_disjoint
#print axioms q6_q6_disjoint
#print axioms sel_q6_disjoint
#print axioms sel_q6_meet
#print axioms zoneOf_disjoint_of_ne
#print axioms zoneOf_out_disjoint_of_ne
#print axioms tail_tail_disjoint
#print axioms apexCell_mem_tailZone
#print axioms disp_centre_disjoint

end Tile.Section4.Round3.R5ZoneTable
