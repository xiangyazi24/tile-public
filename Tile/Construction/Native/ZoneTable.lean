/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.TemplatesAll
public import Tile.Construction.Seed.MacroSeedCensus
public import Tile.Construction.Seed.MacroSeedLane
public import Tile.Construction.Return.CdNativeJ
public import Tile.Construction.Family.FamNativeSelected2Even
public import Tile.Construction.Native.WritersFull
public import Tile.Construction.Intake.TailConcrete
import all Tile.Construction.Return.Generated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData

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
  of chains 0, 1, 3, all four sides, `Tile.Construction.Chain.Footprint.chainLegs`), any
  `ChainTemplates`.
* `selZone n b d`: `SelBox0` turned by `d`, the unwound `Tile.Construction.Select.Fits.fits_cell`
  box (`x ∈ [-32L-77, 11]`, `y ∈ [-a-42, -a+138]`, `z ∈ [-60, 60]`, `a = 17h + 57`);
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
`out_sel_disjoint`, `out_q6_disjoint` (per leg: `chainLegs_zone`, `omega` on the
`Tile.Construction.Model.Scale` closed forms, every `n`, all 16 side/turn pairs),
`sel_sel_disjoint`, `q6_q6_disjoint`, `sel_q6_disjoint` (`d ≠ k`).  **The one box contact**:
`sel_q6_meet`, the SELECT box of side `d` meets the Q6SER band turned by `d` (the SELECT row is the
pass 17 rows above the Q6SER row of that lane, columns aligned).  It is not on the designated list
of §2; it is the contact of the selected job with its own backing lane, which has retired before the
claim.  At template level the two rows share the chain-frame cells `cp i (-1, 16..19, 2)`, `cp i (2,
17, 0)`, `cp i (2, 19, 0)`, `cp i (5, 18..20, 3)` of a column `i` (off-line union over the 8 SELECT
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

## The selected window of `Tile.Construction.Family.FamNativeSelected2` (§10, §11)

* `centre_not_mem_V2`: **the centre is not in `V2 = cells (retNativeS ++ cdFullJ) ∪ VJ`**
  (under `CentreIsRace` only): RET's frame hits the centre only at the claim position, a
  blocker distinct from every walk cell (`Tile.Construction.Return.WinnerReturnForced.nodup_all`);
  every C′/D′ cell has RET-frame `x ≤ -1 < 32n + 49` (`cellsK_x`); the SELECT row and its exit lie
  in `selZone`.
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
  `Tile.Construction.Probe.ScheduleIdx.schedCell_bounds`; no Lean `y`-bound of the complete P5
  schedule exists). The tail zone is **not** separated from the own chains (`z` is free in it; the
  P5 chain pieces have no `z`-bound) — that row stays in `TailContacts.own_chain`.
* `dispZone n b Z` (`Z` carried, `DispatchZoned`/`DispatchContacts`): `disp_chain_own` (no
  foreign chain reaches it), `disp_centre_disjoint`.

## Carried (named, §9, §12)

`SelSlotsLow` (table fact, off-line `y ∈ [-1, 20]`); `IntakeTailZoned` + `TailContacts`
(the PROBE/bridge tail is free `IntakeLaw.tail`; includes the tip identification C1b);
`DispatchZoned` + `DispatchContacts` (`DispData.u, V, Vg` are free); `TailOffRetWalk` (no tail
writes a RET-walk cell; needed by `RetIdle`).

No `sorry`, `axiom` or `native_decide`; no `decide` over a stock or generated table (the
`decide`s inherited from `Tile.Construction.Select.Fits.slotBox_all`,
`Tile.Construction.Native.RegionShallow.qGeoBoxOK_true`,
`Tile.Construction.Return.CdNativeJ.head_geom`/`per_geom`/`tail_geom`,
`Tile.Construction.Return.WinnerReturnForced.nodup_all` are upstream).
-/

open Tile.Construction.Return.CdNativeJ (cdFullJ cellsK cdOff cdFull_cell mem_persC head_geom
    per_geom tail_geom sh)
set_option autoImplicit false

namespace Tile.Construction.Native.ZoneTable

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Edge Cell)
open Tile.Construction.Chain.RetentionCommit (InCube at_)
open Tile.Construction.Chain.RetentionHome (Lz hz vec place Leg)
open Tile.Construction.Model.Scale (Pt rot rot1)
open Tile.Construction.Chain.Footprint (chainLegs ChainLeg kindBox stdBox dlyBox)
open Tile.Construction.Race (Race55Source.zp Race55Source.zm)

/-! ## 0. Cells of a block in its centred frame -/

/-! ## 1. The centre's seven cells -/

section Centre

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

/-- The static fact that `D`'s decoder centre is R5's race centre
`Tile.Construction.Model.Repr.centerOff` (true by `rfl` for the native all-code data,
`Tile.Construction.Native.SeedFields`). -/
def CentreIsRace : Prop :=
  ∀ i, ((D.center i : Fin D.scale) : ℕ) = ((Tile.Construction.Model.Repr.centerOff D.n i : Fin _) :
      ℕ)

end Centre

/-! ## 2. The local boxes of the concrete zones (centred frame, before the side turn) -/

/-- The centre's seven cells, boxed: `|x|, |y| ≤ 1`, `z ∈ [-15, -13]`. -/
def C7Box (w : Pt) : Prop :=
  -1 ≤ w.1 ∧ w.1 ≤ 1 ∧ -1 ≤ w.2.1 ∧ w.2.1 ≤ 1 ∧ -15 ≤ w.2.2 ∧ w.2.2 ≤ -13

/-- **The SELECT row box** of side `0` (`Tile.Construction.Select.Fits.fits_cell` unwound): the
selected row's origin `(-(32L + 17) + 32(len - 1), -a + 18, 0)` plus a station offset `(-32m,
0, 0)`, `m < len ≤ L`, plus a slot cell of `Tile.Construction.Select.Fits.InBox`; `a = 17h + 57`. -/
def SelBox0 (n : ℕ) (v : Pt) : Prop :=
  -32 * Lz n - 77 ≤ v.1 ∧ v.1 ≤ 11 ∧ -(17 * hz n + 57) - 42 ≤ v.2.1 ∧
    v.2.1 ≤ -(17 * hz n + 57) + 138 ∧ -60 ≤ v.2.2 ∧ v.2.2 ≤ 60

/-- **The Q6SER band** of a lane, in the receiver's frame before the side turn:
`laneCell`'s offset `(gX + x + 1, gY + y - 1, z)` of a column `j < L` cell `cp j q`,
`q` in the odd Q6SER geometry box `x ∈ [-98, 31]`, `y ∈ [-1, 25]`, `z ∈ [-18, 7]`
(`Tile.Construction.Native.RegionShallow.qGeoBoxOK`). -/
def Q6Box0 (n : ℕ) (v : Pt) : Prop :=
  -32 * Lz n - 115 ≤ v.1 ∧ v.1 ≤ -18 ∧ -(17 * hz n) - 57 ≤ v.2.1 ∧ v.2.1 ≤ -(17 * hz n) - 31 ∧
    -18 ≤ v.2.2 ∧ v.2.2 ≤ 7

/-- A box turned to side `d`. -/
def Turned (B : Pt → Prop) (d : Fin 4) (w : Pt) : Prop := ∃ v, B v ∧ w = rot v d

/-! ## 3. Own chains (OUT): every in-block cell avoids the centre, SELECT and Q6SER boxes -/

open Tile.Construction.Chain.Footprint (params dlyLast_le yF T1 T31 T32 T33 chain0 chain1 chain3)

macro "zone_ok " n:term : tactic => `(tactic| (
  intro side i u hlo hhi hu
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  have hD := dlyLast_le $n
  obtain ⟨x, y, z⟩ := u
  simp only [kindBox, stdBox, dlyBox] at hu
  refine ⟨?_, ?_, ?_⟩
  · fin_cases side <;>
      simp [Leg.place, rot, rot1, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
          at hlo hhi ⊢ <;> omega
  · intro d v hv
    obtain ⟨v1, v2, v3⟩ := v
    simp only [SelBox0] at hv
    intro heq
    fin_cases side <;> fin_cases d <;>
      simp [Leg.place, rot, rot1, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
          at hlo hhi heq <;> omega
  · intro d v hv
    obtain ⟨v1, v2, v3⟩ := v
    simp only [Q6Box0] at hv
    intro heq
    fin_cases side <;> fin_cases d <;>
      simp [Leg.place, rot, rot1, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
          at hlo hhi heq <;> omega))

open Tile.Construction.Model.ServiceInstallLayout (embed_injective)

/-! ## 5. Z1: the concrete zones of one block -/

/-! ## 6. The concrete schedules lie in their zones -/

/-! ## 7. Z2: across blocks -/

open Tile.Construction.Chain.RetentionCommit (InStrip recv dirOf)

macro "strip_ok " n:term : tactic => `(tactic| (
  intro side i u hlo hhi hu hout
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  have hc := Tile.Construction.Chain.RetentionHome.scale_eq $n
  have hD := dlyLast_le $n
  obtain ⟨x, y, z⟩ := u
  simp only [kindBox, stdBox, dlyBox] at hu
  rw [hH] at hout
  fin_cases side <;>
    simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF,
      Tile.Construction.Model.Scale.px] at hlo hhi hout <;>
    first
    | exact ⟨0, by rw [hH, hc]; simp [InStrip, recv, dirOf, Leg.place, rot, rot1, T1, T31, T32, T33,
                    yF, Tile.Construction.Model.Scale.px]; omega⟩
    | exact ⟨1, by rw [hH, hc]; simp [InStrip, recv, dirOf, Leg.place, rot, rot1, T1, T31, T32, T33,
                    yF, Tile.Construction.Model.Scale.px]; omega⟩
    | exact ⟨2, by rw [hH, hc]; simp [InStrip, recv, dirOf, Leg.place, rot, rot1, T1, T31, T32, T33,
                    yF, Tile.Construction.Model.Scale.px]; omega⟩
    | exact ⟨3, by rw [hH, hc]; simp [InStrip, recv, dirOf, Leg.place, rot, rot1, T1, T31, T32, T33,
                    yF, Tile.Construction.Model.Scale.px]; omega⟩))

open Tile.Construction.Model.ServiceInstallLayout (incoming destination destination_incoming
  embed_destination)

/-! ## 8. The one box contact among the concrete zones -/

/-! ## 9. Zones that no chain of any block reaches -/

section Selected2

open Tile.Construction.Passes.Out.BtermLiftJ (P)
open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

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
    CentreIsRace (Tile.Construction.Native.KeysClaims.nD code hcode hseed scalePred decoder) :=
  fun _ => rfl

/-! ## 12. The carried rows of the table (free schedule data), stated -/

section Carried

open Tile.Construction.Prefix.ReaderRetFrame (qFrame)
open Tile.Construction.Model.PayloadScale (r5C)
open Tile.Construction.Model.ServiceInstallLayout (opp)

variable {SL : Type} [DecidableEq SL] {U : System 3 SL}

/-- **The static contact rows of a tail zone** (Z1/Z2 for the free tail), in the local frame:
in the cube; in no receiving strip but its own sender's; off every own-chain pass; tails of
different turns apart; off the SELECT boxes and Q6SER bands of the other turns; inside the
centre box only at the tip `tipPt k` (C1b: the intake's last placement is `tip b s`). -/
structure TailContacts (n : ℕ) (Z : Fin 4 → Pt → Prop) (tipPt : Fin 4 → Pt) : Prop where
  cube : ∀ k w, Z k w → InCube (Tile.Construction.Model.Repr.halfScale n) w
  strip : ∀ k w f, Z k w → InStrip (Tile.Construction.Model.Repr.halfScale n) f w → f = k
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
  cube : ∀ w, Z w → InCube (Tile.Construction.Model.Repr.halfScale n) w
  strip : ∀ w f, Z w → ¬ InStrip (Tile.Construction.Model.Repr.halfScale n) f w
  centre : ∀ w, Z w → ¬ C7Box w
  sel : ∀ d w, Z w → ¬ Turned (SelBox0 n) d w
  q6 : ∀ k w, Z w → ¬ Turned (Q6Box0 n) k w
  tail : ∀ k w, Z w → ¬ tail k w
  out : ∀ l ∈ chainLegs n, ∀ (side : Fin 4) (i : ℤ) (u : Pt), l.leg.lo ≤ i →
    i ≤ l.leg.hi → kindBox n l.kind u → Z (rot (l.leg.place i u) side) →
      gate (rot (l.leg.place i u) side)

end Carried


/-! ## 13. The intake-tail zone: P5 rows and the RACE55 bridge (the lane's home quadrant) -/

section TailCells

open Tile.Construction.Intake.TailConcrete (apexOff apexCell)
open Tile.Construction.Model.ServiceInstallLayout (incoming opp)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

/-- `apexOff` stays in `x ∈ [-18, 0]`, `y ∈ [-37, -1]`. -/
theorem apexOff_bounds (k : Fin 55) :
    -18 ≤ apexOff k 0 ∧ apexOff k 0 ≤ 0 ∧ -37 ≤ apexOff k 1 ∧ apexOff k 1 ≤ -1 := by
  obtain ⟨k, hk⟩ := k
  unfold apexOff
  by_cases h : k ≤ 18 <;> simp [h] <;> omega

end TailCells

/-! ## 14. The dispatch zone -/

#print axioms centreIsRace_nD

end Tile.Construction.Native.ZoneTable
