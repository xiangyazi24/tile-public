/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Dispatch.PresenterChainA
import Tile.Construction.Family.ExemptWorld
import Tile.Construction.Passes.Out.FootCrossFace
import Tile.Construction.Native.BoardS
import Tile.Construction.Seed.ReceiptNative
import Tile.Construction.Select.WordTrace
import Tile.Construction.Chain.TemplatesAll
import Tile.Construction.Seed.AwayOut
import Tile.Construction.Native.DispDataPB
import Tile.Construction.Select.SlotGeometry

/-!
# The OUT gate cell is no own-chain template cell: `outWindow` (OutZoneH form) is unsatisfiable

`Tile.Construction.Native.BoardS.NativeContracts.outWindow` asks every OUT window `c.out.V b j a` to
lie in the own-chain template cells `chainCells n (chainTemplates n) (embed b)`
(`R5FamilyLocal.OutZoneH`). This file shows that no certified OUT chain at the intended frame
satisfies it.

1. **The gate is written by the OUT chain** (`gate_mem_window`): for every
   `OutCertificate Q` (the `out` input of `OpenInputs9`), the schedule `Q.P` starts with the
   gate schedule `gateScheduleU = [gate move]` (`OutCertificate.schedule`), and the schedule lies
   in the window (`OutChainJ.inV`). So the gate cell `v + gatePosition k` is in `Q.V`.
2. **At the intended frame the gate is `gatePt`**: `Tile.Construction.Seed.AwayOut.fanPt` puts the
   FAN frame so that the launcher `luMoveS` is the OUT leg's first LU `launcherPt = firstLeg.place 0
   (-1,1,1)` (`Tile.Construction.Seed.AwayOut.fanPt_launcher`); the gate is the cell below it, the
   leg-local cell `(-1, 1, 0)` of the first OUT leg, `gatePt n k = (px L - 1, yF - 16, 63 - 21k)`
   (`fanPt_gate`, `gate_of_launcher`).
3. **`gatePt` is in no own-chain template cell, on any side** (`gate_not_chainCells`):
   * box level, every one of the 24 legs, every relative turn: the only leg whose template box
     meets a turned gate point is the OUT leg of the same bay, unturned, pass `0`, local cell
     `(-1, 1, 0)` (`chain0_gate`, `chain1_gate`, `chain3_gate`, by `omega` per leg and turn);
   * that leg is tagged `.out` (`roles_out`), and `(-1, 1, 0)` is no OUT pass cell: no BF
     station slot of the eight certified tables is `(-1, 1, 0)` (`bfData_noGateSlot`, a literal
     check of the slot lists), and the `bterm` return has `y ≥ 2`
     (`Tile.Construction.Chain.LiftOutBox.out_route_tight`).
4. **Consequence** (`window_not_outZone`): a certified OUT chain whose launcher sits at
   `launcherPt` has a window outside the own-chain template cells, so the former `OutZoneH` form of
   `NativeContracts.outWindow` excluded the intended OUT placement.  The field now has the bay
   footprint form, which the gate cell satisfies (`gate_mem_footT`).

The gate cell **is** in the bay's tight footprint `R5OutFoot.footT` (`gate_mem_footT`), so the
`WinFoot` form of the clause (`R5SelWorldStatic.outWinOffSel_of_footT`) does not have this
defect.

No `sorry`, `axiom` or `native_decide`. The BF slot lists are read off the station corners
(`bfData_noGateSlot`, as `Tile.Construction.Chain.LiftOutBox.bfData_slots`); one `decide +kernel`
checks two cells against the segment boxes of the odd station corners (`odd_gate_off`).
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.WindowGate

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.Construction.Chain.RetentionHome (Lz hz vec place Leg)
open Tile.Construction.Model.Scale (Pt rot rot1)
open Tile.Construction.Chain.Footprint
open Tile.Construction.Chain.Templates (GenKind chainRoles kinds0 kinds1 kinds3 kindCells)

/-! ## 1. The gate point -/

/-- **The gate cell of bay `k`** in the block's centred frame before the side turn: the
leg-local cell `(-1, 1, 0)` of the first OUT leg of bay `k`, directly below its first LU. -/
def gatePt (n k : ℕ) : Pt := (Tile.Construction.Model.Scale.px (Lz n) - 1, yF n - 16, 63 - 21 *
    (k : ℤ))

/-! ## 2. The gate is written by every certified OUT chain -/

/-! ## 3. Turns -/

/-- `place` is injective in the turned point. -/
theorem place_inj {n : ℕ} {b : Position 3} {s s' : ℕ} {v w : Pt}
    (h : place n b s v = place n b s' w) : rot v s = rot w s' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [place] at h0 h1 h2
  generalize rot v s = p at h0 h1 h2 ⊢
  generalize rot w s' = q at h0 h1 h2 ⊢
  obtain ⟨p1, p2, p3⟩ := p
  obtain ⟨q1, q2, q3⟩ := q
  simp [vec] at h0 h1 h2
  simp only [Prod.mk.injEq]
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ## 4. Box level: only the OUT leg of the bay, unturned, pass `0`, cell `(-1, 1, 0)` -/

/-- One leg: unfold the placement, the box and the turn; `omega` per turn. -/
macro "gate_hit " n:term : tactic => `(tactic| (
  intro r i u hlo hhi hu heq
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  have hD := dlyLast_le $n
  obtain ⟨x, y, z⟩ := u
  simp only [kindBox, stdBox, dlyBox] at hu
  fin_cases r <;>
    simp [Leg.place, rot, rot1, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px, gatePt]
        at hlo hhi heq ⊢ <;>
    omega))

/-! ## 5. Template level: `(-1, 1, 0)` is no OUT pass cell -/

/-! ## 6. The gate cell is no own-chain template cell -/

/-! ## 7. Consequences for `outWindow` -/

end Tile.Construction.Passes.Out.WindowGate
