/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5DispatchPresenterChainA
import Tile.Section4.Round3.R5ExemptWorld
import Tile.Section4.Round3.R5FootCrossFace
import Tile.Section4.Round3.R5NativeBoardS
import Tile.Section4.Round3.R5SeedReceiptNative
import Tile.Section4.Round3.R5SelectWordTrace
import Tile.Section4.Round3.R5ChainTemplatesAll
import Tile.Section4.Round3.R5SeedAwayOut
import Tile.Section4.Round3.R5NativeDispDataPB

/-!
# The OUT gate cell is no own-chain template cell: `outWindow` (OutZoneH form) is unsatisfiable

`R5NativeBoardS.NativeContracts.outWindow` asks every OUT window `c.out.V b j a` to lie in the
own-chain template cells `chainCells n (chainTemplates n) (embed b)` (`R5FamilyLocal.OutZoneH`).
This file shows that no certified OUT chain at the intended frame satisfies it.

1. **The gate is written by the OUT chain** (`gate_mem_window`): for every
   `OutCertificate Q` (the `out` input of `OpenInputs9`), the schedule `Q.P` starts with the
   gate schedule `gateScheduleU = [gate move]` (`OutCertificate.schedule`), and the schedule lies
   in the window (`OutChainJ.inV`). So the gate cell `v + gatePosition k` is in `Q.V`.
2. **At the intended frame the gate is `gatePt`**: `R5SeedAwayOut.fanPt` puts the FAN frame so
   that the launcher `luMoveS` is the OUT leg's first LU `launcherPt = firstLeg.place 0 (-1,1,1)`
   (`R5SeedAwayOut.fanPt_launcher`); the gate is the cell below it, the leg-local cell
   `(-1, 1, 0)` of the first OUT leg, `gatePt n k = (px L - 1, yF - 16, 63 - 21k)`
   (`fanPt_gate`, `gate_of_launcher`).
3. **`gatePt` is in no own-chain template cell, on any side** (`gate_not_chainCells`):
   * box level, every one of the 24 legs, every relative turn: the only leg whose template box
     meets a turned gate point is the OUT leg of the same bay, unturned, pass `0`, local cell
     `(-1, 1, 0)` (`chain0_gate`, `chain1_gate`, `chain3_gate`, by `omega` per leg and turn);
   * that leg is tagged `.out` (`roles_out`), and `(-1, 1, 0)` is no OUT pass cell: no BF
     station slot of the eight certified tables is `(-1, 1, 0)` (`bfData_noGateSlot`, a literal
     check of the slot lists), and the `bterm` return has `y ≥ 2`
     (`R5ChainLiftOutBox.out_route_tight`).
4. **Consequence** (`window_not_outZone`): a certified OUT chain whose launcher sits at
   `launcherPt` has a window outside the own-chain template cells, so the former `OutZoneH` form of
   `NativeContracts.outWindow` excluded the intended OUT placement.  The field now has the bay
   footprint form, which the gate cell satisfies (`gate_mem_footT`).

The gate cell **is** in the bay's tight footprint `R5OutFoot.footT` (`gate_mem_footT`), so the
`WinFoot` form of the clause (`R5SelWorldStatic.outWinOffSel_of_footT`) does not have this
defect.

No `sorry`, `axiom` or `native_decide`. One `decide +kernel` is a literal check of the BF slot
lists (`bfData_noGateSlot`, the same lists as `R5ChainLiftOutBox.bfData_slots`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5OutWindowGate

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.Section4.Round3.RetentionR5Home (Lz hz vec place Leg)
open Tile.Section4.Round3.ScaleR5 (Pt rot rot1)
open Tile.Section4.Round3.R5ChainFootprint
open Tile.Section4.Round3.R5ChainTemplatesGen (GenKind chainRoles kinds0 kinds1 kinds3 kindCells)

/-! ## 1. The gate point -/

/-- **The gate cell of bay `k`** in the block's centred frame before the side turn: the
leg-local cell `(-1, 1, 0)` of the first OUT leg of bay `k`, directly below its first LU. -/
def gatePt (n k : ℕ) : Pt := (ScaleR5.px (Lz n) - 1, yF n - 16, 63 - 21 * (k : ℤ))

/-- The FAN frame of `R5SeedAwayOut` puts the structural gate at `gatePt`. -/
theorem fanPt_gate (n : ℕ) (k : Tile.Section4.U4.FanStructuralCore.Bay) :
    R5SeedAwayOut.fanPt n (Tile.Section4.U4.FanStructuralHeadForkSteps.gatePosition k) =
      gatePt n k.val := by
  simp only [R5SeedAwayOut.fanPt, Tile.Section4.U4.FanStructuralHeadForkSteps.gatePosition_eq,
    gatePt]
  ext <;> simp [Tile.Checker.TreeStock.pos] <;> ring

/-- A `z`-shift commutes with the side turns. -/
theorem rot_zshift (p : Pt) (c : ℤ) (s : ℕ) :
    rot (p.1, p.2.1, p.2.2 + c) s = ((rot p s).1, (rot p s).2.1, (rot p s).2.2 + c) := by
  unfold rot
  generalize s % 4 = m
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl

/-! ## 2. The gate is written by every certified OUT chain -/

/-! ## 3. Turns -/

theorem iter_mod (m : ℕ) (p : Pt) : rot1^[m] p = rot1^[m % 4] p := by
  have h4 : ∀ q : Pt, rot1^[4] q = q := by
    rintro ⟨x, y, z⟩
    simp [rot1]
  conv_lhs => rw [← Nat.mod_add_div m 4]
  rw [Function.iterate_add_apply]
  congr 1
  generalize m / 4 = q
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, h4, ih]

theorem rot_rot (p : Pt) (a c : ℕ) : rot (rot p a) c = rot p (a + c) := by
  unfold rot
  rw [← Function.iterate_add_apply, iter_mod, show (c % 4 + a % 4) % 4 = (a + c) % 4 by omega]

theorem rot_of_mod {p : Pt} {m : ℕ} (h : m % 4 = 0) : rot p m = p := by
  unfold rot
  rw [h]
  rfl

/-- Equal turned points differ by a turn. -/
theorem rot_cancel {g w : Pt} {s s' : ℕ} (h : rot g s = rot w s') :
    ∃ r : Fin 4, w = rot g r := by
  have h2 := congrArg (fun q => rot q (4 - s' % 4)) h
  simp only [rot_rot] at h2
  rw [rot_of_mod (show (s' + (4 - s' % 4)) % 4 = 0 by omega)] at h2
  refine ⟨⟨(s + (4 - s' % 4)) % 4, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
  rw [← h2]
  unfold rot
  simp only [Nat.mod_mod]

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

/-- **The gate-hit property of a leg**: a pass cell of the leg in its template box that equals
a turned gate point is the leg-local cell `(-1, 1, 0)` of pass `0`, unturned, and the leg is an
OUT leg (`y = yF - 17`). -/
def GateHit (n k : ℕ) (l : ChainLeg) : Prop :=
  ∀ (r : Fin 4) (i : ℤ) (u : Pt), l.leg.lo ≤ i → i ≤ l.leg.hi → kindBox n l.kind u →
    l.leg.place i u = rot (gatePt n k) r →
    r = 0 ∧ i = 0 ∧ u.1 = -1 ∧ u.2.1 = 1 ∧ u.2.2 = 0 ∧ l.leg.y = yF n - 17

/-- One leg: unfold the placement, the box and the turn; `omega` per turn. -/
macro "gate_hit " n:term : tactic => `(tactic| (
  intro r i u hlo hhi hu heq
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  have hD := dlyLast_le $n
  obtain ⟨x, y, z⟩ := u
  simp only [kindBox, stdBox, dlyBox] at hu
  fin_cases r <;>
    simp [Leg.place, rot, rot1, T1, T31, T32, T33, yF, ScaleR5.px, gatePt] at hlo hhi heq ⊢ <;>
    omega))

theorem gate_c0_0 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨ScaleR5.px (Lz n), yF n - 17, 63, 0, (0, 0, 0), 0, 0, 0⟩, .std⟩ := by
  gate_hit n

theorem gate_c0_1 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨ScaleR5.px (Lz n), yF n, 63, 0, (0, 0, 0), 7, 0, 2⟩, .std⟩ := by
  gate_hit n

theorem gate_c0_2 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨ScaleR5.px (Lz n), yF n + 51, 84, 0, (0, 0, 0), 0, 0, 2 * hz n + 1 - Rz n⟩, .std⟩ := by
  gate_hit n

theorem gate_c0_3 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨ScaleR5.px (Lz n), yF n + 51 + 17 * (2 * hz n + 2 - Rz n), 84, 0, (0, 0, 0), 0, 0, 2⟩, .std⟩ := by
  gate_hit n

theorem gate_c0_4 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨ScaleR5.px (Lz n), 17 * hz n + 80, 84, 0, (0, 0, 0), -7, 0, 11⟩, .std⟩ := by
  gate_hit n

/-- Chain 0: only the OUT leg can carry the gate cell. -/
theorem chain0_gate (n k : ℕ) (hk : k ≤ 2) : ∀ l ∈ chain0 n, GateHit n k l := by
  simp only [chain0, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨gate_c0_0 n k hk,
    gate_c0_1 n k hk,
    gate_c0_2 n k hk,
    gate_c0_3 n k hk,
    gate_c0_4 n k hk⟩

theorem gate_c1_0 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨ScaleR5.px (Lz n), yF n - 17, 42, 0, (0, 0, 0), 0, 0, 0⟩, .std⟩ := by
  gate_hit n

theorem gate_c1_1 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨ScaleR5.px (Lz n), yF n, 42, 0, (0, 0, 0), 7, 0, 2⟩, .std⟩ := by
  gate_hit n

theorem gate_c1_2 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨ScaleR5.px (Lz n), yF n + 51, 63, 0, (0, 0, 0), 0, 0, hz n - Rz n + 1⟩, .std⟩ := by
  gate_hit n

theorem gate_c1_3 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨ScaleR5.px (Lz n), 29, 63, 0, (0, 0, 0), 0, 0, dlyLast n⟩, .dly⟩ := by
  gate_hit n

theorem gate_c1_4 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨0, 0, 63, 1, T1 n, 0, 0, hz n + 4⟩, .std⟩ := by
  gate_hit n

theorem gate_c1_5 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨0, 17 * (hz n + 5), 63, 1, T1 n, 0, 0, 2⟩, .std⟩ := by
  gate_hit n

theorem gate_c1_6 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨0, 17 * hz n + 136, 63, 1, T1 n, -7, 0, 8⟩, .std⟩ := by
  gate_hit n

/-- Chain 1: only the OUT leg can carry the gate cell. -/
theorem chain1_gate (n k : ℕ) (hk : k ≤ 2) : ∀ l ∈ chain1 n, GateHit n k l := by
  simp only [chain1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨gate_c1_0 n k hk,
    gate_c1_1 n k hk,
    gate_c1_2 n k hk,
    gate_c1_3 n k hk,
    gate_c1_4 n k hk,
    gate_c1_5 n k hk,
    gate_c1_6 n k hk⟩

theorem gate_c3_0 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨ScaleR5.px (Lz n), yF n - 17, 21, 0, (0, 0, 0), 0, 0, 0⟩, .std⟩ := by
  gate_hit n

theorem gate_c3_1 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨ScaleR5.px (Lz n), yF n, 21, 0, (0, 0, 0), 7, 0, 2⟩, .std⟩ := by
  gate_hit n

theorem gate_c3_2 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨ScaleR5.px (Lz n), yF n + 51, 42, 0, (0, 0, 0), 0, 0, hz n - Rz n + 3⟩, .std⟩ := by
  gate_hit n

theorem gate_c3_3 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨ScaleR5.px (Lz n), 63, 42, 0, (0, 0, 0), 0, 0, dlyLast n⟩, .dly⟩ := by
  gate_hit n

theorem gate_c3_4 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨0, 0, 42, 1, T31 n, 0, 0, 3⟩, .std⟩ := by
  gate_hit n

theorem gate_c3_5 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨0, 68, 42, 1, T31 n, -7, 0, 2⟩, .std⟩ := by
  gate_hit n

theorem gate_c3_6 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨0, 119, 21, 1, T31 n, 0, 0, dlyLast n⟩, .dly⟩ := by
  gate_hit n

theorem gate_c3_7 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨0, 0, 21, 2, T32 n, 0, 0, 3⟩, .std⟩ := by
  gate_hit n

theorem gate_c3_8 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨0, 68, 21, 2, T32 n, 0, 0, dlyLast n⟩, .dly⟩ := by
  gate_hit n

theorem gate_c3_9 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨0, 0, 21, 3, T33 n, 0, 0, hz n + 15⟩, .std⟩ := by
  gate_hit n

theorem gate_c3_10 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨0, 17 * hz n + 272, 21, 3, T33 n, 0, 0, 2⟩, .std⟩ := by
  gate_hit n

theorem gate_c3_11 (n k : ℕ) (hk : k ≤ 2) :
    GateHit n k
      ⟨⟨0, 17 * hz n + 323, 21, 3, T33 n, -7, 0, 2⟩, .std⟩ := by
  gate_hit n

/-- Chain 3: only the OUT leg can carry the gate cell. -/
theorem chain3_gate (n k : ℕ) (hk : k ≤ 2) : ∀ l ∈ chain3 n, GateHit n k l := by
  simp only [chain3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨gate_c3_0 n k hk,
    gate_c3_1 n k hk,
    gate_c3_2 n k hk,
    gate_c3_3 n k hk,
    gate_c3_4 n k hk,
    gate_c3_5 n k hk,
    gate_c3_6 n k hk,
    gate_c3_7 n k hk,
    gate_c3_8 n k hk,
    gate_c3_9 n k hk,
    gate_c3_10 n k hk,
    gate_c3_11 n k hk⟩

/-- **Every own-chain leg has the gate-hit property.** -/
theorem chainLegs_gate (n k : ℕ) (hk : k ≤ 2) : ∀ l ∈ chainLegs n, GateHit n k l := by
  intro l hl
  simp only [chainLegs, List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · exact chain0_gate n k hk l hl
  · exact chain1_gate n k hk l hl
  · exact chain3_gate n k hk l hl

/-- **The legs at the OUT row `y = yF - 17` are tagged `.out`.** -/
theorem roles_out (n : ℕ) : ∀ p ∈ chainRoles n, p.1.leg.y = yF n - 17 → p.2 = .out := by
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
  intro p hp hy
  simp only [chainRoles, chain0, chain1, chain3, kinds0, kinds1, kinds3, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso; simp only [yF] at hy; omega)

/-! ## 5. Template level: `(-1, 1, 0)` is no OUT pass cell -/

section OutCells

open Tile.Section4.Round3.PassDriverSelect Tile.Section4.Round3.PassDriverChoice
open Tile.Section4.Round3.R5ChainLiftOutBox

/-- No station slot of a BF table is the cell `(-1, 1, 0)` (`Bool` form). -/
def noGateSlotB (D : Data) : Bool :=
  [false, true].all fun b => [false, true].all fun bp => (D.slots b bp).all fun x =>
    decide (¬ (x.1 0 = -1 ∧ x.1 1 = 1 ∧ x.1 2 = 0))

/-- **Literal check of the slot lists of the eight certified BF tables.** -/
theorem bfData_noGateSlot : bfData.all noGateSlotB = true := by
  decide +kernel

theorem noGateSlot_mem {D : Data} (hD : noGateSlotB D = true) (b bp : Bool) {x : Slot}
    (hx : x ∈ D.slots b bp) : ¬ (x.1 0 = -1 ∧ x.1 1 = 1 ∧ x.1 2 = 0) := by
  simp only [noGateSlotB, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at hD
  cases b <;> cases bp
  · exact hD.1.1 x hx
  · exact hD.1.2 x hx
  · exact hD.2.1 x hx
  · exact hD.2.2 x hx

/-- **`(-1, 1, 0)` is no OUT pass cell**: a station cell is a slot of the first-read station
(the others are `32` further east), and no slot is `(-1, 1, 0)`; the `bterm` return has
`y ≥ 2`. -/
theorem gate_not_outCells (n : ℕ) : ((-1, 1, 0) : Pt) ∉ R5ChainTemplatesAll.outCells n := by
  rintro ⟨T, hT, odd, w, hL, hc⟩
  obtain ⟨-, -, -, -, -, hL1⟩ := params n
  rcases List.mem_append.mp hc with hs | hr
  · obtain ⟨e, he, heq⟩ := List.mem_map.mp hs
    have hD := outTables_data T hT
    have hB : slotsBoxB T.base.data = true := by
      have := List.all_eq_true.mp bfData_slots _ hD
      simp only [Bool.and_eq_true] at this
      exact this.1
    have hN : noGateSlotB T.base.data = true := List.all_eq_true.mp bfData_noGateSlot _ hD
    obtain ⟨k, hk, b, bp, x, hx, hpos⟩ := passSchedule_slot T.base.data T.outS w e he
    have hbox := slotsBox_mem hB b bp hx
    have hng := noGateSlot_mem hN b bp hx
    have e0 := congrArg Prod.fst heq
    have e1 := congrArg (fun q : Pt => q.2.1) heq
    have e2 := congrArg (fun q : Pt => q.2.2) heq
    simp only [legLocal, hpos, tr_apply, Driver.origin_apply, driver_shift, shift_apply0,
      shift_apply1, shift_apply2] at e0 e1 e2
    apply hng
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · have hn : 1 ≤ w.length := by omega
    have := (out_route_tight odd w.length hn _ hr).2.2.1
    simp at this

end OutCells

/-! ## 6. The gate cell is no own-chain template cell -/

/-- **The gate cell of every bay, on every side, is no own-chain template cell of its block.** -/
theorem gate_not_chainCells (n : ℕ) (b : Position 3) (side k : ℕ) (hk : k ≤ 2) :
    place n b side (gatePt n k) ∉ chainCells n (R5ChainTemplatesAll.chainTemplates n) b := by
  rintro ⟨side', l, hl, i, hlo, hhi, u, hu, heq⟩
  obtain ⟨r, hr⟩ := rot_cancel (place_inj heq)
  have hbox := (R5ChainTemplatesAll.chainTemplates n).box l i u hu
  obtain ⟨-, hi0, hx, hy, hz, hly⟩ := chainLegs_gate n k hk l hl r i u hlo hhi hbox hr
  have hu2 : ∃ kd, (l, kd) ∈ chainRoles n ∧
      u ∈ kindCells n (R5ChainTemplatesAll.genBoxes n) kd i := hu
  obtain ⟨kd, hkd, hu'⟩ := hu2
  have hout : kd = .out := roles_out n (l, kd) hkd hly
  subst hout hi0
  have hu0 : u = ((-1 : ℤ), (1 : ℤ), (0 : ℤ)) := Prod.ext hx (Prod.ext hy hz)
  subst hu0
  exact gate_not_outCells n hu'

/-! ## 7. Consequences for `outWindow` -/

end Tile.Section4.Round3.R5OutWindowGate

#print axioms Tile.Section4.Round3.R5OutWindowGate.fanPt_gate
#print axioms Tile.Section4.Round3.R5OutWindowGate.chainLegs_gate
#print axioms Tile.Section4.Round3.R5OutWindowGate.roles_out
#print axioms Tile.Section4.Round3.R5OutWindowGate.gate_not_outCells
#print axioms Tile.Section4.Round3.R5OutWindowGate.gate_not_chainCells