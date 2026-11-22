/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Dispatch.Cube
import Tile.Construction.Chain.CrossSplit

/-! # Native outgoing frames are the `Tile.Construction.Chain.Footprint` leg frames

`docs/r5-outgoing-envelope-proof.md` §§2, 6 (CP37 OUTGOING-ACTUAL-PREFIX-ENVELOPE §7).

* `legFrame n b s ℓ i`: the `NativeFrame` whose placement is the chain-leg
  placement, `(legFrame …).place p = place n b s (ℓ.place i (ptOf p))`
  (`legFrame_place`). The chain rotation `Tile.Construction.Model.Scale.rot1` is the quarter turn
  `QT.rho`, so `rot u s` is `rhoPow (s % 4)` (`vec_rot`).
* `bayFrame_eq` (**FanOutFrame**): the OUT frame of FAN bay `j` of an anchored
  canonical root is leg 0 of chain `k(j)` (`chain0`, `chain1`, `chain3` for
  `j = 0, 1, 2`), in the sender block with side `2 - side`. It needs
  `CanonicalRoot` (the FUP/FAN shifts are `17·content.n`, and only the
  canonical content has `content.n = |tiles|`). -/
set_option autoImplicit false
noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingFrames
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Chain.RetentionHome (vec place Leg)
open Tile.Construction.Model.Scale (Pt)
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

/-! ## 1. Rotations -/

/-- A position as a chain point. -/
def ptOf (p : Position 3) : Pt := (p 0, p 1, p 2)

theorem vec_ptOf (p : Position 3) : vec (ptOf p) = p := by
  funext k; fin_cases k <;> rfl

theorem rot_mod (u : Pt) (s : ℕ) : Tile.Construction.Model.Scale.rot u s =
    Tile.Construction.Model.Scale.rot u (s % 4) := by
  unfold Tile.Construction.Model.Scale.rot; rw [Nat.mod_mod]

/-- **The chain rotation is a native quarter turn.** -/
theorem vec_rot (u : Pt) (s : ℕ) :
    vec (Tile.Construction.Model.Scale.rot u s) = (Tile.Construction.Native.QT.rhoPow
        (s % 4)).rotatePosition (vec u) := by
  have h : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  obtain ⟨x, y, z⟩ := u
  unfold Tile.Construction.Model.Scale.rot
  rcases h with h | h | h | h <;> rw [h] <;> funext k <;> fin_cases k <;>
    simp [Tile.Construction.Model.Scale.rot1, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Native.QT.comp, Tile.Construction.Native.QT.rho,
        QuarterTurn.rotatePosition, vec]

theorem rot_add (a b : Pt) (s : ℕ) :
    Tile.Construction.Model.Scale.rot (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) s =
      ((Tile.Construction.Model.Scale.rot a s).1 + (Tile.Construction.Model.Scale.rot b s).1,
          (Tile.Construction.Model.Scale.rot a s).2.1 + (Tile.Construction.Model.Scale.rot b s).2.1,
        (Tile.Construction.Model.Scale.rot a s).2.2 + (Tile.Construction.Model.Scale.rot b
            s).2.2) := by
  have h : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  obtain ⟨x, y, z⟩ := a
  obtain ⟨x', y', z'⟩ := b
  unfold Tile.Construction.Model.Scale.rot
  rcases h with h | h | h | h <;> rw [h] <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Tile.Construction.Model.Scale.rot1] <;> ring

theorem rot_rot (u : Pt) (j s : ℕ) :
    Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot u j) s =
        Tile.Construction.Model.Scale.rot u (j + s) := by
  unfold Tile.Construction.Model.Scale.rot
  rw [← Function.iterate_add_apply]
  have hp : ∀ m, Tile.Construction.Model.Scale.rot1^[m] u =
      Tile.Construction.Model.Scale.rot1^[m % 4] u := by
    intro m
    obtain ⟨x, y, z⟩ := u
    conv_lhs => rw [← Nat.mod_add_div m 4]
    rw [Function.iterate_add_apply]
    have h4 : ∀ q, Tile.Construction.Model.Scale.rot1^[4 * q] (x, y, z) = (x, y, z) := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [show 4 * (q + 1) = 4 + 4 * q by ring, Function.iterate_add_apply, ih]
        simp [Tile.Construction.Model.Scale.rot1]
    rw [h4]
  rw [hp (s % 4 + j % 4), Nat.add_comm (s % 4), ← Nat.add_mod]

/-! ## 2. Leg frames -/

/-- The native frame of pass `i` of leg `ℓ` in block `b`, side `s`. -/
def legFrame (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i : ℤ) : NativeFrame :=
  ⟨place n b s (ℓ.place i (0, 0, 0)), ⟨(ℓ.j + s) % 4, Nat.mod_lt _ (by omega)⟩⟩

/-- The block placement is affine. -/
theorem place_add (n : ℕ) (b : Position 3) (s : ℕ) (a c : Pt) :
    place n b s (a.1 + c.1, a.2.1 + c.2.1, a.2.2 + c.2.2) =
      Position.translate (place n b s a) (vec (Tile.Construction.Model.Scale.rot c s)) := by
  funext k
  simp only [place, Position.translate, Pi.add_apply, rot_add]
  fin_cases k <;> simp [vec] <;> ring

/-- **A leg frame places a local point at its chain-leg cell.** -/
theorem legFrame_place (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i : ℤ) (p : Position 3) :
    (legFrame n b s ℓ i).place p = place n b s (ℓ.place i (ptOf p)) := by
  have hsplit : ℓ.place i (ptOf p) =
      ((ℓ.place i (0, 0, 0)).1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).1,
        (ℓ.place i (0, 0, 0)).2.1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.1,
        (ℓ.place i (0, 0, 0)).2.2 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.2) := by
    unfold Leg.place
    simp only [add_zero]
    rw [show (ℓ.ox + (ptOf p).1, ℓ.y + 17 * i + (ptOf p).2.1, ℓ.z + ℓ.dz * i + (ptOf p).2.2) =
      ((ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).1 + (ptOf p).1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.1 + (ptOf p).2.1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.2 + (ptOf p).2.2) from rfl, rot_add]
    simp only
    ring_nf
  have hv : vec (Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j)
      s) =
      (Tile.Construction.Native.QT.rhoPow ((ℓ.j + s) % 4)).rotatePosition p := by
    rw [rot_rot, vec_rot, vec_ptOf]
  rw [hsplit, place_add, hv]
  rfl

/-! ## 3. The anchored root frame and the OUT frames (FanOutFrame) -/

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

/-- **An anchored root's frame is a centred frame of the sender block**: its origin is
`(-32C-81, -17h-39, 0)` (that is `(P_x, -a+18, 0)`), turned by some side. -/
theorem root_frame_place {root : Root} (h : Tile.Construction.Dispatch.Anchor.AnchoredRoot code
    hcode hseed root) :
    ∃ s : ℕ, root.frame.turn.val = s % 4 ∧ ∀ u : Position 3, root.frame.place u =
      place code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender) s
        (-(32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ)) - 81 + u 0,
          -(17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ)) - 39 + u 1,
              u 2) := by
  obtain ⟨context, before, hw, -, -, hf, -, hsender, -, -, hframe⟩ := h
  refine ⟨(2 + context.side).val, ?_, fun u => ?_⟩
  · rw [hframe, hf, Nat.mod_eq_of_lt (2 + context.side).isLt]; rfl
  rw [hframe, hf, hsender, hw, Tile.Construction.Select.Cube.selectFrame_place,
    Tile.Construction.Intake.ReceiverCube.context_centre_at,
    show context.selectWord.sender = context.receiver from rfl]
  set w : Position 3 :=
    Tile.Construction.Return.CdNativeJ.cdOff (receiverC code.tiles.length -
        receiverM code.tiles.length) + 0 -
      Tile.Construction.Return.RetNativeJ.claimPos (receiverM code.tiles.length + 1)
          (receiverHeight code.tiles.length) +
        u with hw'
  have hCM := Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length
  have e0 : w 0 = -(32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ)) - 81 +
      u 0 := by
    rw [hw', Tile.Construction.Intake.ReceiverCube.receiverC_eq,
        Tile.Construction.Intake.ReceiverCube.receiverM_eq,
      Tile.Construction.Intake.ReceiverCube.receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
    omega
  have e1 : w 1 = -(17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ)) - 39 +
      u 1 := by
    rw [hw', Tile.Construction.Intake.ReceiverCube.receiverC_eq,
        Tile.Construction.Intake.ReceiverCube.receiverM_eq,
      Tile.Construction.Intake.ReceiverCube.receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
    omega
  have e2 : w 2 = 14 + u 2 := by
    rw [hw', Tile.Construction.Intake.ReceiverCube.receiverC_eq,
        Tile.Construction.Intake.ReceiverCube.receiverM_eq,
      Tile.Construction.Intake.ReceiverCube.receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
  have hvec : vec (-(32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ)) - 81 +
      u 0,
      -(17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ)) - 39 + u 1, u 2) =
          ![0, 0, -14] + w := by
    funext k; fin_cases k <;> simp [vec, e0, e1, e2]
  have hsum : Tile.Construction.Return.CdCoherence.rotHom (2 + context.side)
        (Tile.Construction.Return.CdNativeJ.cdOff (receiverC code.tiles.length -
            receiverM code.tiles.length) + 0) -
      Tile.Construction.Return.CdCoherence.rotHom (2 + context.side)
        (Tile.Construction.Return.RetNativeJ.claimPos (receiverM code.tiles.length + 1)
            (receiverHeight code.tiles.length)) +
      Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) u =
          Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) w := by
    rw [hw']; simp only [map_add, map_sub]
  rw [add_assoc, hsum, Tile.Construction.Chain.RetentionCommit.place_eq_at]
  funext k
  have hr := congrFun (vec_rot (-(32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length :
      ℤ)) - 81 + u 0,
      -(17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ)) - 39 + u 1,
          u 2) (2 + context.side).val) k
  rw [hvec, Nat.mod_eq_of_lt (2 + context.side).isLt, QuarterTurn.rotatePosition_add] at hr
  have hz := congrFun (Tile.Construction.Return.CdCoherence.rot_z (2 + context.side)) k
  simp only [Tile.Construction.Return.CdCoherence.rotHom, AddMonoidHom.mk'_apply] at hz
  simp only [Tile.Construction.Chain.RetentionCommit.at_, Pi.add_apply,
      Tile.Construction.Return.CdCoherence.rotHom, AddMonoidHom.mk'_apply,
    hr, hz]
  fin_cases k <;> simp [vec] <;> ring

/-- The OUT leg of FAN bay `j`: leg 0 of chain `0, 1, 3` (`z = 63, 42, 21`). -/
def bayLeg (n : ℕ) (bay : Fin 3) : Leg :=
  ⟨Tile.Construction.Model.Scale.px (Tile.Construction.Chain.RetentionHome.Lz n),
      Tile.Construction.Chain.Footprint.yF n - 17, 63 + Tile.Construction.Passes.Fan.Core.bayZ bay,
    0, (0, 0, 0), 0, 0, 0⟩

theorem rotatePosition_zero' (r : QuarterTurn) : r.rotatePosition 0 = 0 := by
  cases r <;> funext k <;> fin_cases k <;> simp [QuarterTurn.rotatePosition]

theorem place_zero (f : NativeFrame) : f.place 0 = f.origin := by
  simp [NativeFrame.place, Position.translate, rotatePosition_zero']

theorem frame_ext {f g : NativeFrame} (ho : f.origin = g.origin) (ht : f.turn = g.turn) :
    f = g := by
  cases f; cases g; simp_all

/-- A frame with leg placement and leg turn is the leg frame. -/
theorem eq_legFrame {f : NativeFrame} {n : ℕ} {b : Position 3} {s : ℕ} {ℓ : Leg} {i : ℤ}
    (hp : ∀ p, f.place p = place n b s (ℓ.place i (ptOf p))) (ht : f.turn.val = (ℓ.j + s) % 4) :
    f = legFrame n b s ℓ i := by
  apply frame_ext
  · rw [← place_zero, hp]; rfl
  · exact Fin.ext ht

/-- **FanOutFrame**: the OUT frame of FAN bay `j` of an anchored canonical root is
leg 0 of chain `k(j)` in the sender block. -/
theorem bayFrame_eq {root : Root} (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode
    hseed root)
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode root) (bay : Fin 3) :
    ∃ s : ℕ, root.bayFrame bay = legFrame code.tiles.length
      (Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender) s
          (bayLeg code.tiles.length bay) 0 := by
  obtain ⟨s, hturn, hs⟩ := root_frame_place ha
  refine ⟨s, eq_legFrame (fun p => ?_) ?_⟩
  · have hn : root.content.n = code.tiles.length := by
      obtain ⟨dig, hcont⟩ := hc
      exact hcont.1
    obtain ⟨f0, f1, f2⟩ := Tile.Construction.Intake.DispEnvTail.ofsAt_c 0 9
    have hC2 := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.bayFrame
    rw [Tile.Construction.Dispatch.Cube.shift_place, Tile.Construction.Dispatch.Cube.fanFrame_place,
        hs, hn]
    congr 1
    simp only [Leg.place, bayLeg, ptOf, Tile.Construction.Model.Scale.rot, Nat.zero_mod,
        Function.iterate_zero, id,
      Pi.add_apply, f0, f1, f2]
    simp only [Tile.Checker.TreeStock.pos, Tile.Construction.Model.Scale.px,
        Tile.Construction.Chain.RetentionHome.Lz, Tile.Construction.Chain.Footprint.yF,
      Tile.Construction.Chain.RetentionHome.hz, Tile.Construction.Chain.Footprint.Rz,
          Tile.Construction.Model.Scale.passRows, ← hC2]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  · show root.frame.turn.val = (0 + s) % 4
    rw [hturn, Nat.zero_add]

/-! ## 4. Steps along a chain: passes, leg seams and DELAY turns (TurnSeam) -/

/-- **Next pass of a leg**: shifting a pass frame by `(0, 17k, dz·k)` gives pass `i + k`. -/
theorem legFrame_advance (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i k : ℤ) :
    (legFrame n b s ℓ i).shift (Tile.Checker.TreeStock.pos 0 (17 * k) (ℓ.dz * k)) =
      legFrame n b s ℓ (i + k) := by
  refine eq_legFrame (fun p => ?_) rfl
  rw [Tile.Construction.Dispatch.Cube.shift_place, legFrame_place]
  congr 1
  simp only [Leg.place, ptOf, Pi.add_apply]
  congr 2 <;> simp [Tile.Checker.TreeStock.pos] <;> ring

/-- **A leg seam with the same rotation**: the frame after pass `i` of `ℓ`, shifted by
`v`, is pass `0` of `ℓ'`. -/
theorem legFrame_seam (n : ℕ) (b : Position 3) (s : ℕ) {ℓ ℓ' : Leg} (i : ℤ) (v : Position 3)
    (hj : ℓ'.j = ℓ.j) (hT : ℓ'.T = ℓ.T) (hx : ℓ.ox + v 0 = ℓ'.ox)
    (hy : ℓ.y + 17 * i + v 1 = ℓ'.y) (hz : ℓ.z + ℓ.dz * i + v 2 = ℓ'.z) :
    (legFrame n b s ℓ i).shift v = legFrame n b s ℓ' 0 := by
  refine eq_legFrame (fun p => ?_) (by rw [hj]; rfl)
  rw [Tile.Construction.Dispatch.Cube.shift_place, legFrame_place]
  congr 1
  simp only [Leg.place, ptOf, Pi.add_apply, hj, hT, ← hx, ← hy, ← hz]
  congr 2 <;> simp <;> ring

/-- **A DELAY turn**: the turned frame `⟨F₀.place K, 1 + F₀.turn⟩` of a pass-0 leg frame
is pass 0 of the next leg, turned once more, when the seam point matches. -/
theorem legFrame_turn (n : ℕ) (b : Position 3) (s : ℕ) {ℓ ℓ' : Leg} (K : Position 3)
    (hj : ℓ'.j = ℓ.j + 1) (ho : ℓ.place 0 (ptOf K) = ℓ'.place 0 (0, 0, 0)) :
    (⟨(legFrame n b s ℓ 0).place K, 1 + (legFrame n b s ℓ 0).turn⟩ : NativeFrame) =
      legFrame n b s ℓ' 0 := by
  apply frame_ext
  · show (legFrame n b s ℓ 0).place K = place n b s (ℓ'.place 0 (0, 0, 0))
    rw [legFrame_place, ho]
  · apply Fin.ext
    simp only [legFrame, Fin.val_add, hj]
    show (1 % 4 + (ℓ.j + s) % 4) % 4 = (ℓ.j + 1 + s) % 4
    omega

section Seams

variable (n : ℕ)

local notation "L" => Tile.Construction.Chain.RetentionHome.Lz n

/-- The DELAY turn point `K = (32L+12, 32L-12, 0)` (`DelayRun.turnedFrame`). -/
def turnPoint : Position 3 := Tile.Checker.TreeStock.pos (32 * L + 12) (32 * L - 12) 0

/-- A DELAY run entered at pass 0 of a `dz = 0` leg is at pass `generation` of it. -/
theorem delay_frame (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun) {b : Position 3}
    {s : ℕ} {ℓ : Leg}
    (hF : run.entryFrame = legFrame n b s ℓ 0) (hdz : ℓ.dz = 0) :
    run.frame = legFrame n b s ℓ run.generation := by
  have h := legFrame_advance n b s ℓ 0 run.generation
  rw [hdz, zero_mul, zero_add] at h
  rw [← h, ← hF]
  rfl

/-- **TurnSeam**: a DELAY run entered at pass 0 of `ℓ` turns into pass 0 of `ℓ'`. -/
theorem delay_turn (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun) {b : Position 3}
    {s : ℕ} {ℓ ℓ' : Leg}
    (hF : run.entryFrame = legFrame n b s ℓ 0)
    (hL : (run.original.bits.length : ℤ) = Tile.Construction.Chain.RetentionHome.Lz n)
        (hj : ℓ'.j = ℓ.j + 1)
    (ho : ℓ.place 0 (ptOf (turnPoint n)) = ℓ'.place 0 (0, 0, 0)) :
    run.turnedFrame = legFrame n b s ℓ' 0 := by
  rw [← legFrame_turn n b s (turnPoint n) hj ho, ← hF]
  unfold Tile.Construction.Passes.Out.OutgoingSource.DelayRun.turnedFrame turnPoint
  rw [hL]

end Seams

end Root

end Tile.Construction.Passes.Out.OutgoingFrames

#print axioms Tile.Construction.Passes.Out.OutgoingFrames.vec_rot
#print axioms Tile.Construction.Passes.Out.OutgoingFrames.rot_rot
#print axioms Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place
#print axioms Tile.Construction.Passes.Out.OutgoingFrames.root_frame_place
#print axioms Tile.Construction.Passes.Out.OutgoingFrames.bayFrame_eq
#print axioms Tile.Construction.Passes.Out.OutgoingFrames.legFrame_advance
#print axioms Tile.Construction.Passes.Out.OutgoingFrames.legFrame_seam
#print axioms Tile.Construction.Passes.Out.OutgoingFrames.legFrame_turn
#print axioms Tile.Construction.Passes.Out.OutgoingFrames.delay_frame
#print axioms Tile.Construction.Passes.Out.OutgoingFrames.delay_turn
