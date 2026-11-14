/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarArmCrossBay
import Tile.Section4.Round3.R5StarDeliveryRootBox

/-! # Outgoing legs miss the delivery's root-frame box

`docs/r5-m3-proof.md` §7.2 (P9, the delivery against the outgoing arm of another bay). Every
delivery site of the source selection lies, in its root frame, in the box `RPt` of height
`17n+195` (SELECT continuation and trunk) or `17n+212` (FAN) (`R5StarDeliveryRootBox`). An
actual outgoing pass of a root with the same sender and quarter turn, on any bay, misses the
`17n+195` box; a pass that is not the OUT pass also misses the `17n+212` box (`at_rpt_apart`).
One `omega` theorem per chain; word length and pass indices stay symbolic.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarArmRootApart
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarOutgoingSource (NativeFrame SourcePiece StringMove RunContext)
open R5StarOutgoingSource.Dispatch (Root)
open R5StarOutgoingLegs (Seg segAt legAt)
open R5StarOutgoingEnvelope (At fr)
open R5StarOutgoingFrames (ptOf)
open Tile.Section4.Round3.R5StarDelayCube (InBox)
open R5StarArmTightBox (TightSeg LiftB)

/-! ## 1. Chains against the root box -/

/-- Every leg of the chain of bay `0` misses the root-frame delivery box. -/
theorem root_leg_0 (N : ℕ) (c : ℕ) (hc : c < R5StarOutgoingLegs.len (0 : Fin 3)) (i : ℤ)
    (v : ScaleR5.Pt) (hi0 : 0 ≤ i) (hi : i ≤ (legAt N (0 : Fin 3) c).hi)
    (hv : TightSeg (RetentionR5Home.Lz N) (segAt (0 : Fin 3) c) v) (x y z : ℤ)
    (hx : -60 ≤ x ∧ x ≤ 32 * (RetentionR5Home.Lz N - 2) + 64)
    (hy : -1 ≤ y ∧ (y ≤ 17 * (N : ℤ) + 195 ∨ (1 ≤ c ∧ y ≤ 17 * (N : ℤ) + 212)))
    (hz : -1 ≤ z ∧ z ≤ 80) :
    (-(32 * (RetentionR5Home.Lz N - 2)) - 81 + x, -(17 * RetentionR5Home.hz N) - 39 + y, z) ≠
      (legAt N (0 : Fin 3) c).place i v := by
  have hp := R5ChainFootprint.params N
  have hD := R5ChainFootprint.dlyLast_le N
  have hR : R5ChainFootprint.Rz N = (N : ℤ) + 14 := by
    simp [R5ChainFootprint.Rz, ScaleR5.passRows]
  intro he
  have ex := congrArg (fun q : ScaleR5.Pt => q.1) he
  have ey := congrArg (fun q : ScaleR5.Pt => q.2.1) he
  have ez := congrArg (fun q : ScaleR5.Pt => q.2.2) he
  simp only [R5StarOutgoingLegs.len, R5StarOutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, R5StarPieceBoxRoutes.StdBox, segAt, R5StarOutgoingLegs.segs,
        legAt, R5StarOutgoingLegs.chainLegAt, R5StarOutgoingLegs.chainOf,
        R5ChainFootprint.chain0, R5ChainFootprint.chain1, R5ChainFootprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        RetentionR5Home.Leg.place, ScaleR5.rot, ScaleR5.rot1,
        R5ChainFootprint.T1, R5ChainFootprint.T31, R5ChainFootprint.T32,
        R5ChainFootprint.T33, R5ChainFootprint.yF, ScaleR5.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hv hi ex ey ez
    omega

/-- Every leg of the chain of bay `1` misses the root-frame delivery box. -/
theorem root_leg_1 (N : ℕ) (c : ℕ) (hc : c < R5StarOutgoingLegs.len (1 : Fin 3)) (i : ℤ)
    (v : ScaleR5.Pt) (hi0 : 0 ≤ i) (hi : i ≤ (legAt N (1 : Fin 3) c).hi)
    (hv : TightSeg (RetentionR5Home.Lz N) (segAt (1 : Fin 3) c) v) (x y z : ℤ)
    (hx : -60 ≤ x ∧ x ≤ 32 * (RetentionR5Home.Lz N - 2) + 64)
    (hy : -1 ≤ y ∧ (y ≤ 17 * (N : ℤ) + 195 ∨ (1 ≤ c ∧ y ≤ 17 * (N : ℤ) + 212)))
    (hz : -1 ≤ z ∧ z ≤ 80) :
    (-(32 * (RetentionR5Home.Lz N - 2)) - 81 + x, -(17 * RetentionR5Home.hz N) - 39 + y, z) ≠
      (legAt N (1 : Fin 3) c).place i v := by
  have hp := R5ChainFootprint.params N
  have hD := R5ChainFootprint.dlyLast_le N
  have hR : R5ChainFootprint.Rz N = (N : ℤ) + 14 := by
    simp [R5ChainFootprint.Rz, ScaleR5.passRows]
  intro he
  have ex := congrArg (fun q : ScaleR5.Pt => q.1) he
  have ey := congrArg (fun q : ScaleR5.Pt => q.2.1) he
  have ez := congrArg (fun q : ScaleR5.Pt => q.2.2) he
  simp only [R5StarOutgoingLegs.len, R5StarOutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, R5StarPieceBoxRoutes.StdBox, segAt, R5StarOutgoingLegs.segs,
        legAt, R5StarOutgoingLegs.chainLegAt, R5StarOutgoingLegs.chainOf,
        R5ChainFootprint.chain0, R5ChainFootprint.chain1, R5ChainFootprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        RetentionR5Home.Leg.place, ScaleR5.rot, ScaleR5.rot1,
        R5ChainFootprint.T1, R5ChainFootprint.T31, R5ChainFootprint.T32,
        R5ChainFootprint.T33, R5ChainFootprint.yF, ScaleR5.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hv hi ex ey ez
    omega

/-- Every leg of the chain of bay `2` misses the root-frame delivery box. -/
theorem root_leg_2 (N : ℕ) (c : ℕ) (hc : c < R5StarOutgoingLegs.len (2 : Fin 3)) (i : ℤ)
    (v : ScaleR5.Pt) (hi0 : 0 ≤ i) (hi : i ≤ (legAt N (2 : Fin 3) c).hi)
    (hv : TightSeg (RetentionR5Home.Lz N) (segAt (2 : Fin 3) c) v) (x y z : ℤ)
    (hx : -60 ≤ x ∧ x ≤ 32 * (RetentionR5Home.Lz N - 2) + 64)
    (hy : -1 ≤ y ∧ (y ≤ 17 * (N : ℤ) + 195 ∨ (1 ≤ c ∧ y ≤ 17 * (N : ℤ) + 212)))
    (hz : -1 ≤ z ∧ z ≤ 80) :
    (-(32 * (RetentionR5Home.Lz N - 2)) - 81 + x, -(17 * RetentionR5Home.hz N) - 39 + y, z) ≠
      (legAt N (2 : Fin 3) c).place i v := by
  have hp := R5ChainFootprint.params N
  have hD := R5ChainFootprint.dlyLast_le N
  have hR : R5ChainFootprint.Rz N = (N : ℤ) + 14 := by
    simp [R5ChainFootprint.Rz, ScaleR5.passRows]
  intro he
  have ex := congrArg (fun q : ScaleR5.Pt => q.1) he
  have ey := congrArg (fun q : ScaleR5.Pt => q.2.1) he
  have ez := congrArg (fun q : ScaleR5.Pt => q.2.2) he
  simp only [R5StarOutgoingLegs.len, R5StarOutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, R5StarPieceBoxRoutes.StdBox, segAt, R5StarOutgoingLegs.segs,
        legAt, R5StarOutgoingLegs.chainLegAt, R5StarOutgoingLegs.chainOf,
        R5ChainFootprint.chain0, R5ChainFootprint.chain1, R5ChainFootprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        RetentionR5Home.Leg.place, ScaleR5.rot, ScaleR5.rot1,
        R5ChainFootprint.T1, R5ChainFootprint.T31, R5ChainFootprint.T32,
        R5ChainFootprint.T33, R5ChainFootprint.yF, ScaleR5.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hv hi ex ey ez
    omega

theorem root_leg (N : ℕ) (b : Fin 3) (c : ℕ) (hc : c < R5StarOutgoingLegs.len b) (i : ℤ)
    (v : ScaleR5.Pt) (hi0 : 0 ≤ i) (hi : i ≤ (legAt N b c).hi)
    (hv : TightSeg (RetentionR5Home.Lz N) (segAt b c) v) (x y z : ℤ)
    (hx : -60 ≤ x ∧ x ≤ 32 * (RetentionR5Home.Lz N - 2) + 64)
    (hy : -1 ≤ y ∧ (y ≤ 17 * (N : ℤ) + 195 ∨ (1 ≤ c ∧ y ≤ 17 * (N : ℤ) + 212)))
    (hz : -1 ≤ z ∧ z ≤ 80) :
    (-(32 * (RetentionR5Home.Lz N - 2)) - 81 + x, -(17 * RetentionR5Home.hz N) - 39 + y, z) ≠
      (legAt N b c).place i v := by
  fin_cases b
  · exact root_leg_0 N c hc i v hi0 hi hv x y z hx hy hz
  · exact root_leg_1 N c hc i v hi0 hi hv x y z hx hy hz
  · exact root_leg_2 N c hc i v hi0 hi hv x y z hx hy hz

theorem segAt_zero (b : Fin 3) : segAt b 0 = .out := by fin_cases b <;> rfl

/-! ## 2. Actual passes -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **An actual outgoing pass misses the delivery root box.** The pass belongs to a root `ρ'`
with the sender and quarter turn of the anchored root `ρ`; the box height is `17n+195`, or
`17n+212` when the pass is not an OUT pass. -/
theorem at_rpt_apart {ρ ρ' : Root} (hanch : R5StarDispatchAnchor.AnchoredRoot code hcode hseed ρ)
    {b : Fin 3} {s idx i : ℕ} {P : SourcePiece} {f : NativeFrame} {a : StringMove}
    (hA : At code.tiles.length ρ' b s idx i P.context f) (ha : a ∈ P.moves f.turn)
    (hsend : ρ'.word.sender = ρ.word.sender) (hturn : ρ.frame.turn.val = s % 4) {U : ℤ}
    (hU : U ≤ 17 * (code.tiles.length : ℤ) + 195 ∨
      (segAt b idx ≠ .out ∧ U ≤ 17 * (code.tiles.length : ℤ) + 212))
    {p : Position 3} (hp : R5StarDeliveryRootBox.RPt code ρ U p) : p ≠ f.place a.1 := by
  obtain ⟨u, h0, h1, h2, rfl⟩ := hp
  obtain ⟨s0, hs0, hpl⟩ := R5StarOutgoingFrames.root_frame_place hanch
  intro he
  have hta := (R5StarArmTightLeg.at_source_tight hA ha).2
  have hhi := R5StarArmConsistent.at_pass_le_hi hA
  have hidx := hA.1
  rw [hpl, R5StarArmConsistent.at_frame_eq hA] at he
  unfold fr at he
  rw [hsend, R5StarOutgoingFrames.legFrame_place] at he
  have hr := R5OutWindowGate.place_inj he
  have h4 : s % 4 = s0 % 4 := hturn.symm.trans hs0
  have hrot : ScaleR5.rot ((legAt code.tiles.length b idx).place (i : ℤ) (ptOf a.1)) s =
      ScaleR5.rot ((legAt code.tiles.length b idx).place (i : ℤ) (ptOf a.1)) s0 := by
    unfold ScaleR5.rot; rw [h4]
  rw [hrot] at hr
  have hl := R5StarArmConsistent.rot_injective s0 hr
  have hC : (R5PayloadScale.r5C code.tiles.length : ℤ) =
      RetentionR5Home.Lz code.tiles.length - 2 := by
    have := R5StarOutgoingEnvelope.two_le_L code.tiles.length
    simp only [RetentionR5Home.Lz, R5PayloadScale.r5C]
    omega
  have hy : -1 ≤ u 1 ∧ (u 1 ≤ 17 * (code.tiles.length : ℤ) + 195 ∨
      (1 ≤ idx ∧ u 1 ≤ 17 * (code.tiles.length : ℤ) + 212)) := by
    refine ⟨h1.1, ?_⟩
    rcases hU with hU | ⟨hne, hU⟩
    · exact Or.inl (h1.2.trans hU)
    · refine Or.inr ⟨?_, h1.2.trans hU⟩
      rcases Nat.eq_zero_or_pos idx with h | h
      · exact absurd (h ▸ segAt_zero b) hne
      · exact h
  rw [hC] at h0 hl
  exact root_leg code.tiles.length b idx hidx (i : ℤ) (ptOf a.1) (Nat.cast_nonneg _) hhi hta
    (u 0) (u 1) (u 2) h0 hy h2 hl

end Tile.Section4.Round3.R5StarArmRootApart

#print axioms Tile.Section4.Round3.R5StarArmRootApart.root_leg
#print axioms Tile.Section4.Round3.R5StarArmRootApart.at_rpt_apart
