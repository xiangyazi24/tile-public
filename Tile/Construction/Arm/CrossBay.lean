/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Arm.TightLeg
import Tile.Construction.Passes.Out.OutgoingSamePath

/-! # Outgoing legs of different bays of one sender are apart (P9)

`docs/r5-m3-proof.md` §7.2 (P9). Two actual outgoing passes (`At`) of the same sender block and
the same quarter turn, on different bays, never share a site. In the common sender block the two
leg cells are equal (`place_inj`, `rot_injective`); the three chains sit in disjoint height bands
once every source cell is placed in the tight box of its segment kind
(`Tile.Construction.Arm.TightLeg.at_source_tight`). One `omega` theorem per leg of the lower bay,
against every leg of the higher bay; all word lengths and pass indices stay symbolic.
-/
set_option autoImplicit false
namespace Tile.Construction.Arm.CrossBay
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame SourcePiece StringMove RunContext)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt)
open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr)
open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)
open Tile.Construction.Passes.Delay.Cube (InBox)
open Tile.Construction.Arm.TightBox (TightSeg LiftB)

/-! ## 1. Leg pairs -/

/-- Chain of bay `0`, leg `0`, against every leg of the chain of bay `1`. -/
theorem cross_0_1_0 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (1 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) 0).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (1 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) 0) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) 0).place i u ≠ (legAt n (1 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `0`, leg `1`, against every leg of the chain of bay `1`. -/
theorem cross_0_1_1 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (1 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) 1).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (1 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) 1) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) 1).place i u ≠ (legAt n (1 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `0`, leg `2`, against every leg of the chain of bay `1`. -/
theorem cross_0_1_2 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (1 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) 2).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (1 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) 2) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) 2).place i u ≠ (legAt n (1 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `0`, leg `3`, against every leg of the chain of bay `1`. -/
theorem cross_0_1_3 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (1 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) 3).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (1 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) 3) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) 3).place i u ≠ (legAt n (1 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `0`, leg `4`, against every leg of the chain of bay `1`. -/
theorem cross_0_1_4 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (1 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) 4).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (1 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) 4) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) 4).place i u ≠ (legAt n (1 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `0`, leg `0`, against every leg of the chain of bay `2`. -/
theorem cross_0_2_0 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) 0).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) 0) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) 0).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `0`, leg `1`, against every leg of the chain of bay `2`. -/
theorem cross_0_2_1 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) 1).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) 1) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) 1).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `0`, leg `2`, against every leg of the chain of bay `2`. -/
theorem cross_0_2_2 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) 2).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) 2) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) 2).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `0`, leg `3`, against every leg of the chain of bay `2`. -/
theorem cross_0_2_3 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) 3).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) 3) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) 3).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `0`, leg `4`, against every leg of the chain of bay `2`. -/
theorem cross_0_2_4 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) 4).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) 4) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) 4).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `1`, leg `0`, against every leg of the chain of bay `2`. -/
theorem cross_1_2_0 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (1 : Fin 3) 0).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) 0) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (1 : Fin 3) 0).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `1`, leg `1`, against every leg of the chain of bay `2`. -/
theorem cross_1_2_1 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (1 : Fin 3) 1).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) 1) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (1 : Fin 3) 1).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `1`, leg `2`, against every leg of the chain of bay `2`. -/
theorem cross_1_2_2 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (1 : Fin 3) 2).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) 2) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (1 : Fin 3) 2).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `1`, leg `3`, against every leg of the chain of bay `2`. -/
theorem cross_1_2_3 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (1 : Fin 3) 3).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) 3) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (1 : Fin 3) 3).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `1`, leg `4`, against every leg of the chain of bay `2`. -/
theorem cross_1_2_4 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (1 : Fin 3) 4).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) 4) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (1 : Fin 3) 4).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `1`, leg `5`, against every leg of the chain of bay `2`. -/
theorem cross_1_2_5 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (1 : Fin 3) 5).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) 5) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (1 : Fin 3) 5).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-- Chain of bay `1`, leg `6`, against every leg of the chain of bay `2`. -/
theorem cross_1_2_6 (n : ℕ) (c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (1 : Fin 3) 6).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) 6) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (1 : Fin 3) 6).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  have hp := Tile.Construction.Chain.Footprint.params n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.1) he
  have hy := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.1) he
  have hz := congrArg (fun q : Tile.Construction.Model.Scale.Pt => q.2.2) he
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at hc
  interval_cases c
  all_goals
    simp only [TightSeg, LiftB, InBox, Tile.Construction.Transport.PieceBoxRoutes.StdBox, segAt,
        Tile.Construction.Passes.Out.OutgoingLegs.segs,
        legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
            Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
        Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
            Tile.Construction.Chain.Footprint.chain3,
        List.getD_cons_zero, List.getD_cons_succ,
        Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
            Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T31,
            Tile.Construction.Chain.Footprint.T32,
        Tile.Construction.Chain.Footprint.T33, Tile.Construction.Chain.Footprint.yF,
            Tile.Construction.Model.Scale.px,
        Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] at hu hv hi hj hx hy hz
    omega

/-! ## 2. Bay pairs -/

theorem cross_0_1 (n : ℕ) (a c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (ha : a < Tile.Construction.Passes.Out.OutgoingLegs.len (0 : Fin 3))
        (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (1 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) a).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (1 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) a) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) a).place i u ≠ (legAt n (1 : Fin 3) c).place j v := by
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at ha
  interval_cases a
  · exact cross_0_1_0 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_0_1_1 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_0_1_2 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_0_1_3 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_0_1_4 n c i j u v hc hi0 hi hj0 hj hu hv

theorem cross_0_2 (n : ℕ) (a c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (ha : a < Tile.Construction.Passes.Out.OutgoingLegs.len (0 : Fin 3))
        (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) a).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (0 : Fin 3) a) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (0 : Fin 3) a).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at ha
  interval_cases a
  · exact cross_0_2_0 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_0_2_1 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_0_2_2 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_0_2_3 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_0_2_4 n c i j u v hc hi0 hi hj0 hj hu hv

theorem cross_1_2 (n : ℕ) (a c : ℕ) (i j : ℤ) (u v : Tile.Construction.Model.Scale.Pt)
    (ha : a < Tile.Construction.Passes.Out.OutgoingLegs.len (1 : Fin 3))
        (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len (2 : Fin 3))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (1 : Fin 3) a).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (1 : Fin 3) a) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt (2 : Fin 3) c) v) :
    (legAt n (1 : Fin 3) a).place i u ≠ (legAt n (2 : Fin 3) c).place j v := by
  simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
      Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
    List.length_nil] at ha
  interval_cases a
  · exact cross_1_2_0 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_1_2_1 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_1_2_2 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_1_2_3 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_1_2_4 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_1_2_5 n c i j u v hc hi0 hi hj0 hj hu hv
  · exact cross_1_2_6 n c i j u v hc hi0 hi hj0 hj hu hv

/-- **Legs of different bays are apart**, for tight source cells. -/
theorem cross_ne (n : ℕ) (b b' : Fin 3) (hb : b ≠ b') (a c : ℕ)
    (ha : a < Tile.Construction.Passes.Out.OutgoingLegs.len b)
        (hc : c < Tile.Construction.Passes.Out.OutgoingLegs.len b') (i j : ℤ)
    (u v : Tile.Construction.Model.Scale.Pt) (hi0 : 0 ≤ i) (hi : i ≤ (legAt n b a).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n b' c).hi)
    (hu : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt b a) u)
    (hv : TightSeg (Tile.Construction.Chain.RetentionHome.Lz n) (segAt b' c) v) :
    (legAt n b a).place i u ≠ (legAt n b' c).place j v := by
  fin_cases b <;> fin_cases b'
  · exact absurd rfl hb
  · exact cross_0_1 n a c i j u v ha hc hi0 hi hj0 hj hu hv
  · exact cross_0_2 n a c i j u v ha hc hi0 hi hj0 hj hu hv
  · exact fun h => cross_0_1 n c a j i v u hc ha hj0 hj hi0 hi hv hu h.symm
  · exact absurd rfl hb
  · exact cross_1_2 n a c i j u v ha hc hi0 hi hj0 hj hu hv
  · exact fun h => cross_0_2 n c a j i v u hc ha hj0 hj hi0 hi hv hu h.symm
  · exact fun h => cross_1_2 n c a j i v u hc ha hj0 hj hi0 hi hv hu h.symm
  · exact absurd rfl hb

/-! ## 3. Actual passes -/

/-- **Actual outgoing passes of different bays of one sender never share a site** (same quarter
turn modulo `4`). -/
theorem at_cross_ne {n : ℕ} {ρ ρ' : Root} {b b' : Fin 3} {s s' idx i idx' j : ℕ}
    {P Q : SourcePiece} {f g : NativeFrame} {a q : StringMove}
    (hA : At n ρ b s idx i P.context f) (hB : At n ρ' b' s' idx' j Q.context g)
    (hsend : ρ'.word.sender = ρ.word.sender) (hs : s % 4 = s' % 4) (hb : b ≠ b')
    (ha : a ∈ P.moves f.turn) (hq : q ∈ Q.moves g.turn) : f.place a.1 ≠ g.place q.1 := by
  intro he
  have hB' := Tile.Construction.Passes.Out.OutgoingSamePath.at_s hs.symm hB
  have hta := (Tile.Construction.Arm.TightLeg.at_source_tight hA ha).2
  have htb := (Tile.Construction.Arm.TightLeg.at_source_tight hB' hq).2
  rw [Tile.Construction.Arm.Consistent.at_frame_eq hA,
      Tile.Construction.Arm.Consistent.at_frame_eq hB'] at he
  unfold fr at he
  rw [hsend, Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place,
      Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place] at he
  have hl := Tile.Construction.Arm.Consistent.rot_injective s
      (Tile.Construction.Passes.Out.WindowGate.place_inj he)
  exact cross_ne n b b' hb idx idx' hA.1 hB.1 (i : ℤ) (j : ℤ) _ _ (Nat.cast_nonneg _)
    (Tile.Construction.Arm.Consistent.at_pass_le_hi hA) (Nat.cast_nonneg _)
    (Tile.Construction.Arm.Consistent.at_pass_le_hi hB') hta htb hl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **P9.** Outgoing occurrences of two roots with the same sender and quarter turn, on
different bays, sit at different positions. -/
theorem o_cross_ne {ρ ρ' : Root} {b b' : Fin 3}
    {z z' : Tile.Construction.Passes.Out.OutgoingSource.Occurrence}
    (hO : Tile.Construction.Passes.Out.OutgoingEnvelope.O_at code hcode hseed ρ b z)
    (hO' : Tile.Construction.Passes.Out.OutgoingEnvelope.O_at code hcode hseed ρ' b' z')
    (hsend : ρ'.word.sender = ρ.word.sender) (hturn : ρ'.frame.turn = ρ.frame.turn)
    (hb : b ≠ b') : z.position ≠ z'.position := by
  obtain ⟨-, -, s, hs, idx, i, hA⟩ := hO
  obtain ⟨-, -, s', hs', idx', j, hB⟩ := hO'
  have hm : z.localMove ∈ z.source.moves z.frame.turn := List.getElem_mem _
  have hm' : z'.localMove ∈ z'.source.moves z'.frame.turn := List.getElem_mem _
  have h4 : s % 4 = s' % 4 := by rw [← hs, ← hs', hturn]
  exact at_cross_ne hA hB hsend h4 hb hm hm'

end Tile.Construction.Arm.CrossBay

#print axioms Tile.Construction.Arm.CrossBay.cross_ne
#print axioms Tile.Construction.Arm.CrossBay.at_cross_ne
#print axioms Tile.Construction.Arm.CrossBay.o_cross_ne
