/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Arm.Consistent
import Tile.Construction.Transport.PieceBoxTD
import Tile.Construction.Transport.PieceBoxStations
import Tile.Construction.Intake.DeliveryOwnReceiverApart
import Tile.Construction.Passes.Lift.PaintLiftGeom
import Tile.Construction.Chain.LiftOutBox

/-! # Tight per-kind pass boxes of the installed outgoing pieces

`docs/r5-m3-proof.md` §7.2 (P9: same-owner different-bay outgoing prefixes). The checked
`LocalBox` (`Tile.Construction.Arm.Consistent.at_source_local_box`) has height range `[-8, 18]`, too
coarse to separate the three chains of one sender. Here every source cell of pass `i` of leg `idx`
is placed in the box of its segment kind (`TightAt`):

* OUT (CBP slots, extra, BTERM): heights `[-1, 11]`;
* LIFT₁/COPY: the four piece boxes of `Tile.Construction.Chain.LiftOutBox.liftPass` (stations,
  prefix, lower segments, head);
* TRAVEL, TDM: heights `≤ 11`; TDN: the standard box;
* repaired DELAY: `x ∈ [-3, 32L+20]`, `y ∈ [-15, 25]`, heights `[-3, 11]`.

The finite checks scan fixed source templates only (station templates of the DELAY, TDM and the
TDM/TDN route blocks, the BTERM blocks); all word lengths stay symbolic.
-/
set_option autoImplicit false
namespace Tile.Construction.Arm.TightBox
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs
open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece RunContext NativeFrame DelayRun)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
open Tile.Construction.Passes.Delay.Cube (InBox ptOf_translate)
open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)
open Tile.Construction.Transport.PieceBoxRoutes (StdBox)
noncomputable section

/-! ## 1. Fixed template heights -/

/-- The DELAY station positions have heights `0…7`. -/
theorem dly_station_z (p : Tile.Construction.Passes.Delay.Control.Parity) (b w : Bool) :
    ∀ q ∈ Tile.Construction.Passes.Delay.Positions.stationPositions p b w, 0 ≤ q 2 ∧ q 2 ≤ 7 := by
  cases p <;> cases b <;> cases w <;> decide +kernel

/-- The TDM station cells have heights `≤ 7`. -/
theorem tdm_station_z (pass : Fin 3) (mode p b : Bool) :
    ∀ q ∈ (Tile.Construction.Passes.Out.OutgoingSource.tdmStation pass mode p b).map Prod.fst, q 2 ≤
        7 := by
  revert pass; cases mode <;> cases p <;> cases b <;> decide +kernel

/-! ## 2. Boxes -/

/-- The LIFT pass box: the four piece boxes of `liftPass`. -/
def LiftB (L : ℤ) (u : Tile.Construction.Model.Scale.Pt) : Prop :=
  -3 ≤ u.1 ∧ u.1 ≤ 32 * L ∧
    ((-1 ≤ u.2.1 ∧ u.2.1 ≤ 20 ∧ 0 ≤ u.2.2 ∧ u.2.2 ≤ 10) ∨
     (2 ≤ u.2.1 ∧ u.2.1 ≤ 8 ∧ 0 ≤ u.2.2 ∧ u.2.2 ≤ 5) ∨
     (8 ≤ u.2.1 ∧ u.2.1 ≤ 19 ∧ -1 ≤ u.2.2 ∧ u.2.2 ≤ 16) ∨
     (8 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧ 6 ≤ u.2.2 ∧ u.2.2 ≤ 18))

/-- The tight box of a segment kind, for words of length `L`. -/
def TightSeg (L : ℤ) : Seg → Tile.Construction.Model.Scale.Pt → Prop
  | .out => InBox (-3) (32 * L) (-1) 25 (-1) 11
  | .lift => LiftB L
  | .trv _ => InBox (-3) (32 * L) (-1) 25 (-8) 11
  | .tdm _ => InBox (-3) (32 * L) (-1) 25 (-8) 11
  | .tdn => StdBox L
  | .dly _ => InBox (-3) (32 * L + 20) (-15) 25 (-3) 11

/-! ## 3. Piece boxes -/

section Pieces
open Tile.Construction.Passes.Out.BtermLiftJ (P cellsM headCell bodyM routeM routeM_eq routeM_fst)
open Tile.Construction.Intake.DeliveryOwnReceiverApart (cell_facts)

theorem ptOf_P (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt) : ptOf (P c) = c := rfl

/-- A BTERM body move is a return cell. -/
theorem body_cell (k : ℕ) {m} (hm : m ∈ bodyM k) :
    ∃ cl ∈ cellsM k ++ [headCell k], ptOf m.1 = cl := by
  have hroute : m.1 ∈ (routeM k).map Prod.fst := by
    rw [routeM_eq]; exact List.mem_map_of_mem (List.mem_append_left _ hm)
  rw [routeM_fst] at hroute
  obtain ⟨cl, hcl, hpc⟩ := List.mem_map.mp hroute
  exact ⟨cl, List.mem_append_left _ hcl, by rw [← hpc]; rfl⟩

theorem body_z (k : ℕ) {m} (hm : m ∈ bodyM k) : -1 ≤ (ptOf m.1).2.2 ∧ (ptOf m.1).2.2 ≤ 11 := by
  obtain ⟨cl, hcl, he⟩ := body_cell k hm
  obtain ⟨z0, z1, -⟩ := cell_facts k cl hcl
  rw [he]; exact ⟨z0, z1⟩

theorem outStation_t (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion) (side : Fin 4)
    (odd : Bool)
    (c : Fin word.bits.length) (trace : Tile.Construction.Passes.Out.OutgoingSource.OutColumn side
        odd word.bits c)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.outStation word side odd c trace).moves j) :
    InBox (-3) (32 * (word.bits.length : ℤ)) (-1) 25 (-1) 11 (ptOf m.1) := by
  simp only [SourcePiece.moves] at hm
  obtain ⟨slot, hslot, rfl⟩ := List.mem_map.mp hm
  have hb := Tile.Construction.Dispatch.Cube.cbp_slot_box side odd _ _ hslot
  have hc := c.isLt
  rw [ptOf_translate, Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq,
    Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hc]
  simp only [InBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  omega

theorem outExtra_t (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion) (side : Fin 4)
    (odd : Bool)
    (exit : Tile.Construction.Passes.Out.OutgoingSource.OutExit word side odd)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.outExtra word side odd exit).moves j) :
    InBox (-3) (32 * (word.bits.length : ℤ)) (-1) 25 (-1) 11 (ptOf m.1) := by
  simp only [SourcePiece.moves, List.mem_singleton] at hm
  subst hm
  have hL := exit.final
  rw [ptOf_translate, Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ (by omega)]
  simp only [InBox, Tile.Checker.TreeStock.pos, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  omega

theorem bterm_t (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion) (side : Fin 4)
    (odd : Bool)
    (exit : Tile.Construction.Passes.Out.OutgoingSource.OutExit word side odd)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.bterm word side odd exit).moves j) :
    InBox (-3) (32 * (word.bits.length : ℤ)) (-1) 25 (-1) 11 (ptOf m.1) := by
  have hb := Tile.Construction.Transport.PieceBoxRoutes.bterm_box word side odd exit j hm
  simp only [SourcePiece.moves] at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  have hz := body_z _ hm'
  simp only [StdBox, InBox] at hb ⊢
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hz.1, hz.2⟩

/-- The cells of a LIFT pass lie in the four piece boxes. -/
theorem liftPass_box (odd : Bool) (sh : List (Bool × Bool)) (hn : sh ≠ []) :
    ∀ c ∈ Tile.Construction.Chain.LiftOutBox.liftPass odd sh, LiftB (sh.length : ℤ) c := by
  have hn1 : 1 ≤ sh.length := List.length_pos_iff.mpr hn
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨k, -, hk, b, b', c0, h0, rfl⟩ := Tile.Construction.Chain.LiftOutBox.mem_stations 0 sh c
      hc
    have := Tile.Construction.Chain.LiftOutBox.of_all (Tile.Construction.Chain.LiftOutBox.liftSt_box
        odd b b') h0
    simp only [LiftB, Tile.Construction.Chain.LiftOutBox.sx]; omega
  · rcases Tile.Construction.Chain.LiftOutBox.mem_route hc with ⟨c0, h0, rfl⟩ | ⟨c0, h0, rfl⟩ |
        ⟨k, hk, c0, h0, rfl⟩ | ⟨c0, h0, rfl⟩
    · have := Tile.Construction.Chain.LiftOutBox.of_all
        (Tile.Construction.Chain.LiftOutBox.liftPre_box odd) h0
      simp only [LiftB, Tile.Construction.Chain.LiftOutBox.sx]; omega
    · have := Tile.Construction.Chain.LiftOutBox.of_all
        (Tile.Construction.Chain.LiftOutBox.liftSegE_box odd) h0
      simp only [LiftB, Tile.Construction.Chain.LiftOutBox.sx]; omega
    · have := Tile.Construction.Chain.LiftOutBox.of_all
        (Tile.Construction.Chain.LiftOutBox.liftSegW_box odd) h0
      simp only [LiftB, Tile.Construction.Chain.LiftOutBox.sx]; omega
    · have := Tile.Construction.Chain.LiftOutBox.of_all
        (Tile.Construction.Chain.LiftOutBox.liftHead_box odd) h0
      simp only [LiftB, Tile.Construction.Chain.LiftOutBox.sx]; omega

theorem lift1_t (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1 word.bits) = some key)
    (hL : 1 ≤ word.bits.length) (j : Fin 4) {m}
    (hm : m ∈ (SourcePiece.lift1 word p key live).moves j) :
    LiftB (word.bits.length : ℤ) (ptOf m.1) := by
  have hw : word.bits ≠ [] := List.ne_nil_of_length_pos hL
  simp only [SourcePiece.moves] at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  have hc : Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf m' ∈
      Tile.Construction.Chain.LiftOutBox.liftPass
      (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p)
      (Tile.Construction.Passes.Lift.PaintLiftGeom.shapes p
          Tile.Construction.Passes.Lift.Lft1Control.initial word.bits) := by
    rw [← Tile.Construction.Passes.Lift.PaintLiftGeom.lift1_pass_cells p key word.bits hw]
    exact List.mem_map_of_mem hm'
  have hb := liftPass_box _ _ (by
    intro h
    have := congrArg List.length h
    rw [Tile.Construction.Passes.Lift.PaintLiftGeom.shapes_length] at this
    exact hw (List.eq_nil_of_length_eq_zero this)) _ hc
  rw [Tile.Construction.Passes.Lift.PaintLiftGeom.shapes_length] at hb
  exact hb

theorem copy_t (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (pass : Fin 2) (mode : Bool) (hL : 1 ≤ word.bits.length) (j : Fin 4) {m}
    (hm : m ∈ (SourcePiece.copy word p pass mode).moves j) :
    LiftB (word.bits.length : ℤ) (ptOf m.1) := by
  have hw : word.bits ≠ [] := List.ne_nil_of_length_pos hL
  simp only [SourcePiece.moves] at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  have hc : Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf m' ∈
      Tile.Construction.Chain.LiftOutBox.liftPass
      (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p)
      (word.bits.map fun b => (b, b)) := by
    rw [← Tile.Construction.Passes.Lift.PaintLiftGeom.copy_pass_cells p pass mode word.bits hw]
    exact List.mem_map_of_mem hm'
  have hb := liftPass_box _ _ (by
    intro h
    apply hw
    simpa using h) _ hc
  rw [List.length_map] at hb
  exact hb

theorem travelStation_t (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (c : Fin word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.travelStation word p mode c).moves j) :
    InBox (-3) (32 * (word.bits.length : ℤ)) (-1) 25 (-8) 11 (ptOf m.1) := by
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,
      List.map_map] at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  have h := Tile.Construction.Transport.PieceBoxStations.travel_station_cell p _ _ hx
  have hc := c.isLt
  show InBox _ _ _ _ _ _ (ptOf (Position.translate _ x.1))
  rw [ptOf_translate, Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hc]
  simp only [InBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  omega

theorem travelRoute_t (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState (.travel mode) word.bits) =
          some (.live key))
    (hL : 1 ≤ word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.travelRoute word p mode key live).moves j) :
    InBox (-3) (32 * (word.bits.length : ℤ)) (-1) 25 (-8) 11 (ptOf m.1) := by
  have hb := Tile.Construction.Transport.PieceBoxRoutes.travelRoute_box word p mode key live hL j hm
  have hz : (ptOf m.1).2.2 ≤ 11 := by
    simp only [SourcePiece.moves] at hm
    obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
    simp only [Tile.Construction.Travel.J.trvRoute, Tile.Construction.Travel.J.outRouteRL,
        List.map_cons, List.mem_cons,
      List.map_map] at hm'
    rcases hm' with rfl | hm'
    · show (ptOf (P (headCell _))).2.2 ≤ 11
      rw [ptOf_P]
      exact (cell_facts _ _ (List.mem_append_right _ (List.mem_singleton_self _))).2.1
    · obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'
      exact (body_z _ hm0).2
  simp only [StdBox, InBox] at hb ⊢
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, by omega, hz⟩

theorem tdmStation_t (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion) (pass : Fin 3)
    (mode p : Bool)
    (c : Fin word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.tdmStation word pass mode p c).moves j) :
    InBox (-3) (32 * (word.bits.length : ℤ)) (-1) 25 (-8) 11 (ptOf m.1) := by
  have hb := Tile.Construction.Transport.PieceBoxTD.tdmStation_box word pass mode p c j hm
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,
      List.map_map] at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  have hz := tdm_station_z pass mode p _ x.1 (List.mem_map_of_mem hx)
  have hc := c.isLt
  have hz' : (ptOf (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
      word.bits.length c.val)
      x.1)).2.2 ≤ 11 := by
    rw [ptOf_translate, Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hc]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    omega
  simp only [StdBox, InBox] at hb ⊢
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hz'⟩

section Tdn
open Tile.Construction.Passes.Tdn.RouteJ

/-- The fixed TDM/TDN route entries have heights `≤ 11`. -/
theorem ent_z : ∀ e ∈ eT ++ eLo true ++ eLo false ++ eW ++ eH, e.c.2.2 ≤ 11 := by
  decide +kernel

theorem mvS_z {L' : Type} (M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR →
    PhysicalTile 3 L') (i : ℤ)
    (en : EntR) (h : en.c.2.2 ≤ 11) : (ptOf (mvS M (sh32 i) en).1).2.2 ≤ 11 := by
  obtain ⟨⟨a, b, z⟩, t, ind⟩ := en
  change z + 0 ≤ 11
  simpa using h

theorem routeBody_z {L' : Type} (M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR →
    PhysicalTile 3 L')
    (n : ℕ) {m : PhysicalMove 3 L'} (hm : m ∈ routeBody M n) :
    (ptOf m.1).2.2 ≤ 11 := by
  unfold routeBody segG at hm
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hm
  rcases hm with ⟨en, hen, rfl⟩ | ⟨i, -, en, hen, rfl⟩ | ⟨en, hen, rfl⟩
  · exact mvS_z _ _ _ (ent_z en (by simp [hen]))
  · refine mvS_z _ _ _ (ent_z en ?_)
    rcases hen with h | h
    · cases hd : decide (i + 1 = n) <;> rw [hd] at h <;> simp [h]
    · simp [h]
  · exact mvS_z _ _ _ (ent_z en (by simp [hen]))

end Tdn

theorem tdmRoute_t (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion) (pass : Fin 3)
    (mode p : Bool)
    (hL : 1 ≤ word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.tdmRoute word pass mode p).moves j) :
    InBox (-3) (32 * (word.bits.length : ℤ)) (-1) 25 (-8) 11 (ptOf m.1) := by
  have hb := Tile.Construction.Transport.PieceBoxRoutes.tdmRoute_box word pass mode p hL j hm
  simp only [SourcePiece.moves] at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  have hz := routeBody_z _ _ hm'
  simp only [StdBox, InBox] at hb ⊢
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hz⟩

end Pieces

end
end Tile.Construction.Arm.TightBox

#print axioms Tile.Construction.Arm.TightBox.dly_station_z
#print axioms Tile.Construction.Arm.TightBox.tdm_station_z
#print axioms Tile.Construction.Arm.TightBox.ent_z
#print axioms Tile.Construction.Arm.TightBox.bterm_t
#print axioms Tile.Construction.Arm.TightBox.lift1_t
#print axioms Tile.Construction.Arm.TightBox.copy_t
#print axioms Tile.Construction.Arm.TightBox.travelRoute_t
#print axioms Tile.Construction.Arm.TightBox.tdmRoute_t
