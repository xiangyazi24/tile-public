/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarArmConsistent
import Tile.Section4.Round3.R5StarPieceBoxTD
import Tile.Section4.Round3.R5StarPieceBoxStations
import Tile.Section4.Round3.R5StarDeliveryOwnReceiverApart
import Tile.Section4.Round3.G10PaintLiftGeom
import Tile.Section4.Round3.R5ChainLiftOutBox

/-! # Tight per-kind pass boxes of the installed outgoing pieces

`docs/r5-m3-proof.md` §7.2 (P9: same-owner different-bay outgoing prefixes). The checked
`LocalBox` (`R5StarArmConsistent.at_source_local_box`) has height range `[-8, 18]`, too coarse to
separate the three chains of one sender. Here every source cell of pass `i` of leg `idx` is placed
in the box of its segment kind (`TightAt`):

* OUT (CBP slots, extra, BTERM): heights `[-1, 11]`;
* LIFT₁/COPY: the four piece boxes of `R5ChainLiftOutBox.liftPass` (stations, prefix, lower
  segments, head);
* TRAVEL, TDM: heights `≤ 11`; TDN: the standard box;
* repaired DELAY: `x ∈ [-3, 32L+20]`, `y ∈ [-15, 25]`, heights `[-3, 11]`.

The finite checks scan fixed source templates only (station templates of the DELAY, TDM and the
TDM/TDN route blocks, the BTERM blocks); all word lengths stay symbolic.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarArmTightBox
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open R5StarOutgoingEnvelope R5StarOutgoingLegs
open R5StarOutgoingSource (SourcePiece RunContext NativeFrame DelayRun)
open R5StarOutgoingSource.Dispatch (Root)
open Tile.Section4.Round3.R5StarDelayCube (InBox ptOf_translate)
open Tile.Section4.Round3.R5StarOutgoingFrames (ptOf)
open Tile.Section4.Round3.R5StarPieceBoxRoutes (StdBox)
noncomputable section

/-! ## 1. Fixed template heights -/

/-- The DELAY station positions have heights `0…7`. -/
theorem dly_station_z (p : DelayStructuralControl.Parity) (b w : Bool) :
    ∀ q ∈ DelayStructuralPositions.stationPositions p b w, 0 ≤ q 2 ∧ q 2 ≤ 7 := by
  cases p <;> cases b <;> cases w <;> decide +kernel

/-- The TDM station cells have heights `≤ 7`. -/
theorem tdm_station_z (pass : Fin 3) (mode p b : Bool) :
    ∀ q ∈ (R5StarOutgoingSource.tdmStation pass mode p b).map Prod.fst, q 2 ≤ 7 := by
  revert pass; cases mode <;> cases p <;> cases b <;> decide +kernel

/-! ## 2. Boxes -/

/-- The LIFT pass box: the four piece boxes of `liftPass`. -/
def LiftB (L : ℤ) (u : ScaleR5.Pt) : Prop :=
  -3 ≤ u.1 ∧ u.1 ≤ 32 * L ∧
    ((-1 ≤ u.2.1 ∧ u.2.1 ≤ 20 ∧ 0 ≤ u.2.2 ∧ u.2.2 ≤ 10) ∨
     (2 ≤ u.2.1 ∧ u.2.1 ≤ 8 ∧ 0 ≤ u.2.2 ∧ u.2.2 ≤ 5) ∨
     (8 ≤ u.2.1 ∧ u.2.1 ≤ 19 ∧ -1 ≤ u.2.2 ∧ u.2.2 ≤ 16) ∨
     (8 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧ 6 ≤ u.2.2 ∧ u.2.2 ≤ 18))

/-- The tight box of a segment kind, for words of length `L`. -/
def TightSeg (L : ℤ) : Seg → ScaleR5.Pt → Prop
  | .out => InBox (-3) (32 * L) (-1) 25 (-1) 11
  | .lift => LiftB L
  | .trv _ => InBox (-3) (32 * L) (-1) 25 (-8) 11
  | .tdm _ => InBox (-3) (32 * L) (-1) 25 (-8) 11
  | .tdn => StdBox L
  | .dly _ => InBox (-3) (32 * L + 20) (-15) 25 (-3) 11

/-! ## 3. Piece boxes -/

section Pieces
open Tile.Section4.Round3.R5OutBtermLiftJ (P cellsM headCell bodyM routeM routeM_eq routeM_fst)
open R5StarDeliveryOwnReceiverApart (cell_facts)

theorem ptOf_P (c : R5OutBtermLiftJ.Pt) : ptOf (P c) = c := rfl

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

theorem outStation_t (word : R5StarOutgoingSource.WordVersion) (side : Fin 4) (odd : Bool)
    (c : Fin word.bits.length) (trace : R5StarOutgoingSource.OutColumn side odd word.bits c)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.outStation word side odd c trace).moves j) :
    InBox (-3) (32 * (word.bits.length : ℤ)) (-1) 25 (-1) 11 (ptOf m.1) := by
  simp only [SourcePiece.moves] at hm
  obtain ⟨slot, hslot, rfl⟩ := List.mem_map.mp hm
  have hb := R5StarDispatchCube.cbp_slot_box side odd _ _ hslot
  have hc := c.isLt
  rw [ptOf_translate, R5StarOutgoingSource.cbpStationOrigin_eq,
    R5StarDispatchCube.columnOrigin_coords _ _ hc]
  simp only [InBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  omega

theorem outExtra_t (word : R5StarOutgoingSource.WordVersion) (side : Fin 4) (odd : Bool)
    (exit : R5StarOutgoingSource.OutExit word side odd)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.outExtra word side odd exit).moves j) :
    InBox (-3) (32 * (word.bits.length : ℤ)) (-1) 25 (-1) 11 (ptOf m.1) := by
  simp only [SourcePiece.moves, List.mem_singleton] at hm
  subst hm
  have hL := exit.final
  rw [ptOf_translate, R5StarDispatchCube.columnOrigin_coords _ _ (by omega)]
  simp only [InBox, Tile.Checker.TreeStock.pos, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  omega

theorem bterm_t (word : R5StarOutgoingSource.WordVersion) (side : Fin 4) (odd : Bool)
    (exit : R5StarOutgoingSource.OutExit word side odd)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.bterm word side odd exit).moves j) :
    InBox (-3) (32 * (word.bits.length : ℤ)) (-1) 25 (-1) 11 (ptOf m.1) := by
  have hb := R5StarPieceBoxRoutes.bterm_box word side odd exit j hm
  simp only [SourcePiece.moves] at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  have hz := body_z _ hm'
  simp only [StdBox, InBox] at hb ⊢
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hz.1, hz.2⟩

/-- The cells of a LIFT pass lie in the four piece boxes. -/
theorem liftPass_box (odd : Bool) (sh : List (Bool × Bool)) (hn : sh ≠ []) :
    ∀ c ∈ R5ChainLiftOutBox.liftPass odd sh, LiftB (sh.length : ℤ) c := by
  have hn1 : 1 ≤ sh.length := List.length_pos_iff.mpr hn
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨k, -, hk, b, b', c0, h0, rfl⟩ := R5ChainLiftOutBox.mem_stations 0 sh c hc
    have := R5ChainLiftOutBox.of_all (R5ChainLiftOutBox.liftSt_box odd b b') h0
    simp only [LiftB, R5ChainLiftOutBox.sx]; omega
  · rcases R5ChainLiftOutBox.mem_route hc with ⟨c0, h0, rfl⟩ | ⟨c0, h0, rfl⟩ |
        ⟨k, hk, c0, h0, rfl⟩ | ⟨c0, h0, rfl⟩
    · have := R5ChainLiftOutBox.of_all (R5ChainLiftOutBox.liftPre_box odd) h0
      simp only [LiftB, R5ChainLiftOutBox.sx]; omega
    · have := R5ChainLiftOutBox.of_all (R5ChainLiftOutBox.liftSegE_box odd) h0
      simp only [LiftB, R5ChainLiftOutBox.sx]; omega
    · have := R5ChainLiftOutBox.of_all (R5ChainLiftOutBox.liftSegW_box odd) h0
      simp only [LiftB, R5ChainLiftOutBox.sx]; omega
    · have := R5ChainLiftOutBox.of_all (R5ChainLiftOutBox.liftHead_box odd) h0
      simp only [LiftB, R5ChainLiftOutBox.sx]; omega

theorem lift1_t (word : R5StarOutgoingSource.WordVersion) (p : DelayStructuralControl.Parity)
    (key : LiftLft1R5Route.RouteKey)
    (live : LiftLft1R5Shear.finalRouteKey
      (R5StarOutgoingSource.Engine.finalState .lift1 word.bits) = some key)
    (hL : 1 ≤ word.bits.length) (j : Fin 4) {m}
    (hm : m ∈ (SourcePiece.lift1 word p key live).moves j) :
    LiftB (word.bits.length : ℤ) (ptOf m.1) := by
  have hw : word.bits ≠ [] := List.ne_nil_of_length_pos hL
  simp only [SourcePiece.moves] at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  have hc : G10PaintLiftGeom.cellOf m' ∈ R5ChainLiftOutBox.liftPass (G10PaintLiftGeom.tabOdd p)
      (G10PaintLiftGeom.shapes p LiftLft1R5Control.initial word.bits) := by
    rw [← G10PaintLiftGeom.lift1_pass_cells p key word.bits hw]
    exact List.mem_map_of_mem hm'
  have hb := liftPass_box _ _ (by
    intro h
    have := congrArg List.length h
    rw [G10PaintLiftGeom.shapes_length] at this
    exact hw (List.eq_nil_of_length_eq_zero this)) _ hc
  rw [G10PaintLiftGeom.shapes_length] at hb
  exact hb

theorem copy_t (word : R5StarOutgoingSource.WordVersion) (p : DelayStructuralControl.Parity)
    (pass : Fin 2) (mode : Bool) (hL : 1 ≤ word.bits.length) (j : Fin 4) {m}
    (hm : m ∈ (SourcePiece.copy word p pass mode).moves j) :
    LiftB (word.bits.length : ℤ) (ptOf m.1) := by
  have hw : word.bits ≠ [] := List.ne_nil_of_length_pos hL
  simp only [SourcePiece.moves] at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  have hc : G10PaintLiftGeom.cellOf m' ∈ R5ChainLiftOutBox.liftPass (G10PaintLiftGeom.tabOdd p)
      (word.bits.map fun b => (b, b)) := by
    rw [← G10PaintLiftGeom.copy_pass_cells p pass mode word.bits hw]
    exact List.mem_map_of_mem hm'
  have hb := liftPass_box _ _ (by
    intro h
    apply hw
    simpa using h) _ hc
  rw [List.length_map] at hb
  exact hb

theorem travelStation_t (word : R5StarOutgoingSource.WordVersion) (p : DelayStructuralControl.Parity)
    (mode : TravelTrvR5Key.Mode) (c : Fin word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.travelStation word p mode c).moves j) :
    InBox (-3) (32 * (word.bits.length : ℤ)) (-1) 25 (-8) 11 (ptOf m.1) := by
  simp only [SourcePiece.moves, R5StarOutgoingSource.shiftMoves, List.map_map] at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  have h := R5StarPieceBoxStations.travel_station_cell p _ _ hx
  have hc := c.isLt
  show InBox _ _ _ _ _ _ (ptOf (Position.translate _ x.1))
  rw [ptOf_translate, R5StarDispatchCube.columnOrigin_coords _ _ hc]
  simp only [InBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  omega

theorem travelRoute_t (word : R5StarOutgoingSource.WordVersion)
    (p : DelayStructuralControl.Parity) (mode : TravelTrvR5Key.Mode) (key : TravelTrvR5Key.Key)
    (live : TravelTrvR5Control.finalKey
      (R5StarOutgoingSource.Engine.finalState (.travel mode) word.bits) = some (.live key))
    (hL : 1 ≤ word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.travelRoute word p mode key live).moves j) :
    InBox (-3) (32 * (word.bits.length : ℤ)) (-1) 25 (-8) 11 (ptOf m.1) := by
  have hb := R5StarPieceBoxRoutes.travelRoute_box word p mode key live hL j hm
  have hz : (ptOf m.1).2.2 ≤ 11 := by
    simp only [SourcePiece.moves] at hm
    obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
    simp only [R5TravelJ.trvRoute, R5TravelJ.outRouteRL, List.map_cons, List.mem_cons,
      List.map_map] at hm'
    rcases hm' with rfl | hm'
    · show (ptOf (P (headCell _))).2.2 ≤ 11
      rw [ptOf_P]
      exact (cell_facts _ _ (List.mem_append_right _ (List.mem_singleton_self _))).2.1
    · obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'
      exact (body_z _ hm0).2
  simp only [StdBox, InBox] at hb ⊢
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, by omega, hz⟩

theorem tdmStation_t (word : R5StarOutgoingSource.WordVersion) (pass : Fin 3) (mode p : Bool)
    (c : Fin word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.tdmStation word pass mode p c).moves j) :
    InBox (-3) (32 * (word.bits.length : ℤ)) (-1) 25 (-8) 11 (ptOf m.1) := by
  have hb := R5StarPieceBoxTD.tdmStation_box word pass mode p c j hm
  simp only [SourcePiece.moves, R5StarOutgoingSource.shiftMoves, List.map_map] at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  have hz := tdm_station_z pass mode p _ x.1 (List.mem_map_of_mem hx)
  have hc := c.isLt
  have hz' : (ptOf (Position.translate (R5StarOutgoingSource.columnOrigin word.bits.length c.val)
      x.1)).2.2 ≤ 11 := by
    rw [ptOf_translate, R5StarDispatchCube.columnOrigin_coords _ _ hc]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    omega
  simp only [StdBox, InBox] at hb ⊢
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hz'⟩

section Tdn
open R5TdnRouteJ

/-- The fixed TDM/TDN route entries have heights `≤ 11`. -/
theorem ent_z : ∀ e ∈ eT ++ eLo true ++ eLo false ++ eW ++ eH, e.c.2.2 ≤ 11 := by
  decide +kernel

theorem mvS_z {L' : Type} (M : PhysicalTile 3 R5Lift1RouteJ.LR → PhysicalTile 3 L') (i : ℤ)
    (en : EntR) (h : en.c.2.2 ≤ 11) : (ptOf (mvS M (sh32 i) en).1).2.2 ≤ 11 := by
  obtain ⟨⟨a, b, z⟩, t, ind⟩ := en
  change z + 0 ≤ 11
  simpa using h

theorem routeBody_z {L' : Type} (M : PhysicalTile 3 R5Lift1RouteJ.LR → PhysicalTile 3 L')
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

theorem tdmRoute_t (word : R5StarOutgoingSource.WordVersion) (pass : Fin 3) (mode p : Bool)
    (hL : 1 ≤ word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.tdmRoute word pass mode p).moves j) :
    InBox (-3) (32 * (word.bits.length : ℤ)) (-1) 25 (-8) 11 (ptOf m.1) := by
  have hb := R5StarPieceBoxRoutes.tdmRoute_box word pass mode p hL j hm
  simp only [SourcePiece.moves] at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  have hz := routeBody_z _ _ hm'
  simp only [StdBox, InBox] at hb ⊢
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hz⟩

end Pieces

end
end Tile.Section4.Round3.R5StarArmTightBox

#print axioms Tile.Section4.Round3.R5StarArmTightBox.dly_station_z
#print axioms Tile.Section4.Round3.R5StarArmTightBox.tdm_station_z
#print axioms Tile.Section4.Round3.R5StarArmTightBox.ent_z
#print axioms Tile.Section4.Round3.R5StarArmTightBox.bterm_t
#print axioms Tile.Section4.Round3.R5StarArmTightBox.lift1_t
#print axioms Tile.Section4.Round3.R5StarArmTightBox.copy_t
#print axioms Tile.Section4.Round3.R5StarArmTightBox.travelRoute_t
#print axioms Tile.Section4.Round3.R5StarArmTightBox.tdmRoute_t
