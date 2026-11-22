/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Out.OutgoingEnvelope

/-! # Tight vertical geometry of the actual TRAVEL source pieces

These bounds concern the unsheared station and keyed-return walks emitted
by SourcePiece.moves. They refine the coarse pass envelope without changing
the carried word, route key, frame or source model.
-/
set_option autoImplicit false
namespace Tile.Construction.Travel.TightZ
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion StringMove NativeFrame
    Engine columnOrigin)
open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)
noncomputable section

/-- The station's actual column translation changes only its x coordinate. -/
theorem travelStation_source_z_tight (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (mode : Tile.Construction.Travel.TrvKey.Mode)
    (c : Fin w.bits.length) (turn : Fin 4) {m : StringMove}
    (hm : m ∈ (SourcePiece.travelStation w p mode c).moves turn) :
    -1 ≤ (ptOf m.1).2.2 ∧ (ptOf m.1).2.2 ≤ 11 := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  have h := Tile.Construction.Transport.PieceBoxStations.travel_station_cell p _ _ hb
  have hz : -1 ≤ b.1 2 ∧ b.1 2 ≤ 11 := ⟨h.2.2.2.2.1,h.2.2.2.2.2⟩
  change -1 ≤ (Position.translate (columnOrigin w.bits.length c.val) b.1) 2 ∧
    (Position.translate (columnOrigin w.bits.length c.val) b.1) 2 ≤ 11
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ c.isLt]
  simpa only [Position.translate, Tile.Checker.TreeStock.pos,
    Pi.add_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_add] using hz



/-- Classify the literal source piece without constructing an occurrence or
replacing its word, route key or liveness witness. -/
private theorem travel_kind_cases (P : SourcePiece)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (mode : Tile.Construction.Travel.TrvKey.Mode)
    (hk : P.context.kind = .travel p mode) :
    (∃ w c, P = SourcePiece.travelStation w p mode c) ∨
      ∃ w key live, P = SourcePiece.travelRoute w p mode key live := by
  cases P <;> simp only [SourcePiece.context] at hk
  case travelStation w p' mode' c =>
    obtain ⟨rfl,rfl⟩ := Tile.Construction.Passes.Out.OutgoingSource.RunKind.travel.inj hk
    exact Or.inl ⟨w,c,rfl⟩
  case travelRoute w p' mode' key live =>
    obtain ⟨rfl,rfl⟩ := Tile.Construction.Passes.Out.OutgoingSource.RunKind.travel.inj hk
    exact Or.inr ⟨w,key,live,rfl⟩
  all_goals cases hk

private theorem leg_place_z (l : Tile.Construction.Chain.RetentionHome.Leg) (i : Int)
    (u : Tile.Construction.Model.Scale.Pt) :
    (l.place i u).2.2 = l.T.2.2 + l.z + l.dz * i + u.2.2 := by
  simp only [Tile.Construction.Chain.RetentionHome.Leg.place,
      Tile.Construction.Chain.RetentionHome.rot_z]
  ring

/-- Literal leg normalization, independent of the carried word or pass. -/
private theorem leg2_z (n : Nat) (i : Int) (u : Tile.Construction.Model.Scale.Pt) :
    ((Tile.Construction.Passes.Out.OutgoingLegs.legAt n (2 : Fin 3) 2).place i u).2.2 = 42 +
        u.2.2 := by
  rw [leg_place_z]
  change 0 + 42 + 0 * i + u.2.2 = _
  ring

private theorem leg9_z (n : Nat) (i : Int) (u : Tile.Construction.Model.Scale.Pt) :
    ((Tile.Construction.Passes.Out.OutgoingLegs.legAt n (2 : Fin 3) 9).place i u).2.2 = 21 +
        u.2.2 := by
  rw [leg_place_z]
  change 0 + 21 + 0 * i + u.2.2 = _
  ring




/-- Both actual leg frames share this sender-block vertical origin. -/
private theorem fr_z (n : Nat) (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
    (bay : Fin 3) (s idx i : Nat) (u : Position 3) :
    ((Tile.Construction.Passes.Out.OutgoingEnvelope.fr n root bay s idx i).place u) 2 =
      (Tile.Construction.Chain.RetentionHome.place n
          (Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender) s (0,0,0)) 2 +
        ((Tile.Construction.Passes.Out.OutgoingLegs.legAt n bay idx).place (i : Int)
            (ptOf u)).2.2 := by
  simp only [Tile.Construction.Passes.Out.OutgoingEnvelope.fr,
      Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place,
    Tile.Construction.Chain.RetentionHome.place_z]
  ring

private theorem at_travel_frame {n : Nat}
    {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    {bay : Fin 3} {s idx i stage : Nat} {P : SourcePiece} {frame : NativeFrame}
    (hseg : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx = .trv stage)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i P.context frame) :
    frame = Tile.Construction.Passes.Out.OutgoingEnvelope.fr n root bay s idx i ∧
      ∃ p mode, P.context.kind = .travel p mode := by
  have hc := hA.2.2.2.2
  rw [hseg] at hc
  obtain ⟨hf,hi,⟨p,hk⟩,hw⟩ := hc
  exact ⟨hf,p,_,hk⟩


/-- The compressed keyed-return walks are the same unsheared source
polylines whose corner boxes are already checked. -/
private theorem tail_walk_points :
    Tile.Construction.Passes.Out.BtermLiftJ.walk (0,2,0)
      (List.ofFn Tile.Construction.Family.SelectKeyedRoute.tailStep) =
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints 0 0 false := by rfl

private theorem lower_walk_points (ph : Tile.Construction.Family.SelectKeyedRoute.Phase) :
    Tile.Construction.Passes.Out.BtermLiftJ.walk (0,8,4)
      (List.ofFn (Tile.Construction.Family.SelectKeyedRoute.lowerStep ph)) =
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.lowerPoints 0 0
        (match ph with | .first => true | .middle => false) := by
  cases ph <;> rfl

private theorem head_walk_points :
    Tile.Construction.Passes.Out.BtermLiftJ.walk (0,8,6)
      (List.ofFn Tile.Construction.Family.SelectKeyedRoute.headStep) =
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints 0 0 := by rfl

private theorem toMove_sh_z (k : Nat) (a : Tile.Construction.Passes.Out.BtermLiftJ.Pt ×
    Tile.Construction.Passes.Out.BtermLiftJ.RT) :
    (ptOf (Tile.Construction.Passes.Out.BtermLiftJ.toMove
        (Tile.Construction.Passes.Out.BtermLiftJ.sh k) a).1).2.2 = a.1.2.2 := by
  simp [Tile.Construction.Passes.Out.BtermLiftJ.toMove,Tile.Construction.Passes.Out.BtermLiftJ.sh,
      Tile.Construction.Passes.Out.BtermLiftJ.P,ptOf]

private theorem headCell_z (k : Nat) :
    (ptOf
        (Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Out.BtermLiftJ.headCell
        k))).2.2 = 0 := by
  simp [Tile.Construction.Passes.Out.BtermLiftJ.headCell,Tile.Construction.Passes.Out.BtermLiftJ.sh,
      Tile.Construction.Passes.Out.BtermLiftJ.P,ptOf]


private theorem tailPiece_z {a : Tile.Construction.Passes.Out.BtermLiftJ.Pt ×
                                Tile.Construction.Passes.Out.BtermLiftJ.RT}
    (ha : a ∈ Tile.Construction.Passes.Out.BtermLiftJ.tailPiece) : -1 ≤ a.1.2.2 ∧ a.1.2.2 ≤ 11 := by
  rcases List.mem_append.mp ha with ha | ha
  · have hc := List.mem_of_mem_drop (List.of_mem_zip ha).1
    rw [tail_walk_points] at hc
    have h := Tile.Construction.Passes.Delay.Cube.tail_box 0 false a.1 hc
    simp only [Tile.Construction.Passes.Delay.Cube.InBox] at h
    omega
  · have he := List.mem_singleton.mp ha
    subst a
    norm_num

private theorem lowerPiece_z (ph : Tile.Construction.Family.SelectKeyedRoute.Phase)
    {a : Tile.Construction.Passes.Out.BtermLiftJ.Pt × Tile.Construction.Passes.Out.BtermLiftJ.RT}
    (ha : a ∈ Tile.Construction.Passes.Out.BtermLiftJ.lowerPiece ph) : -1 ≤ a.1.2.2 ∧ a.1.2.2 ≤
        11 := by
  have hc := (List.of_mem_zip ha).1
  rw [lower_walk_points ph] at hc
  have h := Tile.Construction.Passes.Delay.Cube.lower_box 0 _ a.1 hc
  simp only [Tile.Construction.Passes.Delay.Cube.InBox] at h
  omega

private theorem walk_xm_z (k : Nat) (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    {a : Tile.Construction.Passes.Out.BtermLiftJ.Pt}
    (ha : a ∈ Tile.Construction.Passes.Out.BtermLiftJ.walk c
      (List.replicate k Tile.Construction.Family.SelectKeyedRoute.xm)) : a.2.2 = c.2.2 := by
  induction k generalizing c with
  | zero =>
      simp only [List.replicate_zero,Tile.Construction.Passes.Out.BtermLiftJ.walk,
          List.mem_singleton] at ha
      subst a
      rfl
  | succ k ih =>
      simp only [List.replicate_succ,Tile.Construction.Passes.Out.BtermLiftJ.walk,List.mem_cons]
          at ha
      rcases ha with rfl | ha
      · rfl
      · have h := ih (Tile.Construction.Passes.Out.BtermLiftJ.mv c
          Tile.Construction.Family.SelectKeyedRoute.xm) ha
        simpa [Tile.Construction.Passes.Out.BtermLiftJ.mv,
            Tile.Construction.Passes.Out.BtermLiftJ.dv,Tile.Construction.Family.SelectKeyedRoute.xm]
            using h

private theorem westPiece_z {a : Tile.Construction.Passes.Out.BtermLiftJ.Pt ×
                                Tile.Construction.Passes.Out.BtermLiftJ.RT}
    (ha : a ∈ Tile.Construction.Passes.Out.BtermLiftJ.westPiece) : -1 ≤ a.1.2.2 ∧ a.1.2.2 ≤ 11 := by
  have hc := (List.of_mem_zip ha).1
  have h := walk_xm_z 29 (-2,8,5) hc
  change a.1.2.2 = 5 at h
  omega

private theorem segPiece_z (ph : Tile.Construction.Family.SelectKeyedRoute.Phase)
    {a : Tile.Construction.Passes.Out.BtermLiftJ.Pt × Tile.Construction.Passes.Out.BtermLiftJ.RT}
    (ha : a ∈ Tile.Construction.Passes.Out.BtermLiftJ.segPiece ph) : -1 ≤ a.1.2.2 ∧ a.1.2.2 ≤
        11 := by
  simp only [Tile.Construction.Passes.Out.BtermLiftJ.segPiece,List.mem_append,List.mem_singleton]
      at ha
  rcases ha with (ha | ha) | rfl
  · exact lowerPiece_z ph ha
  · exact westPiece_z ha
  · norm_num

private theorem headPiece_z {a : Tile.Construction.Passes.Out.BtermLiftJ.Pt ×
                                Tile.Construction.Passes.Out.BtermLiftJ.RT}
    (ha : a ∈ Tile.Construction.Passes.Out.BtermLiftJ.headPiece) : -1 ≤ a.1.2.2 ∧ a.1.2.2 ≤ 11 := by
  have hc := (List.of_mem_zip ha).1
  rw [head_walk_points] at hc
  have h := Tile.Construction.Passes.Delay.Cube.head_box 0 a.1 hc
  simp only [Tile.Construction.Passes.Delay.Cube.InBox] at h
  omega

/-- Any number of middle blocks is handled by the checked segment-membership
induction. The source shifts change x only. -/
theorem bodyM_source_z_tight (k : Nat) {m : Position 3 ×
    Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 Tile.Construction.Family.SelectKeyedRoute.Port}
    (hm : m ∈ Tile.Construction.Passes.Out.BtermLiftJ.bodyM k) :
    -1 ≤ (ptOf m.1).2.2 ∧ (ptOf m.1).2.2 ≤ 11 := by
  simp only [Tile.Construction.Passes.Out.BtermLiftJ.bodyM,List.mem_append] at hm
  rcases hm with hm | hm | hm | hm
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    simpa only [toMove_sh_z] using tailPiece_z ha
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    simpa only [toMove_sh_z] using segPiece_z .first ha
  · obtain ⟨j,hj,hjk,a,ha,rfl⟩ := Tile.Construction.Transport.PieceBoxRoutes.mem_segsM hm
    simpa only [toMove_sh_z] using segPiece_z .middle ha
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    simpa only [toMove_sh_z] using headPiece_z ha

/-- The actual unsheared keyed TRAVEL route has the same tight band for
arbitrary carried words and keys, including its reset-tail head. -/
theorem travelRoute_source_z_tight (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState (.travel mode) w.bits) =
        some (.live key))
    (turn : Fin 4) {m : StringMove}
    (hm : m ∈ (SourcePiece.travelRoute w p mode key live).moves turn) :
    -1 ≤ (ptOf m.1).2.2 ∧ (ptOf m.1).2.2 ≤ 11 := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  simp only [Tile.Construction.Travel.J.trvRoute,Tile.Construction.Travel.J.outRouteRL,
      List.map_cons,List.mem_cons,
    List.map_map] at ha
  rcases ha with rfl | ha
  · change -1 ≤ (ptOf (Tile.Construction.Passes.Out.BtermLiftJ.P
        (Tile.Construction.Passes.Out.BtermLiftJ.headCell (w.bits.length - 1)))).2.2 ∧
        (ptOf
            (Tile.Construction.Passes.Out.BtermLiftJ.P
            (Tile.Construction.Passes.Out.BtermLiftJ.headCell (w.bits.length - 1)))).2.2 ≤ 11
    rw [headCell_z]
    omega
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact bodyM_source_z_tight _ hb

private theorem travelPiece_source_z_tight (P : SourcePiece)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (mode : Tile.Construction.Travel.TrvKey.Mode)
    (hk : P.context.kind = .travel p mode) (turn : Fin 4) {m : StringMove}
    (hm : m ∈ P.moves turn) : -1 ≤ (ptOf m.1).2.2 ∧ (ptOf m.1).2.2 ≤ 11 := by
  rcases travel_kind_cases P p mode hk with ⟨w,c,rfl⟩ | ⟨w,key,live,rfl⟩
  · exact travelStation_source_z_tight w p mode c turn hm
  · exact travelRoute_source_z_tight w p mode key live turn hm

/-- The actual source pieces in chain3 legs2 and9 occupy disjoint vertical
bands. Both frames are the literal frames supplied by the same At invariant. -/
theorem at_leg2_leg9_disjoint {n : Nat}
    {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    {s i j : Nat} {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root (2 : Fin 3) s 2 i P.context f)
    (hB : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root (2 : Fin 3) s 9 j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by
  obtain ⟨hf,p,mode,hkind⟩ := at_travel_frame (stage := 0) rfl hA
  obtain ⟨hg,q,mode',hkind'⟩ := at_travel_frame (stage := 3) rfl hB
  have hza := travelPiece_source_z_tight P p mode hkind f.turn ha
  have hzb := travelPiece_source_z_tight Q q mode' hkind' g.turn hb
  intro he
  have hz := congrArg (fun v : Position 3 => v 2) he
  rw [hf,hg,fr_z,fr_z,leg2_z,leg9_z] at hz
  omega

#print axioms travelStation_source_z_tight
#print axioms leg2_z
#print axioms leg9_z
#print axioms bodyM_source_z_tight
#print axioms travelRoute_source_z_tight
#print axioms at_leg2_leg9_disjoint
#check @at_leg2_leg9_disjoint
end
end Tile.Construction.Travel.TightZ
