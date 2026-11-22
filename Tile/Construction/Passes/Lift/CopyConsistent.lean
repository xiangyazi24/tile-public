/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Lift.PaintLiftGeom
import Tile.Construction.Intake.DeliveryMoves

/-!
# Distinct positions in the emitted LIFT and COPY passes

Station separation uses the checked shape slabs and their boundary exclusions.
The source route is a prefix of the checked reference route: its trailing LU
stand-in is removed before proving properties of the emitted full pass.
-/
set_option autoImplicit false
namespace Tile.Construction.Passes.Lift.CopyConsistent
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Passes.Lift.Lift1J (Parity Pt Ent ents P3 parentC allShapes)
open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)
open Tile.Construction.Chain.LiftOutBox (sx stations liftSt liftPass)
open Tile.Construction.Passes.Lift.PaintLiftGeom (tabOdd cellOf)
open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion NativeFrame)
noncomputable section

private theorem P3_P (c : Pt) : P3 (P c) = c := rfl

private theorem sx_injective (d : Int) : Function.Injective (sx d) := by
  intro a b h
  apply Prod.ext
  · have hx := congrArg Prod.fst h
    simp only [sx] at hx
    omega
  · have hs := congrArg (fun q : Pt => q.2) h
    exact hs

/-- Generated station cells are exactly the checked annotated shape cells. -/
theorem station_template (p : Parity) (b w : Bool) :
    liftSt (tabOdd p) b w = (ents p b w).map Ent.c := by
  have h := congrArg (List.map cellOf) (Tile.Construction.Passes.Lift.Lift1J.ents_map p b w)
  rw [Tile.Construction.Passes.Lift.PaintLiftGeom.station_cells] at h
  simpa only [List.map_map,Function.comp_def,cellOf,P3_P] using h.symm

/-- Distinct columns cannot share a station cell, including their only
possible common slab boundary. -/
theorem station_columns_disjoint (p : Parity) (b w c v : Bool)
    (a z : Ent) (ha : a ∈ ents p b w) (hz : z ∈ ents p c v)
    (i j : Nat) (hij : i < j) :
    sx (32*(i : Int)) a.c ≠ sx (32*(j : Int)) z.c := by
  obtain ⟨hax,hal,har⟩ := (allShapes p b w).slab a ha
  obtain ⟨hzx,hzl,hzr⟩ := (allShapes p c v).slab z hz
  intro he
  have hx := congrArg Prod.fst he
  have hy := congrArg (fun q : Pt => q.2.1) he
  have hh := congrArg (fun q : Pt => q.2.2) he
  simp only [sx] at hx hy hh
  have hij' : (i : Int) < j := by exact_mod_cast hij
  have hright : a.c.1=31 := by omega
  have hleft : z.c.1= -1 := by omega
  obtain ⟨hboundary,hnot⟩ := hzl hleft
  rcases har hright with haend | haband
  · apply hnot
    apply Prod.ext hleft
    apply Prod.ext
    · have heq : a.c.2.1 = 1 := congrArg (fun q : Pt => q.2.1) haend
      simp only [parentC]
      omega
    · have heq : a.c.2.2 = 0 := congrArg (fun q : Pt => q.2.2) haend
      simp only [parentC]
      omega
  · rcases hboundary with hhigh | hlow <;> omega

/-- Arbitrary station shapes form a list without repeated cells. -/
theorem stations_nodup (p : Parity) (sh : List (Bool × Bool)) (i : Nat) :
    (stations (liftSt (tabOdd p)) i sh).Nodup := by
  induction sh generalizing i with
  | nil => exact List.nodup_nil
  | cons a sh ih =>
    rw [stations]
    apply List.nodup_append.mpr
    refine ⟨?_,ih (i+1),?_⟩
    · rw [station_template]
      exact ((allShapes p a.1 a.2).cells).map (sx_injective _)
    · intro x hx y hy he
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      rw [station_template] at hu
      obtain ⟨en,hen,rfl⟩ := List.mem_map.mp hu
      obtain ⟨k,hik,-,b,w,z,hz,rfl⟩ := Tile.Construction.Chain.LiftOutBox.mem_stations _ _ _ hy
      rw [station_template] at hz
      obtain ⟨zn,hzn,rfl⟩ := List.mem_map.mp hz
      exact station_columns_disjoint p a.1 a.2 b w en zn hen hzn i k (by omega) he

/-- The emitted source route has exactly the reference cells with its
terminal next-pass LU stand-in removed. -/
theorem route_cells_with_lu (n : Nat) :
    (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n).map cellOf ++ [(-1,18,8)] =
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellsR n := by
  have h := congrArg (List.map P3)
    (Tile.Construction.Passes.Lift.Lift1RouteJ.routeM_fst
        (Tile.Construction.Passes.Lift.Lift1J.relabel (fun _ => "")) n)
  rw [Tile.Construction.Passes.Lift.PaintLiftRoute.routeM_relabel] at h
  change (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n).map (fun m => P3 m.1) ++ [(-1,18,8)] =
      _
  simp only [List.map_append,List.map_map,List.map_singleton,Function.comp_def,
    Tile.Construction.Passes.Lift.Lift1J.relabelMove,P3_P] at h
  change (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n).map (fun m => P3 m.1) ++ [(-1,18,8)] =
    (Tile.Construction.Passes.Lift.Lift1RouteJ.cellsR n).map id at h
  rw [List.map_id] at h
  exact h

/-- All cells of a full pass are distinct for any nonempty list of shapes. -/
theorem liftPass_nodup (p : Parity) (sh : List (Bool × Bool)) (hn : 1 ≤ sh.length) :
    (liftPass (tabOdd p) sh).Nodup := by
  have hR := Tile.Construction.Passes.Lift.Lift1RouteJ.cellsR_nodup sh.length hn
  rw [←route_cells_with_lu] at hR
  have hroute := (List.nodup_append.mp hR).1
  rw [liftPass,←Tile.Construction.Passes.Lift.PaintLiftGeom.route_cells (tabOdd p) sh.length hn]
  apply List.nodup_append.mpr
  refine ⟨stations_nodup p sh 0,hroute,?_⟩
  intro a ha r hr he
  obtain ⟨k,-,hkn,b,w,c,hc,rfl⟩ := Tile.Construction.Chain.LiftOutBox.mem_stations _ _ _ ha
  rw [station_template] at hc
  obtain ⟨en,hen,rfl⟩ := List.mem_map.mp hc
  have hrc : r ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.cellsR sh.length := by
    rw [←route_cells_with_lu]
    exact List.mem_append_left _ hr
  apply Tile.Construction.Passes.Lift.Lift1RouteJ.station_route_disjoint p b w en hen sh.length k
      (by omega) r hrc
  have hs : sx (32*(k : Int)) en.c = en.c + Tile.Construction.Passes.Lift.Lift1RouteJ.sh32
      (k : Int) := by
    rcases en.c with ⟨x,y,z⟩
    simp only [sx,Tile.Construction.Passes.Lift.Lift1RouteJ.sh32,Prod.mk_add_mk,add_zero]
  rw [←hs]
  exact he

/-- The emitted LIFT1 whole pass has distinct source positions, on its
original nonempty word and selected native key. -/
theorem lift1_positions_nodup (w : WordVersion) (p : Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1 w.bits)=some key)
    (j : Fin 4) (hw : w.bits ≠ []) :
    (((SourcePiece.lift1 w p key live).moves j).map Prod.fst).Nodup := by
  have h := liftPass_nodup p (Tile.Construction.Passes.Lift.PaintLiftGeom.shapes p
      Tile.Construction.Passes.Lift.Lft1Control.initial w.bits)
    (by rw [Tile.Construction.Passes.Lift.PaintLiftGeom.shapes_length]; exact
            List.length_pos_of_ne_nil hw)
  rw [←Tile.Construction.Passes.Lift.PaintLiftGeom.lift1_pass_cells p key w.bits hw] at h
  have hp : ((Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p key w.bits).map
      Prod.fst).Nodup := by
    apply List.Nodup.of_map P3
    change ((Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p key w.bits).map
        (fun m => P3 m.1)).Nodup at h
    simpa only [List.map_map,Function.comp_def] using h
  simpa only [SourcePiece.moves,List.map_map,Function.comp_def] using hp

/-- Each emitted COPY whole pass has distinct source positions on its exact
word, parity, pass and mode. -/
theorem copy_positions_nodup (w : WordVersion) (p : Parity)
    (pass : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mode : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (j : Fin 4) (hw : w.bits ≠ []) :
    (((SourcePiece.copy w p pass mode).moves j).map Prod.fst).Nodup := by
  have h := liftPass_nodup p (w.bits.map fun b => (b,b))
    (by rw [List.length_map]; exact List.length_pos_of_ne_nil hw)
  rw [←Tile.Construction.Passes.Lift.PaintLiftGeom.copy_pass_cells p pass mode w.bits hw] at h
  have hp : ((Tile.Construction.Passes.Lift.CopyFamily.shearedPass p pass mode w.bits).map
      Prod.fst).Nodup := by
    apply List.Nodup.of_map P3
    change ((Tile.Construction.Passes.Lift.CopyFamily.shearedPass p pass mode w.bits).map
        (fun m => P3 m.1)).Nodup at h
    simpa only [List.map_map,Function.comp_def] using h
  simpa only [SourcePiece.moves,List.map_map,Function.comp_def] using hp

/-- Native placement preserves distinct source positions. -/
theorem placed_positions_nodup (f : NativeFrame) (ms :
    List Tile.Construction.Passes.Out.OutgoingSource.StringMove)
    (h : (ms.map Prod.fst).Nodup) :
    ((Tile.Construction.Intake.DeliveryMoves.placed f ms).map Prod.fst).Nodup := by
  have hf : Function.Injective f.place := by
    intro u v h
    apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
    exact add_left_cancel h
  simpa only [Tile.Construction.Intake.DeliveryMoves.placed,List.map_map,Function.comp_def] using
      h.map hf

/-- The fully rendered and placed LIFT1 source pass has distinct positions. -/
theorem lift1_placed_positions_nodup (w : WordVersion) (p : Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1 w.bits)=some key)
    (f : NativeFrame) (hw : w.bits ≠ []) :
    ((Tile.Construction.Intake.DeliveryMoves.placed f
      ((SourcePiece.lift1 w p key live).moves f.turn)).map Prod.fst).Nodup :=
  placed_positions_nodup f _ (lift1_positions_nodup w p key live f.turn hw)

/-- The fully rendered and placed COPY source pass has distinct positions. -/
theorem copy_placed_positions_nodup (w : WordVersion) (p : Parity)
    (pass : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mode : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (f : NativeFrame) (hw : w.bits ≠ []) :
    ((Tile.Construction.Intake.DeliveryMoves.placed f
      ((SourcePiece.copy w p pass mode).moves f.turn)).map Prod.fst).Nodup :=
  placed_positions_nodup f _ (copy_positions_nodup w p pass mode f.turn hw)

end
end Tile.Construction.Passes.Lift.CopyConsistent

#print axioms Tile.Construction.Passes.Lift.CopyConsistent.stations_nodup
#print axioms Tile.Construction.Passes.Lift.CopyConsistent.liftPass_nodup

#check @Tile.Construction.Passes.Lift.CopyConsistent.lift1_placed_positions_nodup
#check @Tile.Construction.Passes.Lift.CopyConsistent.copy_placed_positions_nodup
#print axioms Tile.Construction.Passes.Lift.CopyConsistent.lift1_placed_positions_nodup
#print axioms Tile.Construction.Passes.Lift.CopyConsistent.copy_placed_positions_nodup
