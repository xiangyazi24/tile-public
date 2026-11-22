/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.FOrientCore
import Tile.Construction.Passes.Lift.Lft1LabelDir
import Tile.Construction.Passes.Delay.DepositLiftBoundary

/-!
# The LIFT_1 tiles are oriented

Every tile of `Tile.Construction.Passes.Lift.Lft1Shear.lift1Family` (sheared stations and sheared
keyed routes) is `OrientedBy RecvL` on its receiving face (`lift1_oriented`), the LIFT_1 relation is
functional (`Tile.Construction.Passes.Lift.Lft1LabelDir.recvL_functional`) and frame-safe
(`recvL_safe`).  With `Tile.Construction.Family.FOrientCore.framed` this is the within-LIFT_1
outgoing law in every frame: a bond of two framed LIFT_1 tiles off the first input face joins tiles
of one frame, on the partner's input.

`lft_component_stock`: the LFT component of frame `j` is the frozen-frame image of
`Tile.Construction.Passes.Lift.CopyFamily.lftFamily` (LIFT_1 together with the LIFT_2/LIFT_3 copy
passes).

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lft1Control (State written)
open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routeKeyName)
open Tile.Construction.Passes.Lift.Lift1J (Ent ents relabel inLab tag recv_in allShapes inFace_some)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE tagR dirR recvR_in inLabR spellR)
open Tile.Construction.Passes.Lift.Lft1StationOrient (strTile strTile_eq face_out face_canon)
open Tile.Construction.Passes.Lift.Lft1RouteOrient (rTile face_outR)
open Tile.Construction.Passes.Lift.Lft1LabelDir (RecvL recvL_functional)
open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)
open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

/-! ## Stations and routes -/

theorem station_oriented (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b (written s b)) : OrientedBy RecvL (strTile p s b en) en.ind := by
  constructor
  · intro L h
    rw [strTile_eq] at h
    obtain ⟨γ, hγ, rfl⟩ := Option.map_eq_some_iff.mp h
    have hin := inFace_some ((allShapes p b (written s b)).ent en hen).1
    have hγ' : γ = tag p s b (inLab en) := by
      simp only [relabel, hin, Option.map_some, Option.some.injEq] at hγ
      exact hγ.symm
    subst hγ'
    exact Or.inl ⟨_, face_canon p s b en hen en.ind _ (by simp only [relabel, hin,
      Option.map_some]), rfl, (recv_in p s b (allShapes p b (written s b)) en hen).2⟩
  · intro e L h he
    rw [strTile_eq] at h
    obtain ⟨γ, hγ, rfl⟩ := Option.map_eq_some_iff.mp h
    have ho := face_out p s b en hen e γ hγ he
    refine Or.inl ⟨γ, face_canon p s b en hen e γ hγ, rfl, ?_⟩
    rw [ho, Direction.opposite_opposite]

theorem route_oriented (p : Parity) (k : RouteKey) (en : EntR) (hen : en ∈ allE) :
    OrientedBy RecvL (rTile p k en) en.ind := by
  constructor
  · intro L h
    change (en.t en.ind).map (spellR p k) = some L at h
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    have hd := (recvR_in p k en hen).2
    have hil : inLabR en = l := by simp only [inLabR, hl, Option.getD_some]
    rw [hil] at hd
    exact Or.inr ⟨p, k, l, Tile.Construction.Passes.Lift.SpellFaithful.allE_shallow en hen _ l hl,
        rfl, hd⟩
  · intro e L h he
    change (en.t e).map (spellR p k) = some L at h
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    have ho := face_outR p k en hen e (p, k, l)
      (by simp only [relabel, hl, Option.map_some, tagR]) he
    refine Or.inr ⟨p, k, l, Tile.Construction.Passes.Lift.SpellFaithful.allE_shallow en hen _ l hl,
        rfl, ?_⟩
    rw [ho, Direction.opposite_opposite]

/-! ## The LIFT_1 relation is functional and frame-safe -/

theorem recvL_fun : Functional RecvL := fun _ _ _ h h' => recvL_functional h h'

theorem keyed_fs (k : RouteKey) (base : String) : FrameSafe
    (Tile.Construction.Passes.Lift.Lft1Route.keyed k base) := by
  unfold Tile.Construction.Passes.Lift.Lft1Route.keyed
  cases k <;> exact fs_append _ _ (by decide) (by decide)

theorem last_append (a c : String) (ch : Char) (hc : c.toList.getLast? = some ch) :
    (a ++ c).toList.getLast? = some ch := by
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

/-- A string ending in a one-character string after a non-`F` character is frame-safe. -/
theorem fs_snoc (x y : String) (c d : Char) (hy : y.toList = [d])
    (hx : x.toList.getLast? = some c) (hc : c ≠ 'F') : FrameSafe (x ++ y) := by
  right
  rw [String.toList_append, hy, List.reverse_append]
  show (d :: x.toList.reverse)[1]? ≠ some 'F'
  have h0 : x.toList.reverse[0]? = some c := by
    rw [← hx, ← List.head?_reverse]
    generalize x.toList.reverse = r
    cases r <;> rfl
  rw [List.getElem?_cons_succ, h0]
  intro h
  exact hc (Option.some.inj h)

theorem launch_fs (p : Parity) (k : RouteKey) : FrameSafe
    (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  unfold Tile.Construction.Passes.Lift.Lft1Route.nextLaunch
  cases k
  · exact fs_snoc _ _ '~' 'D' (by decide) (last_append _ _ _ (by decide)) (by decide)
  · exact fs_snoc _ _ '~' 'T' (by decide) (last_append _ _ _ (by decide)) (by decide)

theorem route_fs (p : Parity) (k : RouteKey) (l : LR)
    (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    FrameSafe (spellR p k l) := by
  cases l with
  | resetStart => exact Or.inl (Tile.Construction.Passes.Lift.Lft1LabelDir.rst_endsBr p k)
  | launch => exact launch_fs p k
  | shear l' n => exact Or.inl (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_endsBr _ n)
  | missing => exact (hl : False).elim
  | _ => exact keyed_fs k _

theorem recvL_safe : Safe RecvL := by
  rintro L d (⟨γ, hγ, rfl, -⟩ | ⟨p, k, l, hl, rfl, -⟩)
  · exact Or.inl (Tile.Construction.Passes.Lift.Lft1LabelDir.station_endsBr γ hγ)
  · exact route_fs p k l hl

/-! ## The LFT component -/

theorem lft_component_stock (j : Fin 4) :
    (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).stock =
      Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock.image
          (Tile.Construction.Frames.Frozen.tile j) := by
  rw [Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent,
      Tile.Construction.Family.Family.stock_lift, Tile.Construction.Family.Family.stock_frame,
    Tile.Construction.Family.F0Four.lftTagged, Tile.Construction.Family.F0TaggedCore.plainTagged,
        Tile.Construction.Family.Family.stock_lift,
    Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro t _
  exact Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile j t

end Tile.Construction.Passes.Lift.Lft1ComponentOrient

#print axioms Tile.Construction.Passes.Lift.Lft1ComponentOrient.recvL_safe
