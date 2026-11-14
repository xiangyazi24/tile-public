/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarFOrientCore
import Tile.Section4.Round3.R5StarLft1LabelDir
import Tile.Section4.U4.DelayDepositLiftBoundary

/-!
# The LIFT_1 tiles are oriented

Every tile of `LiftLft1R5Shear.lift1Family` (sheared stations and sheared keyed routes) is
`OrientedBy RecvL` on its receiving face (`lift1_oriented`), the LIFT_1 relation is functional
(`R5StarLft1LabelDir.recvL_functional`) and frame-safe (`recvL_safe`).  With
`R5StarFOrientCore.framed` this is the within-LIFT_1 outgoing law in every frame: a bond of two
framed LIFT_1 tiles off the first input face joins tiles of one frame, on the partner's input.

`lft_component_stock`: the LFT component of frame `j` is the frozen-frame image of
`LiftCopyR5Family.lftFamily` (LIFT_1 together with the LIFT_2/LIFT_3 copy passes).

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarLft1ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.LiftLft1R5Control (State written)
open Tile.Section4.U4.LiftLft1R5Route (RouteKey routeKeyName)
open Tile.Section4.Round3.R5Lift1J (Ent ents relabel inLab tag recv_in allShapes inFace_some)
open Tile.Section4.Round3.R5Lift1RouteJ (LR EntR allE tagR dirR recvR_in inLabR spellR)
open Tile.Section4.Round3.R5StarLft1StationOrient (strTile strTile_eq face_out face_canon)
open Tile.Section4.Round3.R5StarLft1RouteOrient (rTile face_outR)
open Tile.Section4.Round3.R5StarLft1LabelDir (RecvL recvL_functional)
open Tile.Section4.Round3.R5StarFOrientCore (OrientedBy Functional Safe)
open Tile.Section4.Round3.R5StarTrvComponentOrient (FrameSafe fs_append)

abbrev Parity := Tile.Section4.U4.DelayStructuralControl.Parity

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
    exact Or.inr ⟨p, k, l, R5SpellFaithful.allE_shallow en hen _ l hl, rfl, hd⟩
  · intro e L h he
    change (en.t e).map (spellR p k) = some L at h
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    have ho := face_outR p k en hen e (p, k, l)
      (by simp only [relabel, hl, Option.map_some, tagR]) he
    refine Or.inr ⟨p, k, l, R5SpellFaithful.allE_shallow en hen _ l hl, rfl, ?_⟩
    rw [ho, Direction.opposite_opposite]

/-- **Every LIFT_1 tile is oriented on its receiving face**, which carries a label. -/
theorem lift1_oriented (t : PhysicalTile 3 String) (ht : t ∈ LiftLft1R5Shear.lift1Family.stock) :
    ∃ i, OrientedBy RecvL t i ∧ (t i).isSome = true := by
  rw [LiftLft1R5Shear.lift1Family, Family.stock_union, Finset.mem_union] at ht
  rcases ht with hs | hr
  · obtain ⟨p, s, b, en, hen, rfl⟩ := R5StarLft1StationOrient.mem_station_cases t hs
    exact ⟨en.ind, station_oriented p s b en hen, R5StarLft1StationOrient.in_some p s b en hen⟩
  · obtain ⟨p, k, en, hen, rfl⟩ := R5StarLft1RouteOrient.mem_route_cases t hr
    refine ⟨en.ind, route_oriented p k en hen, ?_⟩
    have h := (Tile.Section4.Round3.R5Lift1RouteJ.faces_all en hen).1
    change ((en.t en.ind).map (spellR p k)).isSome = true
    rw [Option.isSome_map]
    exact h

/-! ## The LIFT_1 relation is functional and frame-safe -/

theorem recvL_fun : Functional RecvL := fun _ _ _ h h' => recvL_functional h h'

theorem keyed_fs (k : RouteKey) (base : String) : FrameSafe (LiftLft1R5Route.keyed k base) := by
  unfold LiftLft1R5Route.keyed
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

theorem launch_fs (p : Parity) (k : RouteKey) : FrameSafe (LiftLft1R5Route.nextLaunch p k) := by
  unfold LiftLft1R5Route.nextLaunch
  cases k
  · exact fs_snoc _ _ '~' 'D' (by decide) (last_append _ _ _ (by decide)) (by decide)
  · exact fs_snoc _ _ '~' 'T' (by decide) (last_append _ _ _ (by decide)) (by decide)

theorem route_fs (p : Parity) (k : RouteKey) (l : LR) (hl : R5SpellFaithful.Shallow l) :
    FrameSafe (spellR p k l) := by
  cases l with
  | resetStart => exact Or.inl (R5StarLft1LabelDir.rst_endsBr p k)
  | launch => exact launch_fs p k
  | shear l' n => exact Or.inl (R5StarLft1LabelDir.shear_endsBr _ n)
  | missing => exact (hl : False).elim
  | _ => exact keyed_fs k _

theorem recvL_safe : Safe RecvL := by
  rintro L d (⟨γ, hγ, rfl, -⟩ | ⟨p, k, l, hl, rfl, -⟩)
  · exact Or.inl (R5StarLft1LabelDir.station_endsBr γ hγ)
  · exact route_fs p k l hl

/-- **Within LIFT_1, in every frame**: a bond between two framed LIFT_1 tiles off the first
tile's input face joins tiles of one frame, on the second tile's input face. -/
theorem lift1_framed {T U : PhysicalTile 3 String} {i i' : Direction 3}
    (hT : OrientedBy RecvL T i) (hU : OrientedBy RecvL U i') (j j' : Fin 4) (e : Direction 3)
    (L : String) (h1 : FrozenFrames.tile j T e = some L)
    (h2 : FrozenFrames.tile j' U e.opposite = some L)
    (he : e ≠ R5StarTrvStationOrient.rot j i) :
    j = j' ∧ e.opposite = R5StarTrvStationOrient.rot j' i' :=
  R5StarFOrientCore.framed recvL_fun recvL_safe hT hU j j' e L h1 h2 he

/-! ## The LFT component -/

theorem lft_component_stock (j : Fin 4) :
    (DelayDepositLiftBoundary.lftComponent j).stock =
      LiftCopyR5Family.lftFamily.stock.image (FrozenFrames.tile j) := by
  rw [DelayDepositLiftBoundary.lftComponent, Family.stock_lift, Family.stock_frame,
    FamilyF0FourStructural.lftTagged, FamilyF0TaggedCore.plainTagged, Family.stock_lift,
    Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro t _
  exact DelayDepositTravelBoundary.plain_frame_tile j t

theorem lift1_mem_lft (t : PhysicalTile 3 String) (ht : t ∈ LiftLft1R5Shear.lift1Family.stock) :
    t ∈ LiftCopyR5Family.lftFamily.stock := by
  rw [LiftCopyR5Family.lftFamily, Family.stock_union]
  exact Finset.mem_union_left _ ht

theorem lift1_mem_component (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ LiftLft1R5Shear.lift1Family.stock) :
    FrozenFrames.tile j t ∈ (DelayDepositLiftBoundary.lftComponent j).stock := by
  rw [lft_component_stock]
  exact Finset.mem_image_of_mem _ (lift1_mem_lft t ht)

end Tile.Section4.Round3.R5StarLft1ComponentOrient

#print axioms Tile.Section4.Round3.R5StarLft1ComponentOrient.lift1_oriented
#print axioms Tile.Section4.Round3.R5StarLft1ComponentOrient.recvL_safe
#print axioms Tile.Section4.Round3.R5StarLft1ComponentOrient.lift1_framed
#print axioms Tile.Section4.Round3.R5StarLft1ComponentOrient.lift1_mem_component
