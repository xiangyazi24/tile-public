/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.TemplateTables
public import Tile.Construction.Passes.Fup.IdentityTiles
import all Tile.Construction.Passes.Fup.TemplateTables
import all Tile.Construction.Passes.Fup.IdentityTiles

@[expose] public section

/-!
# The FUP pass-`0` route walks at the identity transition

`Tile.Construction.Passes.Fup.TemplateTables.walkT` walks a route on its typed placements; at every
step it reads the receiving face of the label handed on (`dirFL`).  For a transition-private label
`prv p s b l` that face is found in the station of shape `(p, b, written s b)`, which reads the
LIFT_1 transition table.  A FUP station is at the copy driver's state `idS`, which writes the bit it
reads (`Tile.Construction.Passes.Fup.IdentityTiles.written_idS`), so on its labels the face is the
one of the station of shape `(p, b, b)` (`idDir`, `dirFL_eq`).

The placements of the stations, the return prefix, the segments and the head are rebuilt from the
labels `stationLab`, `routeLab` (`idStationP`, ...), and the walks of
`Tile.Construction.Passes.Fup.TemplateTables` are the walks `idWalk` of these placements
(`stationWalkB_eq`, `segWalkB_eq`, `prefixWalkB_eq`, `headWalkB_eq`).  The only contact with the
transition table is the identity law of `idS`.
-/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.IdentityWalk

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace (directions)
open Tile.Construction.Passes.Fup.PieceGenerated
open Tile.Construction.Passes.Fup.Fup
open Tile.Construction.Passes.Lift.Lift1J (Parity dirF searchDir stationL)
open Tile.Construction.Passes.Lift.Lift1RouteJ (dirR TR LoR WR HR)
open Tile.Construction.Passes.Fup.G4Codec (isLaunch)
open Tile.Construction.Passes.Fup.TemplateTables (FLab Pl pl shP par stationP prefixP segP headP
    exitOf
  stepT walkT stationRt segRt prefixRt stationWalkB segWalkB prefixWalkB headWalkB dirFL idS)
open Tile.Construction.Passes.Fup.IdentityTiles (stationLab routeLab stL_eq rtL_eq IdState
  stationLab_state routeLab_state written_idS)

/-! ## The receiving face at the identity transition -/

/-- The receiving face of a label whose state is `idS`: a private label is received as in the
station of shape `(p, b, b)`. -/
def idDir : FLab → Direction 3
  | .inl (.rdr _ _ l) => dirF l
  | .inl (.prv p _ b l) => searchDir p b b l
  | .inr r => dirR r

theorem dirFL_eq (γ : FLab) (h : IdState γ) : dirFL γ = idDir γ := by
  cases γ with
  | inl g =>
    cases g with
    | rdr _ _ l => exact Eq.refl (dirF l)
    | prv p s b l =>
      have hs : s = idS := h
      subst hs
      change searchDir p b (Tile.Construction.Passes.Lift.Lft1Control.written idS b) l =
        searchDir p b b l
      rw [written_idS]
  | inr r => exact Eq.refl (dirR r)

/-! ## The walk -/

/-- A placement whose labels all carry the state `idS`. -/
def IdTile (x : Pl) : Prop := ∀ d γ, x.2 d = some γ → IdState γ

/-- `Tile.Construction.Passes.Fup.TemplateTables.stepT` with the receiving face `idDir`. -/
def idStep (a b : Pl) (d : Direction 3) : Bool :=
  match a.2 d with
  | some γ => !isLaunch γ && decide (idDir γ = d.opposite) && decide (b.2 d.opposite = some γ)
  | none => false

theorem stepT_eq (a b : Pl) (d : Direction 3) (ha : IdTile a) : stepT a b d = idStep a b d := by
  unfold stepT idStep
  cases h : a.2 d with
  | none => exact Eq.refl false
  | some γ => simp only [dirFL_eq γ (ha d γ h)]

/-- `Tile.Construction.Passes.Fup.TemplateTables.walkT` with the step `idStep`. -/
def idWalk : List Cell → List Pl → Bool
  | _, [] => true
  | _, [_] => true
  | occupied, a :: b :: rest =>
      decide (cellNbr a.1 (cellDir a.1 b.1) = b.1) && decide (b.1 ∉ occupied) &&
      idStep a b (cellDir a.1 b.1) &&
      ((directions 3).all fun d => decide (d = cellDir a.1 b.1) ||
        decide (cellNbr a.1 d ∈ occupied) || (a.2 d).isNone) &&
      idWalk (a.1 :: occupied) (b :: rest)

theorem walkT_eq : ∀ (occupied : List Cell) (L : List Pl), (∀ x ∈ L, IdTile x) →
    walkT occupied L = idWalk occupied L
  | _, [], _ => by simp only [walkT, idWalk]
  | _, [_], _ => by simp only [walkT, idWalk]
  | occupied, a :: b :: rest, h => by
      have ih := walkT_eq (a.1 :: occupied) (b :: rest)
        (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have hs := stepT_eq a b (cellDir a.1 b.1) (h a (List.mem_cons_self ..))
      simp only [walkT, idWalk, ih, hs]

/-! ## Placements labelled at the identity transition -/

/-- Station `b` of parity `p`. -/
def idStationP (p : Parity) (b : Bool) : List Pl := (stationL p b b).map (pl 0 (stationLab p b))

/-- The return prefix, in the last station's frame. -/
def idPrefixP (p : Parity) : List Pl := (TR.map (pl (-31) (routeLab p))).map (shP 31)

/-- A segment, in its station's frame. -/
def idSegP (p : Parity) (east : Bool) : List Pl :=
  ((LoR east ++ WR).map (pl (-31) (routeLab p))).map (shP 31)

/-- The head, in the westmost station's frame. -/
def idHeadP (p : Parity) : List Pl := (HR.map (pl 1 (routeLab p))).map (shP (-1))

theorem stationP_eq (p : Parity) (b : Bool) : stationP p b = idStationP p b := by
  unfold stationP idStationP
  rw [stL_eq]

theorem prefixP_eq (p : Parity) : prefixP p = idPrefixP p := by
  unfold prefixP idPrefixP
  rw [rtL_eq]

theorem segP_eq (p : Parity) (east : Bool) : segP p east = idSegP p east := by
  unfold segP idSegP
  rw [rtL_eq]

theorem headP_eq (p : Parity) : headP p = idHeadP p := by
  unfold headP idHeadP
  rw [rtL_eq]

/-! ### Every placed label carries the state `idS` -/

/-- All placements of a list carry the state `idS`. -/
def AllId (L : List Pl) : Prop := ∀ x ∈ L, IdTile x

theorem allId_pl {α : Type} (dx : ℤ) (g : α → FLab) (hg : ∀ l, IdState (g l))
    (l : List (Position 3 × Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 α)) :
    AllId (l.map (pl dx g)) := by
  intro x hx d γ h
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp hx
  change (m.2 d).map g = some γ at h
  cases hm : m.2 d with
  | none =>
    rw [hm] at h
    cases h
  | some l' =>
    have h' : some (g l') = some γ := by
      rw [hm] at h
      exact h
    cases h'
    exact hg l'

theorem allId_shP (sx : ℤ) {L : List Pl} (h : AllId L) : AllId (L.map (shP sx)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact h y hy

theorem allId_append {L L' : List Pl} (h : AllId L) (h' : AllId L') : AllId (L ++ L') := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact h' x hx

theorem allId_exitOf {L : List Pl} (h : AllId L) (c : Cell) : AllId (exitOf L c) := by
  intro y hy
  cases L with
  | nil => cases hy
  | cons x L =>
    have hy' : y = (c, x.2) := List.mem_singleton.mp hy
    subst hy'
    exact h x (List.mem_cons_self ..)

theorem allId_stationP (p : Parity) (b : Bool) : AllId (idStationP p b) :=
  allId_pl _ _ (stationLab_state p b) _

theorem allId_prefixP (p : Parity) : AllId (idPrefixP p) :=
  allId_shP _ (allId_pl _ _ (routeLab_state p) _)

theorem allId_segP (p : Parity) (east : Bool) : AllId (idSegP p east) :=
  allId_shP _ (allId_pl _ _ (routeLab_state p) _)

theorem allId_headP (p : Parity) : AllId (idHeadP p) :=
  allId_shP _ (allId_pl _ _ (routeLab_state p) _)

/-! ## The four route walks -/

/-- A station and its exit (`Tile.Construction.Passes.Fup.TemplateTables.stationRt`). -/
def idStationRt (p b final : Bool) : List Pl :=
  idStationP (par p) b ++
    if final then exitOf (idPrefixP (par p)) ((31 : ℤ), (2 : ℤ), (0 : ℤ))
    else exitOf (idStationP (par p) false) ((31 : ℤ), (1 : ℤ), (1 : ℤ))

/-- A segment and its exit (`Tile.Construction.Passes.Fup.TemplateTables.segRt`). -/
def idSegRt (p east final : Bool) : List Pl :=
  idSegP (par p) east ++
    if final then exitOf (idHeadP (par p)) ((-1 : ℤ), (8 : ℤ), (6 : ℤ))
    else exitOf (idSegP (par p) false) ((-1 : ℤ), (8 : ℤ), (4 : ℤ))

/-- The return prefix and its exit (`Tile.Construction.Passes.Fup.TemplateTables.prefixRt`). -/
def idPrefixRt (p : Bool) : List Pl :=
  idPrefixP (par p) ++ exitOf (idSegP (par p) true) ((31 : ℤ), (8 : ℤ), (4 : ℤ))

/-- The walk of a station. -/
def idStationWalk (p b final : Bool) : Bool :=
  idWalk [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))]
    (idStationRt p b final)

/-- The walk of a segment. -/
def idSegWalk (p east final : Bool) : Bool :=
  idWalk [((31 : ℤ), (8 : ℤ), (5 : ℤ)),
      if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))]
    (idSegRt p east final)

/-- The walk of the return prefix. -/
def idPrefixWalk (p : Bool) : Bool :=
  idWalk [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))] (idPrefixRt p)

/-- The walk of the head. -/
def idHeadWalk (p : Bool) : Bool := idWalk [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (idHeadP (par p))

theorem stationRt_eq (p b final : Bool) : stationRt p b final = idStationRt p b final := by
  unfold stationRt idStationRt
  simp only [stationP_eq, prefixP_eq]

theorem segRt_eq (p east final : Bool) : segRt p east final = idSegRt p east final := by
  unfold segRt idSegRt
  simp only [segP_eq, headP_eq]

theorem prefixRt_eq (p : Bool) : prefixRt p = idPrefixRt p := by
  unfold prefixRt idPrefixRt
  simp only [prefixP_eq, segP_eq]

theorem allId_stationRt (p b final : Bool) : AllId (idStationRt p b final) := by
  unfold idStationRt
  cases final
  · exact allId_append (allId_stationP _ _) (allId_exitOf (allId_stationP _ _) _)
  · exact allId_append (allId_stationP _ _) (allId_exitOf (allId_prefixP _) _)

theorem allId_segRt (p east final : Bool) : AllId (idSegRt p east final) := by
  unfold idSegRt
  cases final
  · exact allId_append (allId_segP _ _) (allId_exitOf (allId_segP _ _) _)
  · exact allId_append (allId_segP _ _) (allId_exitOf (allId_headP _) _)

theorem allId_prefixRt (p : Bool) : AllId (idPrefixRt p) :=
  allId_append (allId_prefixP _) (allId_exitOf (allId_segP _ _) _)

/-- **The station walk is the walk at the identity transition.** -/
theorem stationWalkB_eq (p b final : Bool) : stationWalkB p b final = idStationWalk p b final := by
  unfold stationWalkB idStationWalk
  rw [stationRt_eq]
  exact walkT_eq _ _ (allId_stationRt p b final)

/-- **The segment walk is the walk at the identity transition.** -/
theorem segWalkB_eq (p east final : Bool) : segWalkB p east final = idSegWalk p east final := by
  unfold segWalkB idSegWalk
  rw [segRt_eq]
  exact walkT_eq _ _ (allId_segRt p east final)

/-- **The return prefix walk is the walk at the identity transition.** -/
theorem prefixWalkB_eq (p : Bool) : prefixWalkB p = idPrefixWalk p := by
  unfold prefixWalkB idPrefixWalk
  rw [prefixRt_eq]
  exact walkT_eq _ _ (allId_prefixRt p)

/-- **The head walk is the walk at the identity transition.** -/
theorem headWalkB_eq (p : Bool) : headWalkB p = idHeadWalk p := by
  unfold headWalkB idHeadWalk
  rw [headP_eq]
  exact walkT_eq _ _ (allId_headP _)

end Tile.Construction.Passes.Fup.IdentityWalk
