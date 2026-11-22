/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.StepG
public import Tile.Construction.Passes.Fup.SeamTables
public import Tile.Construction.Passes.Fup.RouteShiftBase
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Passes.Fup.Stock
import all Tile.Construction.Passes.Fup.TypedTables
import all Tile.Construction.Passes.Fup.TypedRows
import all Tile.Construction.Passes.Fup.StepG
import all Tile.Construction.Passes.Fup.StockG
import all Tile.Construction.Passes.Fup.RouteShiftBase
import all Tile.Construction.Passes.Fup.Tables
import all Tile.Construction.Passes.Fup.RouteTables
import all Tile.Construction.Passes.Fup.SeamTables
import all Tile.Construction.Passes.Fup.G4Contact
import all Tile.Construction.Passes.Fup.G4Faces
import all Tile.Construction.Passes.Fup.G4Rows
import all Tile.Construction.Passes.Fup.G4Codec
import all Tile.Construction.Passes.Fup.TypedFamily
import all Init.Data.Bool
import all Init.Data.Repr
import all Init.Prelude
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.List.Basic
import all Init.Data.Zero
import all Init.Data.Array.Basic
import all Init.Data.Cast
import all Init.Data.Array.DecidableEq
import all Init.Data.List.FinRange
import all Init.Data.Int.Basic
import all Init.Data.List.OfFn
import all Init.Data.Fin.Fold
import all Init.Data.Fin.Basic
import all Init.GetElem
import all Init.Core
import all Init.Data.List.Lemmas

@[expose] public section

/-!
# The FUP pass-`0` route checks from the generator (structural)

`fup_stock.fup_pass` builds pass `0` of FUP from the LIFT_1 station at the copy driver's state and
the LIFT_1 keyed route, sheared once.  Their typed generators are
`Tile.Construction.Passes.Lift.Lift1J.stationL` (stations) and
`Tile.Construction.Passes.Lift.Lift1RouteJ.TR`, `LoR`, `WR`, `HR` (route blocks).  The pass-`0`
route tables are these moves, placed in the table's frame, with the row of a tile its first
occurrence in the serial pass (`Tile.Construction.Passes.Fup.TypedTables.rowOf`).

**Placements.**  A route is walked on its typed placements `Pl` (a cell and a typed tile):
`stationP`, `prefixP`, `segP`, `headP`.  Their entries (`ent`: the cell and the row) are the tables
(`stationP_ent`, ...), by `List.map_map` and the definitions; no row is evaluated.

**Receivers** (`Tile.Construction.Passes.Fup.StepG`): for a producing face `d` of a template tile
carrying a non-launch label `γ` received from `d.opposite`, the receivers of its row are exactly the
row of the template tile carrying `γ` on `d.opposite` (`recvG_step`); a blank face has none
(`recvG_blank`).  The stock is read through the generator encoding
(`Tile.Construction.Passes.Fup.StockG.stockR_toList`).

**The walk** (`walkT`): the cells and blockers of `rawRouteCheck`, and at every step the label
handed on (labels only, `stepT`).  `walk_sound` turns it into `rawRouteCheckG stockR`.

**The handoff** (`recvG_handoff`): the head's last tile carries the launch on `zp`; its only
receiver is the next pass's LU tile, a row of pass `1` (the LU input sits on a `zm` face only at the
LU tile, `Tile.Construction.Passes.Fup.G4Faces.lu_face`).
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TemplateTables

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace (directions mem_directions)
open Tile.Construction.Passes.Fup.PieceGenerated
open Tile.Construction.Passes.Fup.Fup
open Tile.Construction.Passes.Fup.Tables
open Tile.Construction.Passes.Fup.RouteTables
open Tile.Construction.Passes.Fup.SeamTables
open Tile.Construction.Passes.Fup.RouteShift
open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)
open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR TR LoR WR HR MoveR)
open Tile.Construction.Passes.Fup.TypedTables (rowOf rowOf_link entOf stationT_mem)
open Tile.Construction.Passes.Fup.TypedRows (launchIdx allT_launch row_lt_of_get route_mem_TR
  route_mem_seg route_mem_HR)
open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles faces)
open Tile.Construction.Passes.Fup.G4Codec (enc0 dec0 isLaunch enc0_spec)
open Tile.Construction.Passes.Fup.G4Rows (tlab c0 c0_cases luLab codeG codeG_base codeG_shift
    codeG_decomp
  codeG_fan bucketG mem_bucketG bucketG_sorted tlab_occ enc0_lu_lt dec0_lu)
open Tile.Construction.Passes.Fup.G4Faces (allT allT_length tlab_eq recvG launch_face lu_face)
open Tile.Construction.Passes.Fup.G4Contact (faces_idx)
open Tile.Construction.Passes.Fup.Check (idx)
open Tile.Construction.Passes.Fup.StockG (stockR_toList)
open Tile.Construction.Passes.Fup.StepG (recvG_step recvG_blank)

/-- Typed tiles. -/
abbrev FTile := Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 FLab

/-! ## Placements -/

/-- A typed tile at a cell. -/
abbrev Pl := Cell × FTile

/-- The table entry of a placement: its cell and the row of its tile. -/
def ent (x : Pl) : Entry := (x.1.1, x.1.2.1, x.1.2.2, rowOf x.2)

/-- A move, its cell shifted by `dx` in `x`, its labels by `g`. -/
def pl {α : Type} (dx : ℤ) (g : α → FLab)
    (m : Position 3 × Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 α) : Pl :=
  ((m.1 0 + dx, m.1 1, m.1 2), relabel g m.2)

/-- A placement shifted by `sx` in `x`. -/
def shP (sx : ℤ) (x : Pl) : Pl := ((x.1.1 + sx, x.1.2), x.2)

/-- The parity of a table (`false` is `e`). -/
def par (p : Bool) : Parity := if p then .odd else .even

/-- Station `b` of parity `p`. -/
def stationP (p : Parity) (b : Bool) : List Pl := (stationL p b b).map (pl 0 (stL p b))

/-- The return prefix (tail and tail fork), in the last station's frame. -/
def prefixP (p : Parity) : List Pl := (TR.map (pl (-31) (rtL p))).map (shP 31)

/-- A segment (lower path and west chain), in its station's frame. -/
def segP (p : Parity) (east : Bool) : List Pl := ((LoR east ++ WR).map (pl (-31) (rtL p))).map
    (shP 31)

/-- The head, in the westmost station's frame. -/
def headP (p : Parity) : List Pl := (HR.map (pl 1 (rtL p))).map (shP (-1))

/-! ### The tables are the placements -/

theorem stationP_ent (p b : Bool) : (stationP (par p) b).map ent = stationTable 0 p b := by
  unfold stationP
  rw [List.map_map]
  cases p <;> cases b <;> rfl

theorem prefixP_ent (p : Bool) : (prefixP (par p)).map ent = prefixTable 0 p := by
  have h : firstTable 0 p = TR.map (entOf (-31) (rtL (par p))) := by cases p <;> rfl
  rw [prefixTable, h, prefixP]
  simp only [List.map_map]
  rfl

theorem segP_ent (p east : Bool) : (segP (par p) east).map ent = segTable 0 p east := by
  have h : (if east then segEastRaw 0 p else segWestRaw 0 p) =
      (LoR east ++ WR).map (entOf (-31) (rtL (par p))) := by
    cases p <;> cases east <;> rfl
  rw [segTable, h, segP]
  simp only [List.map_map]
  rfl

theorem headP_ent (p : Bool) : (headP (par p)).map ent = headTable 0 p := by
  have h : headRaw 0 p = HR.map (entOf 1 (rtL (par p))) := by cases p <;> rfl
  rw [headTable, h, headP]
  simp only [List.map_map]
  rfl

/-! ### Every placed tile is a template -/

/-- Every placed tile of `L` is a template tile. -/
def Tmpl (L : List Pl) : Prop := ∀ x ∈ L, faces x.2 ∈ templates0

theorem stationP_tmpl (p : Parity) (b : Bool) : Tmpl (stationP p b) := by
  intro x hx
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
  exact stationT_mem p b m hm

theorem route_tmpl {p : Parity} {l : List MoveR} (dx sx : ℤ)
    (hl : ∀ m ∈ l, faces (relabel (rtL p) m.2) ∈ templates0) :
    Tmpl ((l.map (pl dx (rtL p))).map (shP sx)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hy
  exact hl m hm

theorem prefixP_tmpl (p : Parity) : Tmpl (prefixP p) :=
  route_tmpl _ _ fun _ hm => route_mem_TR p hm

theorem segP_tmpl (p : Parity) (east : Bool) : Tmpl (segP p east) :=
  route_tmpl _ _ fun _ hm => route_mem_seg p east hm

theorem headP_tmpl (p : Parity) : Tmpl (headP p) :=
  route_tmpl _ _ fun _ hm => route_mem_HR p hm

theorem tmpl_append {L L' : List Pl} (h : Tmpl L) (h' : Tmpl L') : Tmpl (L ++ L') := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact h' x hx

/-! ## The link to the stock -/

/-- **A template tile's faces are its row's labels.** -/
theorem tlab_rowOf {t : FTile} (h : faces t ∈ templates0) (d : Direction 3) :
    tlab (rowOf t) (idx d) = t d := by
  unfold tlab
  rw [List.getD_eq_getElem?_getD (l := templates0), rowOf_link t h, Option.getD_some]
  exact faces_idx t d

theorem rowOf_lt {t : FTile} (h : faces t ∈ templates0) : rowOf t < 876 :=
  row_lt_of_get (rowOf_link t h)

theorem stockR_of_recvG {s : ℕ} {d : Direction 3} {l : List ℕ} (h : recvG s (idx d) = l) :
    stockR s d = l.toArray := by
  apply Array.toList_inj.mp
  exact (stockR_toList s d).trans (h.trans (by simp))

/-! ## The walk -/

/-- The label a producing face `d` hands on: received from `d.opposite`, not a launch, and carried
by the next tile on its face `d.opposite`. -/
def stepT (a b : Pl) (d : Direction 3) : Bool :=
  match a.2 d with
  | some γ => !isLaunch γ && decide (dirFL γ = d.opposite) && decide (b.2 d.opposite = some γ)
  | none => false

theorem stepT_spec {a b : Pl} {d : Direction 3} (h : stepT a b d = true) :
    ∃ γ, a.2 d = some γ ∧ isLaunch γ = false ∧ dirFL γ = d.opposite ∧ b.2 d.opposite = some γ := by
  unfold stepT at h
  split at h
  · rename_i γ hγ
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact ⟨γ, hγ, h.1.1, h.1.2, h.2⟩
  · cases h

/-- **One step**: the receivers of the producing face are exactly the next tile's row. -/
theorem stockR_step {a b : Pl} (ha : faces a.2 ∈ templates0) (hb : faces b.2 ∈ templates0)
    {d : Direction 3} (h : stepT a b d = true) : stockR (rowOf a.2) d = #[rowOf b.2] := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := stepT_spec h
  apply stockR_of_recvG
  exact recvG_step (rowOf_lt ha) (rowOf_lt hb) (by rw [tlab_rowOf ha]; exact h1) h2 h3
    (by rw [tlab_rowOf hb]; exact h4)

theorem stockR_none {a : Pl} (ha : faces a.2 ∈ templates0) {d : Direction 3} (h : a.2 d = none) :
    stockR (rowOf a.2) d = #[] := by
  apply stockR_of_recvG
  exact recvG_blank (rowOf_lt ha) (by rw [tlab_rowOf ha]; exact h)

/-- **The walk of a route**: the cells and blockers of `rawRouteCheck`, the label handed on at every
step, and every other face blank or against an occupied cell.  Cells and labels only. -/
def walkT : List Cell → List Pl → Bool
  | _, [] => true
  | _, [_] => true
  | occupied, a :: b :: rest =>
      decide (cellNbr a.1 (cellDir a.1 b.1) = b.1) && decide (b.1 ∉ occupied) &&
      stepT a b (cellDir a.1 b.1) &&
      ((directions 3).all fun d => decide (d = cellDir a.1 b.1) ||
        decide (cellNbr a.1 d ∈ occupied) || (a.2 d).isNone) &&
      walkT (a.1 :: occupied) (b :: rest)

theorem walk_sound : ∀ (occupied : List Cell) (L : List Pl), Tmpl L →
    walkT occupied L = true → rawRouteCheckG stockR occupied (L.map ent) = true
  | _, [], _, _ => rfl
  | _, [_], _, _ => rfl
  | occupied, a :: b :: rest, hm, hw => by
      simp only [walkT, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hw
      obtain ⟨⟨⟨⟨hn, hfree⟩, hs⟩, hall⟩, hrest⟩ := hw
      have ha := hm a (List.mem_cons_self ..)
      have hb := hm b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hstep := stockR_step ha hb hs
      have hrec := walk_sound (a.1 :: occupied) (b :: rest)
        (fun x hx => hm x (List.mem_cons_of_mem _ hx)) hrest
      simp only [List.map_cons] at hrec ⊢
      simp only [rawRouteCheckG, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true]
      refine ⟨⟨⟨⟨hn, hfree⟩, hstep⟩, ?_⟩, hrec⟩
      intro d hd'
      rcases hall d hd' with (h | h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (stockR_none ha (Option.isNone_iff_eq_none.mp h))

/-- **A route check from its walk.** -/
theorem route_of_walk (occupied : List Cell) (L : List Pl) (R : List Entry) (hm : Tmpl L)
    (hR : L.map ent = R) (hw : walkT occupied L = true) : rawRouteCheck occupied R = true := by
  rw [rawRouteCheck_eq, ← hR]
  exact walk_sound occupied L hm hw

/-! ## Exits -/

/-- The exit of a route: the first tile of the next piece `l`, at the cell `c`. -/
def exitOf (l : List Pl) (c : Cell) : List Pl := (l.head?.map fun x => (c, x.2)).toList

theorem exitOf_ent (l : List Pl) (c : Cell) (e : Entry) (h : (l.map ent).head? = some e) :
    (exitOf l c).map ent = [(c.1, c.2.1, c.2.2, e.row)] := by
  cases l with
  | nil => cases h
  | cons x l =>
    have hx : ent x = e := Option.some.inj h
    subst hx
    rfl

theorem exitOf_tmpl {l : List Pl} (hl : Tmpl l) (c : Cell) : Tmpl (exitOf l c) := by
  intro y hy
  cases l with
  | nil => cases hy
  | cons x l =>
    have hy' : y = (c, x.2) := List.mem_singleton.mp hy
    subst hy'
    exact hl x (List.mem_cons_self ..)

/-! ## The pass-`0` route checks -/

/-- A station and its exit: the next station's launch, or (final) the return prefix's first tile. -/
def stationRt (p b final : Bool) : List Pl :=
  stationP (par p) b ++
    if final then exitOf (prefixP (par p)) ((31 : ℤ), (2 : ℤ), (0 : ℤ))
    else exitOf (stationP (par p) false) ((31 : ℤ), (1 : ℤ), (1 : ℤ))

/-- The walk of a station. -/
def stationWalkB (p b final : Bool) : Bool :=
  walkT [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))] (stationRt p b final)

/-- **The pass-`0` station route checks.** -/
theorem station_route0 (p b final : Bool) (hw : stationWalkB p b final = true) :
    rawRouteCheck [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))]
      (stationTable 0 p b ++ [exitTable 0 p final]) = true := by
  refine route_of_walk _ (stationRt p b final) _ ?_ ?_ hw
  · unfold stationRt
    cases final
    · exact tmpl_append (stationP_tmpl _ _) (exitOf_tmpl (stationP_tmpl _ _) _)
    · exact tmpl_append (stationP_tmpl _ _) (exitOf_tmpl (prefixP_tmpl _) _)
  · unfold stationRt
    rw [List.map_append, stationP_ent]
    congr 1
    cases final
    · exact exitOf_ent _ _ ((-1 : ℤ), (1 : ℤ), (1 : ℤ), launchRow 0 p)
        (by rw [stationP_ent]; exact stationTable_head 0 p false)
    · exact exitOf_ent _ _ ((31 : ℤ), (2 : ℤ), (0 : ℤ), resetRow 0 p)
        (by rw [prefixP_ent]; exact prefixTable_head 0 p)

/-- A segment and its exit: the next segment's first tile one pitch west, or (final) the head's. -/
def segRt (p east final : Bool) : List Pl :=
  segP (par p) east ++
    if final then exitOf (headP (par p)) ((-1 : ℤ), (8 : ℤ), (6 : ℤ))
    else exitOf (segP (par p) false) ((-1 : ℤ), (8 : ℤ), (4 : ℤ))

/-- The walk of a segment. -/
def segWalkB (p east final : Bool) : Bool :=
  walkT [((31 : ℤ), (8 : ℤ), (5 : ℤ)),
      if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))]
    (segRt p east final)

/-- **The pass-`0` segment route checks.** -/
theorem seg_route0 (p east final : Bool) (hw : segWalkB p east final = true) :
    rawRouteCheck [((31 : ℤ), (8 : ℤ), (5 : ℤ)),
        if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))]
      (segTable 0 p east ++ [segExit 0 p final]) = true := by
  refine route_of_walk _ (segRt p east final) _ ?_ ?_ hw
  · unfold segRt
    cases final
    · exact tmpl_append (segP_tmpl _ _) (exitOf_tmpl (segP_tmpl _ _) _)
    · exact tmpl_append (segP_tmpl _ _) (exitOf_tmpl (headP_tmpl _) _)
  · unfold segRt
    rw [List.map_append, segP_ent]
    congr 1
    cases final
    · exact exitOf_ent _ _ ((31 : ℤ), (8 : ℤ), (4 : ℤ), segRow 0 p false)
        (by rw [segP_ent]; exact segTable_head 0 p false)
    · exact exitOf_ent _ _ ((-1 : ℤ), (8 : ℤ), (6 : ℤ), headRow 0 p)
        (by rw [headP_ent]; exact headTable_head 0 p)

/-- The return prefix and its exit, the east segment's first tile. -/
def prefixRt (p : Bool) : List Pl :=
  prefixP (par p) ++ exitOf (segP (par p) true) ((31 : ℤ), (8 : ℤ), (4 : ℤ))

/-- The walk of the return prefix. -/
def prefixWalkB (p : Bool) : Bool :=
  walkT [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))] (prefixRt p)

/-- **The pass-`0` return prefix route checks.** -/
theorem prefix_route0 (p : Bool) (hw : prefixWalkB p = true) :
    rawRouteCheck [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))]
      (prefixTable 0 p ++ [prefixExit 0 p]) = true := by
  refine route_of_walk _ (prefixRt p) _
    (tmpl_append (prefixP_tmpl _) (exitOf_tmpl (segP_tmpl _ _) _)) ?_ hw
  unfold prefixRt
  rw [List.map_append, prefixP_ent]
  exact congrArg (prefixTable 0 p ++ ·) (exitOf_ent _ _
      ((31 : ℤ), (8 : ℤ), (4 : ℤ), segRow 0 p true)
    (by rw [segP_ent]; exact segTable_head 0 p true))

/-- The walk of the head. -/
def headWalkB (p : Bool) : Bool := walkT [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (headP (par p))

/-- **The pass-`0` head route checks.** -/
theorem head_route0 (p : Bool) (hw : headWalkB p = true) :
    rawRouteCheck [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (headTable 0 p) = true :=
  route_of_walk _ _ _ (headP_tmpl _) (headP_ent p) hw

/-! ## The handoff to the next pass

The head's last tile carries the launch label on `zp`.  Its code is pass `1`'s code of the LU input,
which sits on a `zm` face only at the LU tile (`lu_face`); so its only receiver is pass `1`'s LU
tile of the flipped parity. -/

theorem launch_zm (q : Parity) :
    ((stationTiles q false)[0]?).map (fun t => t zm) = some (some (luLab q)) := by
  cases q <;> decide +kernel

/-- The LU tile carries the LU input on `zm`. -/
theorem tlab_launch (q : Parity) : tlab (launchIdx q) 4 = some (luLab q) := by
  have h876 : launchIdx q < 876 := by cases q <;> decide
  have hl : launchIdx q < allT.length := by
    rw [allT_length]
    exact h876
  rw [tlab_eq _ _ hl]
  have h := allT_launch q
  rw [List.getElem?_eq_getElem hl] at h
  have h2 := launch_zm q
  rw [← h, Option.map_some] at h2
  rw [← Option.some.inj h2]
  exact faces_idx _ zm

theorem lu_inj (a b : Parity) (h : luLab a = luLab b) : a = b := by
  cases a <;> cases b
  · rfl
  · exfalso
    revert h
    decide
  · exfalso
    revert h
    decide
  · rfl

/-- **The receivers of the launch face**: pass `1`'s LU tile of the flipped parity. -/
theorem recvG_handoff {r : ℕ} (hr : r < 876) {q : Parity} {k : RouteKey}
    (ht : tlab r 5 = some (.inr (q, k, .launch))) : recvG r 5 = [876 + launchIdx q.flip] := by
  have hE := enc0_lu_lt q.flip
  have hc : c0 r 5 = 877 + enc0 (luLab q.flip) := by
    rcases c0_cases r 5 hr with ⟨h0, -⟩ | ⟨x, hx, hl, -, -⟩ | ⟨p', k', hx, hc⟩
    · rw [ht] at h0
      cases h0
    · rw [ht] at hx
      cases hx
      cases hl
    · rw [ht] at hx
      cases hx
      exact hc
  have hlt : launchIdx q.flip < 876 := by cases q <;> decide
  have hlu := tlab_launch q.flip
  have hc0 : c0 (launchIdx q.flip) 4 = enc0 (luLab q.flip) + 1 := by
    rcases c0_cases _ 4 hlt with ⟨h0, -⟩ | ⟨x, hx, -, hc', -⟩ | ⟨p', k', hx, -⟩
    · rw [hlu] at h0
      cases h0
    · rw [hlu] at hx
      cases hx
      exact hc'
    · rw [hlu] at hx
      cases hx
  unfold recvG
  rw [codeG_base r 5 hr, hc, if_neg (by omega)]
  show bucketG 4 _ = _
  apply Tile.Construction.Passes.Fup.G4Rows.eq_of_mem_iff (bucketG_sorted _ _)
      (List.pairwise_singleton _ _)
  intro s
  rw [mem_bucketG, List.mem_singleton]
  constructor
  · rintro ⟨hs, hcs⟩
    by_cases hfan : 7884 ≤ s
    · have hk : s - 7884 < 2 := by omega
      have h := codeG_fan (s - 7884) 4 hk
      rw [show 7884 + (s - 7884) = s by omega] at h
      omega
    · rcases codeG_decomp s 4 (by omega) with ⟨-, h⟩ | ⟨hne, -, h⟩ | ⟨-, -, h, -⟩
      · omega
      · have hm : s % 876 < 876 := Nat.mod_lt _ (by decide)
        rcases c0_cases (s % 876) 4 hm with ⟨-, h'⟩ | ⟨x, hx, hxl, h', hxlt⟩ | ⟨p', k', hx, -⟩
        · exact absurd h' hne
        · have hq : s / 876 = 1 := by omega
          have hxe : enc0 x = enc0 (luLab q.flip) := by omega
          have hx' : x = luLab q.flip := by
            have hs' := (enc0_spec x (tlab_occ _ 4 hm x hx) hxl).2
            rw [← hs', hxe, dec0_lu]
          rw [hx'] at hx
          have hrow : s % 876 = launchIdx q.flip := by
            rcases lu_face _ hm _ hx with h0 | h0
            · rw [h0] at hx
              have he := lu_inj _ _ (Option.some.inj ((tlab_launch .even).symm.trans hx))
              rw [h0, ← he]
              all_goals rfl
            · rw [h0] at hx
              have he := lu_inj _ _ (Option.some.inj ((tlab_launch .odd).symm.trans hx))
              rw [h0, ← he]
              all_goals rfl
          omega
        · exact absurd (launch_face _ 4 hm _ hx rfl).1 (by decide)
      · omega
  · rintro rfl
    refine ⟨by omega, ?_⟩
    have h := codeG_shift 1 (by decide) (launchIdx q.flip) 4 hlt (Or.inl (by decide))
    rw [show 876 * 1 + launchIdx q.flip = 876 + launchIdx q.flip by omega, if_neg (by omega)] at h
    rw [h, hc0]
    all_goals omega

/-- The last step of the handoff, without receiver lookups. -/
def lastStepT (occupied : List Cell) (y : Pl) (c : Cell) : Bool :=
  decide (cellNbr y.1 (cellDir y.1 c) = c) && decide (c ∉ occupied) &&
    (directions 3).all fun d => decide (d = cellDir y.1 c) ||
      decide (cellNbr y.1 d ∈ occupied) || (y.2 d).isNone

/-- One step of `rawRouteCheckG`. -/
def stepPart (R : ℕ → Direction 3 → Array ℕ) (occupied : List Cell) (a b : Entry) : Bool :=
  decide (cellNbr a.cell (cellDir a.cell b.cell) = b.cell) && decide (b.cell ∉ occupied) &&
    decide (R a.row (cellDir a.cell b.cell) = #[b.row]) &&
    ((directions 3).all fun d => decide (d = cellDir a.cell b.cell) ||
      decide (cellNbr a.cell d ∈ occupied) || decide (R a.row d = #[]))

theorem rawRouteCheckG_cons_cons (R : ℕ → Direction 3 → Array ℕ) (occupied : List Cell)
    (a b : Entry) (rest : List Entry) :
    rawRouteCheckG R occupied (a :: b :: rest) =
      (stepPart R occupied a b && rawRouteCheckG R (a.cell :: occupied) (b :: rest)) := rfl

theorem rawRouteCheckG_two (occupied : List Cell) (y : Pl) (x : Entry) (hy : faces y.2 ∈ templates0)
    (h : lastStepT occupied y x.cell = true) (hr : stockR (rowOf y.2) (cellDir y.1 x.cell) =
        #[x.row]) :
    rawRouteCheckG stockR occupied [ent y, x] = true := by
  simp only [lastStepT, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨hn, hfree⟩, hall⟩ := h
  rw [rawRouteCheckG_cons_cons]
  simp only [stepPart, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨hn, hfree⟩, hr⟩, fun d hd => ?_⟩, rfl⟩
  rcases hall d hd with (h | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (stockR_none hy (Option.isNone_iff_eq_none.mp h))

/-- Appending one step to a checked route. -/
theorem rawRouteCheckG_snoc (R : ℕ → Direction 3 → Array ℕ) :
    ∀ (occupied : List Cell) (L : List Entry) (y x : Entry),
      rawRouteCheckG R occupied (L ++ [y]) = true →
      rawRouteCheckG R ((L.map Entry.cell).reverse ++ occupied) [y, x] = true →
      rawRouteCheckG R occupied (L ++ [y, x]) = true
  | _, [], _, _, _, h2 => by simpa using h2
  | occupied, [a], y, x, h1, h2 => by
      show rawRouteCheckG R occupied (a :: y :: [x]) = true
      have h1' : rawRouteCheckG R occupied (a :: [y]) = true := h1
      rw [rawRouteCheckG_cons_cons, Bool.and_eq_true] at h1' ⊢
      refine ⟨h1'.1, ?_⟩
      simpa using h2
  | occupied, a :: b :: L, y, x, h1, h2 => by
      show rawRouteCheckG R occupied (a :: b :: (L ++ [y, x])) = true
      have h1' : rawRouteCheckG R occupied (a :: b :: (L ++ [y])) = true := h1
      rw [rawRouteCheckG_cons_cons, Bool.and_eq_true] at h1' ⊢
      refine ⟨h1'.1, ?_⟩
      exact rawRouteCheckG_snoc R (a.cell :: occupied) (b :: L) y x h1'.2
        (by simpa [List.reverse_cons, List.append_assoc] using h2)

theorem split_last : ∀ (L : List Pl) (y : Pl), L.getLast? = some y → L = L.dropLast ++ [y]
  | [], _, h => by cases h
  | [x], y, h => by
      have hx : x = y := Option.some.inj h
      subst hx
      rfl
  | x :: x' :: L, y, h => by
      have ih := split_last (x' :: L) y h
      show x :: x' :: L = x :: ((x' :: L).dropLast ++ [y])
      rw [← ih]

/-- The handoff facts: the last head tile steps to the next pass's LU cell on `zp`, its other faces
are blank or blocked, and its `zp` face carries the launch of its parity. -/
def handoffB (p : Bool) : Bool :=
  match (headP (par p)).getLast? with
  | some y =>
      lastStepT ((((headP (par p)).dropLast.map Prod.fst).reverse) ++
          [((-1 : ℤ), (8 : ℤ), (5 : ℤ))]) y
          ((-1 : ℤ), (18 : ℤ), (8 : ℤ)) &&
        decide (cellDir y.1 ((-1 : ℤ), (18 : ℤ), (8 : ℤ)) = zp) &&
        decide (y.2 zp = some (Sum.inr (par p, RouteKey.D, LR.launch) : FLab))
  | none => false

theorem launchRow_one (p : Bool) : launchRow 1 (!p) = 876 + launchIdx (par p).flip := by
  cases p <;> rfl

/-- **The pass-`0` handoff checks.** -/
theorem handoff_route0 (p : Bool) (hw : handoffB p = true)
    (hhead : rawRouteCheck [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (headTable 0 p) = true) :
    rawRouteCheck [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (headTable 0 p ++ [nextLU 0 p]) = true := by
  unfold handoffB at hw
  cases hy : (headP (par p)).getLast? with
  | none =>
    rw [hy] at hw
    cases hw
  | some y =>
    rw [hy] at hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨hstep, hdir⟩, hlab⟩ := hw
    have hsplit := split_last _ y hy
    have hymem : y ∈ headP (par p) := by
      rw [hsplit]
      exact List.mem_append_right _ (List.mem_singleton_self y)
    have hyt := headP_tmpl (par p) y hymem
    have hrecv := recvG_handoff (q := par p) (k := RouteKey.D) (rowOf_lt hyt)
      ((tlab_rowOf hyt zp).trans hlab)
    have hr : stockR (rowOf y.2) (cellDir y.1 (nextLU 0 p).cell) = #[(nextLU 0 p).row] := by
      show stockR (rowOf y.2) (cellDir y.1 ((-1 : ℤ), (18 : ℤ), (8 : ℤ))) = #[launchRow 1 (!p)]
      rw [hdir, launchRow_one]
      exact stockR_of_recvG hrecv
    have h1 : rawRouteCheckG stockR [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] ((headP (par p)).map ent) =
        true := by
      rw [headP_ent, ← rawRouteCheck_eq]
      exact hhead
    rw [hsplit, List.map_append, List.map_singleton] at h1
    rw [rawRouteCheck_eq, ← headP_ent, hsplit, List.map_append, List.map_singleton,
        List.append_assoc,
      List.singleton_append]
    apply rawRouteCheckG_snoc _ _ _ _ _ h1
    rw [List.map_map]
    exact rawRouteCheckG_two _ y _ hyt hstep hr

end Tile.Construction.Passes.Fup.TemplateTables
