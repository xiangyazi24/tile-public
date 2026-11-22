/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.Templates
public import Tile.Construction.Chain.TdmBox
public import Tile.Construction.Chain.TrvRouteBox
public import Tile.Construction.Chain.LiftOutBox

@[expose] public section


/-!
# The own-chain templates of an R5 block, every kind from its generator table

`Tile.Construction.Chain.Templates.genTemplates n G` builds `ChainTemplates n` from the TDN.k,
TRAVEL-station and DELAY schedules and takes the other kinds as the fields of
`G : GenBoxes n`.  This file fills those fields from the generator tables:

* OUT: `Tile.Construction.Chain.LiftOutBox.outPassCells` (the BF OUT stations of each certified BF
  table, and the `bterm` return route), boxed by `outTable_pass_stdBox`;
* LIFT: `Tile.Construction.Chain.LiftOutBox.liftPass` (LIFT_1..3, sheared cell tables), boxed by
  `lift_pass_stdBox`;
* TDM: `Tile.Construction.Chain.TdmBox.tdmSched` in `tdmLocal`, boxed by `tdm_pass_stdBox`;
* the TRAVEL keyed route: `Tile.Construction.Chain.TrvRouteBox.routeCells` (the unsheared serial
  route rule), boxed by `routeCells_stdBox`; `R5TravelNumericBridge` proves it is the generated
  route `routeList` of every key and parity (`trvRouteCells_iff_routeList`).

Each cell set is the union over the words of the R5 length `Lz n`, the parities, the
tables and the start states (the same over-approximation as `tdnCells`), so it does
not depend on the pass index.

* **`genBoxes n : GenBoxes n`** and **`chainTemplates n : ChainTemplates n`**: no
  box is a hypothesis any more.
* `chainTemplates_core_home`, `chainTemplates_core_not_strip`: the `core_home` and
  `core_not_strip` fields of `Tile.Construction.Model.ServiceModel.R5Writers` for
  `core := chainCore n (chainTemplates n)`.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.TemplatesAll

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.Construction.Chain.Footprint
open Tile.Construction.Chain.Templates
open Tile.Construction.Chain.RetentionHome (Lz)
open Tile.Construction.Model.Scale (Pt)

/-- OUT cells: every cell of an OUT pass (any certified BF OUT table, parity, word of
`Lz n` symbols). -/
def outCells (n : ℕ) : Set Pt :=
  {c | ∃ (T : Tile.Construction.Select.Select.BFOutTable)
          (_ : T ∈ Tile.Construction.Chain.LiftOutBox.outTables) (odd : Bool)
    (w : List (Bool × Bool)), (w.length : ℤ) = Lz n ∧
      c ∈ Tile.Construction.Chain.LiftOutBox.outPassCells T.base.data odd T.outS w}

/-- LIFT cells: every cell of a LIFT pass over `Lz n` stations. -/
def liftCells (n : ℕ) : Set Pt :=
  {c | ∃ (odd : Bool) (sh : List (Bool × Bool)), (sh.length : ℤ) = Lz n ∧
    c ∈ Tile.Construction.Chain.LiftOutBox.liftPass odd sh}

/-- TDM cells: every cell of a TDM pass over `b :: w`, `|b :: w| = Lz n`. -/
def tdmCells (n : ℕ) : Set Pt :=
  {c | ∃ (p b : Bool) (w : List Bool) (u : Position 3), (w.length : ℤ) + 1 = Lz n ∧
    ∃ q ∈ Tile.Construction.Chain.TdmBox.tdmSched p b w u, c =
        Tile.Construction.Chain.TdmBox.tdmLocal w u q}

/-- TRAVEL keyed-route cells: every cell of a `TRVtdn{k}` route over `Lz n` stations. -/
def trvRouteCells (n : ℕ) : Set Pt :=
  {c | ∃ (k : Tile.Construction.Chain.TrvRouteBox.Key) (p : Tile.Construction.Travel.Travel.Parity)
          (w : List Bool),
    (w.length : ℤ) = Lz n ∧ c ∈ Tile.Construction.Chain.TrvRouteBox.routeCells w.length}

theorem outCells_box (n : ℕ) : ∀ u ∈ outCells n, stdBox n u := by
  rintro u ⟨T, hT, odd, w, hL, hu⟩
  exact Tile.Construction.Chain.LiftOutBox.outTable_pass_stdBox n T hT odd w hL u hu

theorem liftCells_box (n : ℕ) : ∀ u ∈ liftCells n, stdBox n u := by
  rintro u ⟨odd, sh, hL, hu⟩
  exact Tile.Construction.Chain.LiftOutBox.lift_pass_stdBox n odd sh hL u hu

theorem tdmCells_box (n : ℕ) : ∀ u ∈ tdmCells n, stdBox n u := by
  rintro u ⟨p, b, w, v, hL, q, hq, rfl⟩
  exact Tile.Construction.Chain.TdmBox.tdm_pass_stdBox n p b w v hL q hq

theorem trvRouteCells_box (n : ℕ) : ∀ u ∈ trvRouteCells n, stdBox n u := by
  rintro u ⟨_, _, w, hL, hu⟩
  exact Tile.Construction.Chain.TrvRouteBox.routeCells_stdBox n w hL u hu

/-- **All the generator boxes**, from the tables. -/
def genBoxes (n : ℕ) : GenBoxes n where
  out := fun _ => outCells n
  out_box := fun _ u hu => outCells_box n u hu
  lift := fun _ => liftCells n
  lift_box := fun _ u hu => liftCells_box n u hu
  tdm := fun _ => tdmCells n
  tdm_box := fun _ u hu => tdmCells_box n u hu
  trvRoute := fun _ => trvRouteCells n
  trvRoute_box := fun _ u hu => trvRouteCells_box n u hu

/-- **The own-chain templates of an R5 block**, every kind from its generator table. -/
def chainTemplates (n : ℕ) : ChainTemplates n := genTemplates n (genBoxes n)

end Tile.Construction.Chain.TemplatesAll

#print axioms Tile.Construction.Chain.TemplatesAll.genBoxes
#print axioms Tile.Construction.Chain.TemplatesAll.chainTemplates
