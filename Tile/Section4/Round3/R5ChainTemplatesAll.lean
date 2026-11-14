/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainTemplatesGen
public import Tile.Section4.Round3.R5ChainTdmBox
public import Tile.Section4.Round3.R5ChainTrvRouteBox
public import Tile.Section4.Round3.R5ChainLiftOutBox

@[expose] public section


/-!
# The own-chain templates of an R5 block, every kind from its generator table

`R5ChainTemplatesGen.genTemplates n G` builds `ChainTemplates n` from the TDN.k,
TRAVEL-station and DELAY schedules and takes the other kinds as the fields of
`G : GenBoxes n`.  This file fills those fields from the generator tables:

* OUT: `R5ChainLiftOutBox.outPassCells` (the BF OUT stations of each certified BF
  table, and the `bterm` return route), boxed by `outTable_pass_stdBox`;
* LIFT: `R5ChainLiftOutBox.liftPass` (LIFT_1..3, sheared cell tables), boxed by
  `lift_pass_stdBox`;
* TDM: `R5ChainTdmBox.tdmSched` in `tdmLocal`, boxed by `tdm_pass_stdBox`;
* the TRAVEL keyed route: `R5ChainTrvRouteBox.routeList`, boxed by `trv_route_stdBox`.

Each cell set is the union over the words of the R5 length `Lz n`, the parities, the
tables and the start states (the same over-approximation as `tdnCells`), so it does
not depend on the pass index.

* **`genBoxes n : GenBoxes n`** and **`chainTemplates n : ChainTemplates n`**: no
  box is a hypothesis any more.
* `chainTemplates_core_home`, `chainTemplates_core_not_strip`: the `core_home` and
  `core_not_strip` fields of `R5ServiceModel.R5Writers` for
  `core := chainCore n (chainTemplates n)`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainTemplatesAll

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.Section4.Round3 Tile.Section4.Round3.R5ChainFootprint
open Tile.Section4.Round3.R5ChainTemplatesGen
open Tile.Section4.Round3.RetentionR5Home (Lz)
open Tile.Section4.Round3.ScaleR5 (Pt)

/-- OUT cells: every cell of an OUT pass (any certified BF OUT table, parity, word of
`Lz n` symbols). -/
def outCells (n : ℕ) : Set Pt :=
  {c | ∃ (T : PassDriverSelect.BFOutTable) (_ : T ∈ R5ChainLiftOutBox.outTables) (odd : Bool)
    (w : List (Bool × Bool)), (w.length : ℤ) = Lz n ∧
      c ∈ R5ChainLiftOutBox.outPassCells T.base.data odd T.outS w}

/-- LIFT cells: every cell of a LIFT pass over `Lz n` stations. -/
def liftCells (n : ℕ) : Set Pt :=
  {c | ∃ (odd : Bool) (sh : List (Bool × Bool)), (sh.length : ℤ) = Lz n ∧
    c ∈ R5ChainLiftOutBox.liftPass odd sh}

/-- TDM cells: every cell of a TDM pass over `b :: w`, `|b :: w| = Lz n`. -/
def tdmCells (n : ℕ) : Set Pt :=
  {c | ∃ (p b : Bool) (w : List Bool) (u : Position 3), (w.length : ℤ) + 1 = Lz n ∧
    ∃ q ∈ R5ChainTdmBox.tdmSched p b w u, c = R5ChainTdmBox.tdmLocal w u q}

/-- TRAVEL keyed-route cells: every cell of a `TRVtdn{k}` route over `Lz n` stations. -/
def trvRouteCells (n : ℕ) : Set Pt :=
  {c | ∃ (k : R5ChainTrvRouteBox.Key) (p : PassDriverTravel.Parity) (w : List Bool),
    (w.length : ℤ) = Lz n ∧ c ∈ R5ChainTrvRouteBox.routeList (R5ChainTrvRouteBox.pieces k p) w.length}

theorem outCells_box (n : ℕ) : ∀ u ∈ outCells n, stdBox n u := by
  rintro u ⟨T, hT, odd, w, hL, hu⟩
  exact R5ChainLiftOutBox.outTable_pass_stdBox n T hT odd w hL u hu

theorem liftCells_box (n : ℕ) : ∀ u ∈ liftCells n, stdBox n u := by
  rintro u ⟨odd, sh, hL, hu⟩
  exact R5ChainLiftOutBox.lift_pass_stdBox n odd sh hL u hu

theorem tdmCells_box (n : ℕ) : ∀ u ∈ tdmCells n, stdBox n u := by
  rintro u ⟨p, b, w, v, hL, q, hq, rfl⟩
  exact R5ChainTdmBox.tdm_pass_stdBox n p b w v hL q hq

theorem trvRouteCells_box (n : ℕ) : ∀ u ∈ trvRouteCells n, stdBox n u := by
  rintro u ⟨k, p, w, hL, hu⟩
  exact R5ChainTrvRouteBox.trv_route_stdBox n k p w hL u hu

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

open Tile.Section4.Round3.R5ServiceInstallLayout (slice) in
/-- `R5Writers.core_home` for `core := chainCore n (chainTemplates n)`. -/
theorem chainTemplates_core_home (n : ℕ) :
    ∀ c p, p ∈ chainCore n (chainTemplates n) c →
      blockIndex (ReprR5.blockScale n) p = slice.embed c :=
  chainCore_home (chainTemplates n)

end Tile.Section4.Round3.R5ChainTemplatesAll

#print axioms Tile.Section4.Round3.R5ChainTemplatesAll.genBoxes
#print axioms Tile.Section4.Round3.R5ChainTemplatesAll.chainTemplates
#print axioms Tile.Section4.Round3.R5ChainTemplatesAll.chainTemplates_core_home
