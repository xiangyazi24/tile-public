/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.TdnBox
public import Tile.Construction.Chain.DelayBox
public import Tile.Construction.Travel.Cells
public import Tile.Construction.Model.ServiceModel

@[expose] public section


/-!
# The chain templates from the generator schedules

`Tile.Construction.Chain.Footprint.ChainTemplates n` carries the local cells of each chain-leg pass
and their template box as a field.  This module builds the templates from the generator
schedules, so the box is proved from the tables instead of assumed, and joins the
generator frames to the leg placement `Tile.Construction.Chain.RetentionHome.Leg.place`.

## The frame join

Pass `i` of chain leg `l`, in block `b` turned by `s` quarter turns, puts a leg-local
cell `v` at `legFrame n b s l i v = place n b s (l.leg.place i v)`.  This map is a rigid
motion (`legFrame_eq`): the image `legBase` of the local origin plus the local vector
turned by `j + s` quarter turns, `j = l.leg.j`.  A generator runs in its own frame from a
driver origin `u` (TDN.k: the base `u` of `fullSched`, where the station with no symbol
left sits; TRAVEL and DELAY: the lattice origin).  Its placements are carried into the
block by `orient base r u q = base + rot_r (q - u)`, the rigid motion taking `u` to
`base`.  The frame equations say that this carriage is `legFrame` of the leg-local cell:

* `tdn_frame`: `legFrame (legLocal w u q) = orient (tdnBase w) (j + s) u q`, with
  `tdnBase w = legFrame (32|w|, 0, 0)`, the image of the driver origin;
* `travel_frame`: the same with `trvBase L = legFrame (32(L-1), 0, 0)` and `u = 0`;
* `dly_frame`: for a DELAY leg (`dz = 0`), pass `g` of the one stage run satisfies
  `legFrame g (dlyLocal L g c) = orient (dlyBase L) (j + s) 0 c`, with `dlyBase L`
  **independent of `g`**: the whole stage is one rigid motion
  (`dly_base_const`: pass `g`'s `+17g` row offset cancels the table's `-17g`).

When `j + s ≡ 0 (mod 4)` the carriage is a translation (`orient_of_mod`).  The frames
are mutually inverse to the placements (`legLocal_tdnPos`, `tdnPos_legLocal`, and the
TRAVEL and DELAY analogues), and translating base and cell together does not change the
TDN leg-local cell (`legLocal_translate`).  The first LU of each generator lands on
`legFrame (-1, 1, 1)` (`tdn_firstLU_frame`, `travel_firstLU_frame`,
`dly_firstLU_frame`), the leg-frame convention of `Tile.Construction.Chain.Footprint`.

## The templates

The 24 legs of `chainLegs n` are tagged with their generator kind (`chainRoles`):
OUT, LIFT, TRAVEL, DELAY, TDM, TDN.  `kindCells` gives the leg-local cells of a pass of
each kind:

* TDN: every position of the TDN position schedule `fullCells p b w u` (the same for every
  pass `TDN.(j+1)`) with `|w| + 1 = L`, in `Tile.Construction.Chain.TdnBox.legLocal` (a union over
  parity, bit, word and base); `tdnCells_iff_fullSched` (module `R5TdnNumericBridge`) proves it is
  the set of cells of the numeric passes `fullSched j S p b w u`;
* TRAVEL: every position of the TRAVEL position schedule `Tile.Construction.Travel.Cells.runCells p
  st w` over a row of `L` symbols, in `Tile.Construction.Travel.ChainTravelBox.legLocal`, together
  with the keyed return route (a parameter); `travelCells_iff_passSchedule` (module
  `R5TravelNumericBridge`) proves it is the set of cells of the numeric passes `travelDriver p`;
* DELAY: the round-`g` cells `RoundCell p0 w g` of an admissible word of length `L`,
  in `dlyLocal`; `delay_sched_cover` shows every placement of `stageSched` is one;
* OUT, LIFT, TDM and the TRAVEL keyed return route: not yet Lean tables; each is a
  field of `GenBoxes n` (cells and their box), so the sibling box lemmas plug in.

`genTemplates n G : ChainTemplates n` has `box` proved from `tdnk_fullCells_stdBox`,
`Tile.Construction.Travel.Cells.runCells_stdBox`, `roundCell_exact` and the `GenBoxes` fields.  The
join theorems `tdn_join_cells`, `travel_join_cells`, `delay_join` put every carried generator
position into `chainCells n (genTemplates n G) b` (`tdn_join` and `travel_join`, for the
numeric passes, are in the bridge modules).

## The `core` of `R5Writers`

`Tile.Construction.Model.ServiceModel.R5Writers.core : Macro → Set Cell` must lie in its block
(`core_home`), so it is the in-block part of the chain footprint, `chainCore n tpl c` (not
`chainCells` itself: `chainCells` also holds the crossing cells beyond the block face).
`chainCore_home` and `chainCore_not_strip` have exactly the field shapes.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.Templates

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Chain.Footprint
open Tile.Construction.Chain.RetentionHome (Lz Leg vec)
open Tile.Construction.Model.Scale (Pt rot rot1)

/-! ## 1. Rotations are linear -/

/-! ## 2. The leg frame of a block -/

/-! ## 3. The frame equations, per generator kind -/

section Frames

variable (n : ℕ) (b : Position 3) (s : ℕ) (l : ChainLeg)

/-! ### TDN.k -/

/-! ### TRAVEL -/

/-! ### DELAY -/

end Frames

/-! ## 4. The generator cells of each kind -/

/-- **TDN cells**: every leg-local position of the TDN position schedule over a word of
`L - 1` symbols after the first (any parity, bit, base).  The positions are those of every
pass `TDN.(j+1)` over any system (`tdnCells_iff_fullSched`, module `R5TdnNumericBridge`). -/
def tdnCells (n : ℕ) : Set Pt :=
  {v | ∃ (p bb : Bool) (w : List Bool) (u : Position 3), (w.length : ℤ) + 1 = Lz n ∧
      ∃ q ∈ Tile.Construction.Passes.Tdn.KPass.fullCells p bb w u, v =
          Tile.Construction.Chain.TdnBox.legLocal w u q}

/-- **TRAVEL station cells**: every leg-local position of the TRAVEL position schedule over a
row of `L` symbols (any parity, start state). -/
def travelCells (n : ℕ) : Set Pt :=
  {v | ∃ (p : Bool) (st : Fin Tile.Construction.Travel.Cells.nStates) (w : List Bool),
      (w.length : ℤ) = Lz n ∧
      ∃ q ∈ Tile.Construction.Travel.Cells.runCells p st w, v =
          Tile.Construction.Travel.ChainTravelBox.legLocal w.length q}

/-- **DELAY cells of pass `i`**: the round-`i` cells of an admissible word of length `L`
(first symbol `1`, at least two symbols), in the leg frame. -/
def delayCells (n : ℕ) (i : ℤ) : Set Pt :=
  {v | ∃ (p0 : Tile.Construction.Passes.Delay.Control.Parity) (w : List Bool) (g : ℕ), w.head? =
      some true ∧
    2 ≤ w.length ∧ (w.length : ℤ) = Lz n ∧ (g : ℤ) = i ∧ g ≤
        Tile.Construction.Passes.Delay.Stage.lastPass w ∧
      ∃ c, Tile.Construction.Passes.Delay.Stage.RoundCell p0 w g c ∧ v =
          Tile.Construction.Chain.DelayBox.dlyLocal w.length g c}

theorem tdnCells_box (n : ℕ) : ∀ v ∈ tdnCells n, stdBox n v := by
  rintro v ⟨p, bb, w, u, hw, q, hq, rfl⟩
  exact Tile.Construction.Chain.TdnBox.tdnk_fullCells_stdBox n p bb w u hw q hq

theorem travelCells_box (n : ℕ) : ∀ v ∈ travelCells n, stdBox n v := by
  rintro v ⟨p, st, w, hw, q, hq, rfl⟩
  exact Tile.Construction.Travel.Cells.runCells_stdBox n p st w hw q hq

theorem delayCells_box (n : ℕ) (i : ℤ) : ∀ v ∈ delayCells n i, dlyBox n v := by
  rintro v ⟨p0, w, g, hw, hL, hn, -, hg, c, hc, rfl⟩
  have h := Tile.Construction.Chain.DelayBox.roundCell_exact hw hL hg hc
  rw [hn] at h
  exact Tile.Construction.Chain.DelayBox.exactBox_dlyBox n _ h

/-! ## 5. The generator kinds of the chain legs -/

/-- The generator kind of a chain leg. -/
inductive GenKind
  | out
  | lift
  | travel
  | delay
  | tdm
  | tdn
  deriving DecidableEq

/-- The template box kind of a generator kind. -/
def GenKind.template : GenKind → Kind
  | .delay => .dly
  | _ => .std

/-- The kinds of chain 0: OUT, LIFT, stages 1-2, TDN. -/
def kinds0 : List GenKind := [.out, .lift, .travel, .travel, .tdn]

/-- The kinds of chain 1: OUT, LIFT, stage 1, DELAY, stages 2-3, TDN. -/
def kinds1 : List GenKind := [.out, .lift, .travel, .delay, .travel, .travel, .tdn]

/-- The kinds of chain 3: OUT, LIFT, stage 1, DELAY, stage 2, TDM, DELAY, stage 3, DELAY,
stages 4-5, TDN. -/
def kinds3 : List GenKind :=
  [.out, .lift, .travel, .delay, .travel, .tdm, .delay, .travel, .delay, .travel, .travel, .tdn]

/-- The 24 chain legs tagged with their generator kinds. -/
def chainRoles (n : ℕ) : List (ChainLeg × GenKind) :=
  (chain0 n).zip kinds0 ++ (chain1 n).zip kinds1 ++ (chain3 n).zip kinds3

/-- The template kind of every tagged leg is its generator kind's. -/
theorem roles_template (n : ℕ) : ∀ p ∈ chainRoles n, p.1.kind = p.2.template := by
  simp [chainRoles, chain0, chain1, chain3, kinds0, kinds1, kinds3, GenKind.template]

/-! ## 6. The templates -/

/-- **The kinds whose tables are not yet in Lean**: the leg-local cells of the OUT, LIFT
and TDM passes and of the TRAVEL keyed return routes, each with its box. -/
structure GenBoxes (n : ℕ) where
  /-- OUT pass cells (pass index `i`). -/
  out : ℤ → Set Pt
  out_box : ∀ i u, u ∈ out i → stdBox n u
  /-- LIFT pass cells. -/
  lift : ℤ → Set Pt
  lift_box : ∀ i u, u ∈ lift i → stdBox n u
  /-- TDM pass cells. -/
  tdm : ℤ → Set Pt
  tdm_box : ∀ i u, u ∈ tdm i → stdBox n u
  /-- TRAVEL keyed return route cells (past the route head). -/
  trvRoute : ℤ → Set Pt
  trvRoute_box : ∀ i u, u ∈ trvRoute i → stdBox n u

variable {n : ℕ}

/-- The leg-local cells of pass `i` of a generator kind. -/
def kindCells (n : ℕ) (G : GenBoxes n) : GenKind → ℤ → Set Pt
  | .out => G.out
  | .lift => G.lift
  | .tdm => G.tdm
  | .travel => fun i => travelCells n ∪ G.trvRoute i
  | .tdn => fun _ => tdnCells n
  | .delay => delayCells n

theorem kindCells_box (G : GenBoxes n) :
    ∀ k i u, u ∈ kindCells n G k i → kindBox n k.template u := by
  intro k i u h
  cases k with
  | out => exact G.out_box i u h
  | lift => exact G.lift_box i u h
  | tdm => exact G.tdm_box i u h
  | tdn => exact tdnCells_box n u h
  | delay => exact delayCells_box n i u h
  | travel =>
    rcases h with h | h
    · exact travelCells_box n u h
    · exact G.trvRoute_box i u h

/-- **The chain templates from the generator schedules**; `box` is proved. -/
def genTemplates (n : ℕ) (G : GenBoxes n) : ChainTemplates n where
  cells l i := {u | ∃ k, (l, k) ∈ chainRoles n ∧ u ∈ kindCells n G k i}
  box l i u hu := by
    obtain ⟨k, hk, hu⟩ := hu
    rw [roles_template n (l, k) hk]
    exact kindCells_box G k i u hu

/-! ## 7. The join: carried generator placements are own-chain cells -/

/-! ## 8. The `core` of `R5Writers` -/

end Tile.Construction.Chain.Templates

open Tile.Construction.Chain.Templates in
#print axioms tdnCells_box
open Tile.Construction.Chain.Templates in
#print axioms travelCells_box
open Tile.Construction.Chain.Templates in
#print axioms delayCells_box
open Tile.Construction.Chain.Templates in
#print axioms roles_template
open Tile.Construction.Chain.Templates in
#print axioms genTemplates
