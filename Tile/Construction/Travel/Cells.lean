/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Tdn.KCells
public import Tile.Construction.Chain.Footprint
public import Tile.Construction.Travel.StepTab
public import Tile.Construction.Travel.OutTab
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated

@[expose] public section

/-!
# The TRAVEL v2 passes by position only

A TRAVEL v2 station (`Tile.Construction.Travel.PackedTables.TemplateGeometry`) is the **unsheared**
station of the TDN cell rule: reader, store column, return column, LO tail, guide and fork
(`Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.flatStationPts p b w`), with read bit `b` and
written bit `w`. The TDN station is the sheared `w = b` instance of the same rule.  Here the station
cells are the polyline through the corners `Rule.flatStationTurns p b w`, and the **position
schedule** `runCells p s w` lists, in placement order, the cells of the pass over the row `w` from
controller state `s`, in the driver frame of `Tile.Construction.Travel.Travel.travelDriver` (the
station with `k` symbols still to read `32 k` west of the origin).  The controller is the TRAVEL v2
Mealy machine: its transitions `Tile.Construction.Travel.PackedTables.stepTab` and its output bit
`Tile.Construction.Travel.PackedTables.outTab`.

Nothing here reads a stock row or a template table.  `R5TravelNumericBridge` proves that the
positions of the numeric pass `travelDriver` are `runCells`.

Also here, with the names they had, so that position-only readers need not import the TRAVEL
stock: `Tile.Construction.Travel.Travel.Parity` (with `idx`, `bnat`),
`Tile.Construction.Travel.ChainTravelBox.legLocal` and
`Tile.Construction.Travel.ChainTravelBox.TightBox`.
-/

set_option autoImplicit false

open Tile.Geometry

namespace Tile.Construction.Travel.Travel

/-- The generation parity of a pass (`trv.py` `pi = "e"`, `"o"`). -/
inductive Parity
  | even
  | odd
  deriving DecidableEq

/-- The table index of a parity. -/
def Parity.idx : Parity → ℕ
  | .even => 0
  | .odd => 1

/-- A bit as `0` or `1`. -/
def bnat (b : Bool) : ℕ := cond b 1 0

end Tile.Construction.Travel.Travel

namespace Tile.Construction.Travel.ChainTravelBox

/-- **The leg frame of a TRAVEL pass of `L` symbols**: the driver frame (last station at
the lattice origin, stations `32` apart towards `-x`) shifted by `32 (L - 1)` along `x`,
so that the first-read station's LU is at `(-1, 1, 1)`. -/
def legLocal (L : ℕ) (q : Position 3) : Tile.Construction.Model.Scale.Pt :=
    (q 0 + 32 * ((L : ℤ) - 1), q 1, q 2)

/-- The tight box of a pass of `L` symbols in the leg frame. -/
def TightBox (L : ℤ) (u : Tile.Construction.Model.Scale.Pt) : Prop :=
  -1 ≤ u.1 ∧ u.1 ≤ 32 * L - 1 ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 20 ∧ 0 ≤ u.2.2 ∧ u.2.2 ≤ 7

end Tile.Construction.Travel.ChainTravelBox

namespace Tile.Construction.Travel.Cells

open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell cellPos cellPos_zero cellPos_one
  cellPos_two)
open Tile.Construction.Passes.Tdn.TDNKGenerated
open Tile.Construction.Travel.Travel (Parity bnat)
open Tile.Geometry.Segments (polyline pieceBoxes covers_polyline InReg region_of_covers)

/-! ## The station -/

/-- **The cells of a TRAVEL station** of parity `p` reading `b` and writing `w`, station frame
(LU at `(-1, 1, 1)`, fork at `(31, 1, 0)`). -/
def stationCells (p b w : Bool) : List Cell := polyline (Rule.flatStationTurns p b w)

/-- **The station box**: every cell lies in `[-1, 31] × [-1, 20] × [0, 7]`, read off the
corners. -/
theorem stationCells_box (p b w : Bool) :
    ∀ c ∈ stationCells p b w,
      -1 ≤ c.1 ∧ c.1 ≤ 31 ∧ -1 ≤ c.2.1 ∧ c.2.1 ≤ 20 ∧ 0 ≤ c.2.2 ∧ c.2.2 ≤ 7 := by
  intro c hc
  have h := region_of_covers (covers_polyline (Rule.flatStationTurns p b w))
    (x0 := -1) (x1 := 31) (y0 := -1) (y1 := 20) (z0 := 0) (z1 := 7)
    (by cases p <;> cases b <;> cases w <;> decide +kernel) c hc
  unfold InReg at h
  exact h

/-! ## The controller -/

/-- The number of states of the TRAVEL v2 controller. -/
abbrev nStates : ℕ := 516

/-- The transition of the controller (`Tile.Construction.Travel.Travel.step`). -/
noncomputable def step (s : Fin nStates) (b : Bool) : Fin nStates :=
  ⟨Nat.mod (Tile.Construction.Travel.PackedTables.stepTab.get (Nat.add (Nat.mul 2 s.val) (bnat b)))
      nStates,
    Nat.mod_lt _ (by decide)⟩

/-- The bit the station of state `s` writes when it reads `b` (the Mealy output). -/
noncomputable def written (s : Fin nStates) (b : Bool) : Bool :=
  decide (Tile.Construction.Travel.PackedTables.outTab.get (2 * s.val + bnat b) ≠ 0)

/-! ## The position schedule -/

/-- A station cell of the station with `k` symbols still to read (driver frame). -/
def stationAt (k : ℕ) (c : Cell) : Position 3 := cellPos (c.1 - 32 * (k : ℤ), c.2.1, c.2.2)

/-- **The position schedule of a TRAVEL pass** at parity `p` from state `s` over the row `w`:
the stations in reading order, each at its origin. -/
noncomputable def runCells (p : Bool) : Fin nStates → List Bool → List (Position 3)
  | _, [] => []
  | s, b :: w => (stationCells p b (written s b)).map (stationAt w.length) ++
      runCells p (step s b) w

/-- **Every cell of the pass lies in the tight box of its leg frame**:
`[-1, 32L - 1] × [-1, 20] × [0, 7]`, `L = |w|`. -/
theorem runCells_tight (p : Bool) :
    ∀ (s : Fin nStates) (w : List Bool), ∀ q ∈ runCells p s w,
      Tile.Construction.Travel.ChainTravelBox.TightBox w.length
          (Tile.Construction.Travel.ChainTravelBox.legLocal w.length q)
  | _, [] => by simp [runCells]
  | s, b :: w => by
    intro q hq
    simp only [runCells, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨c, hc, rfl⟩ | hq
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := stationCells_box p b (written s b) c hc
      simp only [Tile.Construction.Travel.ChainTravelBox.TightBox,
          Tile.Construction.Travel.ChainTravelBox.legLocal, stationAt, cellPos_zero,
        cellPos_one, cellPos_two, List.length_cons, Nat.cast_add, Nat.cast_one]
      omega
    · have h := runCells_tight p (step s b) w q hq
      simp only [Tile.Construction.Travel.ChainTravelBox.TightBox,
          Tile.Construction.Travel.ChainTravelBox.legLocal, List.length_cons,
        Nat.cast_add, Nat.cast_one] at h ⊢
      omega

/-- **Every cell of a pass of `Lz n` symbols lies in `stdBox n`** of its leg frame. -/
theorem runCells_stdBox (n : ℕ) (p : Bool) (s : Fin nStates) (w : List Bool)
    (hL : (w.length : ℤ) = Tile.Construction.Chain.RetentionHome.Lz n) (q : Position 3)
        (hq : q ∈ runCells p s w) :
    Tile.Construction.Chain.Footprint.stdBox n (Tile.Construction.Travel.ChainTravelBox.legLocal
        w.length q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := runCells_tight p s w q hq
  unfold Tile.Construction.Chain.Footprint.stdBox
  omega

end Tile.Construction.Travel.Cells
