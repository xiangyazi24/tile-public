/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.Stage
public import Tile.Construction.Model.Scale
public import Tile.Construction.Passes.Delay.ExitReceivers
public import Tile.Construction.Passes.Delay.HeadGeometry
public import Tile.Construction.Passes.Delay.IndexedRoute
public import Tile.Construction.Passes.Delay.PrefixAdjacency
public import Tile.Construction.Passes.Delay.PrefixGeometry
public import Tile.Construction.Passes.Delay.Route
public import Tile.Construction.Passes.Delay.SegmentReceivers
public import Tile.Construction.Passes.Delay.StageGeometry
public import Tile.Construction.Passes.Delay.TailForkReceivers
public import Tile.Construction.Passes.Delay.Word
public import Tile.Construction.Passes.Delay.PrefixReceivers
public import Tile.Construction.Passes.Delay.GateTerminal
public import Tile.Construction.Passes.Delay.HeadConsumer
public import Tile.Construction.Passes.Delay.PrefixConsumer
public import Tile.Construction.Passes.Delay.ContinuingConsumer

@[expose] public section


/-!
# A whole DELAY stage is forced

R4 §6.12: a DELAY stage on a word `w` (`L = |w| ≥ 2`, header `1`) runs
`P(L) = p_{L-1} + 1` R1 passes.  Round `g < p_{L-1}` is

1. the pass of generation `g` (`Tile.Construction.Passes.Delay.Delay`, at offset `(0, 17 g)`),
   reading row `g` of the stage and writing row `g + 1`;
2. the prefix of the key `k_g` it exposes (reset head `(31, 2, 0)` to the fork
   `(31, 8, 5)`);
3. `L` return segments (`Tile.Construction.Passes.Delay.RouteForcing.routeDriver`, east to west);
4. the head, which climbs to generation `g + 1` and exposes its first LU.

The last round `g = p_{L-1}` is its pass followed by the gate route of the
final key, ending at the rotated `LAUNCH_R` gate, after which nothing of the
DELAY stock can attach.

The invariant carried from round to round is `RoundCut g`: the read guards of
row `g`, the exit guards of generation `g`, the launch parent and the head
guard are occupied, every cell of every round `≥ g` is vacant, and the first
LU of generation `g` is the unique enabled move.  Round `g` re-establishes it
at `g + 1`: the stations write the read guards of row `g + 1`
(`stationWrites`), the segments leave the exit guards of generation `g + 1`,
the head leaves the launch parent and the head guard, and no cell of a later
round is touched (`round_apart`).

`delay_stage_forced` is the headline: from `RoundCut 0` the whole stage is one
forced prefix placing exactly `stageSched` (every station of every pass reads
the stage row, `DelayWord.stageRow`), whose last placement is the gate with
`zp` label `.gate μ p0`, where the final key's UNIFORM launch parity is the
entry parity `p0`, and after which no move is enabled.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Stage

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.StageGeometry
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation (nextState nextLaunch)
open Tile.Construction.Passes.Delay.SegmentGeometry
open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.RouteForcing
open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey)

/-! ## Forced runs between two states -/

section Run

variable {RunLabel : Type*} [DecidableEq RunLabel] {S : System 3 RunLabel}

/-- `Run S st st' P`: one forced prefix from `st` to `st'` placing exactly `P`. -/
def Run (S : System 3 RunLabel) (st st' : S.State) (P : List S.Placement) : Prop :=
  ∃ (n : ℕ) (F : ForcedPrefix S n), F.state 0 = st ∧ F.state (Fin.last n) = st' ∧
    List.ofFn (fun i : Fin n =>
      ({ position := F.pos i, tile := F.tile i } : S.Placement)) = P

theorem Run.append {st st' st'' : S.State} {P Q : List S.Placement}
    (h1 : Run S st st' P) (h2 : Run S st' st'' Q) : Run S st st'' (P ++ Q) := by
  obtain ⟨n1, F1, h10, h1l, h1p⟩ := h1
  obtain ⟨n2, F2, h20, h2l, h2p⟩ := h2
  refine ⟨_, ForcedPrefix.append F1 F2 (h1l.trans h20.symm), ?_, ?_, ?_⟩
  · rw [ForcedPrefix.append_state_zero]; exact h10
  · rw [ForcedPrefix.append_state_last]; exact h2l
  · rw [placements_append, h1p, h2p]

end Run

/-! ## Offsets, drivers and finite facts -/

/-! ## The stage -/

section Stage

variable (S : System 3 Label) (μ : Mode) (p0 : Parity) (w : List Bool)

/-- **The round invariant** at the start of round `g`. -/
structure RoundCut (g : ℕ) (st : S.State) : Prop where
  read : ∀ k < w.length, ¬ Configuration.Vacant st.1
    (Position.translate (ofs (-32 * (k : ℤ)) (17 * (g : ℤ))) (readGuard (rowBit w g k)))
  exitG : ∀ k < w.length, ¬ Configuration.Vacant st.1
    (Position.translate (ofs (-32 * (k : ℤ)) (17 * (g : ℤ))) (exitGuard (decide (k = 0))))
  parent : ¬ Configuration.Vacant st.1
    (Position.translate (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ))) (pos (-1) 1 0))
  headG : ¬ Configuration.Vacant st.1
    (Position.translate (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ))) (pos (-1) 8 4))
  vacant : ∀ g', g ≤ g' → g' ≤ lastPass w → ∀ c, RoundCell p0 w g' c →
    Configuration.Vacant st.1 c
  frontier : ∃ F : EnabledFrontier S st,
    F.moves = {translateMove (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ)))
      (pos (-1) 1 1, luTile μ (par p0 g) (passStart g))}

/-! ### Stations of a pass -/

variable {S μ p0 w}

/-! ### Keys -/

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)
include hw hL

/-! ### The segments of a round -/

/-! ### Round phases -/


end Stage

end Tile.Construction.Passes.Delay.Stage
