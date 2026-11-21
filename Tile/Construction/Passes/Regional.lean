/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Driver
public import Tile.Checker.FiniteSingletonRouteRegional

@[expose] public section


/-!
# A station run with a scoped frontier

The driver obligations, translated route check, and occupancy/vacancy cut are
the same as for `Driver.station_forced`. The entry frontier is asserted only
inside a window. The resulting canonical `WindowRun` records the exact station
schedule and keeps its positions in that window. Its unplaced exit is enabled
and is the only attachment inside the window if its cell lies there.

This theorem constructs one legal chronology. It does not classify arbitrary
interleavings of attachments outside the window.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Driver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Probe.CrossBlock

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace Driver

variable (D : Driver d Label)

/-- The material and local-frontier premises for a station at origin `k`.
The launch is unique only inside `W`; other cells may have enabled moves. -/
structure StationRegionalCut (S : System d Label) (W : Set (Position d))
    (st : S.State) (s : D.State) (b : Bool) (k : ℕ) (final : Bool) : Prop where
  carried : ∀ p ∈ D.carried s b final,
    ¬ Configuration.Vacant st.1 (Position.translate (D.origin k) p)
  parent : ∀ p ∈ D.parent s b final,
    ¬ Configuration.Vacant st.1 (Position.translate (D.origin k) p)
  vacant : ∀ m ∈ D.placed s b k, Configuration.Vacant st.1 m.1
  exitVacant : Configuration.Vacant st.1
    (translateMove (D.origin k) (D.exit s b final)).1
  frontier : ∀ p ∈ W, ∀ t, S.CanAttach st p t ↔
    (p = (translateMove (D.origin k) (D.first s b)).1 ∧
      t = (translateMove (D.origin k) (D.first s b)).2)

end Driver
end Tile.Construction.Passes.Driver
