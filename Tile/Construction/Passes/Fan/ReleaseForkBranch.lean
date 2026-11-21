/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.ReleaseTailPrefix

@[expose] public section


/-! The first release fork has two source-native potential receivers. This is
the PendingRoute boundary, before any of the later gate rows. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseForkBranch

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

theorem polyline_cons_cons_pos (a b : Pt) (rest : List Pt) :
    0 < (polyline (a :: b :: rest)).length := by
  rw [polyline]
  simp

def lowerFirstIndex : Fin (lowerPoints true 31).length :=
  ⟨0, polyline_cons_cons_pos _ _ _⟩
def headFirstIndex : Fin (headPoints (-1)).length :=
  ⟨0, polyline_cons_cons_pos _ _ _⟩

/-- Both branches are exposed by the source's physical fork tile. -/
theorem fork_lower_face (p : Parity) :
    tailForkTile p zm = some (.route p (.lowerStart true)) := by
  cases p <;> decide

/-- The lower route begins one cell beneath the fork. -/
theorem lowerFirst_receiver (p : Parity) :
    roleTile p (.lowerFirst lowerFirstIndex) zp =
      some (.route p (.lowerStart true)) := by
  cases p <;> decide

/-- The reusable head role can also receive immediately above the fork.
Its source placement is later translated, but its physical six-face tile is
already present in the canonical local stock. -/
theorem headFirst_receiver (p : Parity) :
    roleTile p (.head headFirstIndex) zm =
      some (.route p .upperStart) := by
  cases p <;> decide

#print axioms lowerFirst_receiver
#print axioms headFirst_receiver

end Tile.Construction.Passes.Fan.ReleaseForkBranch
