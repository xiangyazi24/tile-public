/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.ReleaseTailFork
public import Tile.Construction.Passes.Fan.ReleaseCut

@[expose] public section


/-! Source-indexed boundary facts for all three FAN head bays. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadBays

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The three source indices at which the head exposes a gate. -/
def bayForkNat (k : Bay) : Nat :=
  if k = 0 then 49 else if k = 1 then 92 else 135

/-- The head polyline has 136 cells (one closed fact, checked once by the kernel; consumers
rewrite with it instead of letting `decide` unfold the polyline). -/
theorem headPoints_length : (headPoints (-1)).length = 136 := by decide +kernel

theorem bayForkNat_lt (k : Bay) : bayForkNat k < (headPoints (-1)).length := by
  rw [headPoints_length]; unfold bayForkNat; split_ifs <;> omega

def bayForkIndex (k : Bay) : Fin (headPoints (-1)).length :=
  ⟨bayForkNat k, bayForkNat_lt k⟩

/-- Only bays zero and one have a continuing head cell. -/
def continuingBay (k : Fin 2) : Bay := ⟨k.val, by omega⟩

theorem continuing_next_lt (k : Fin 2) :
    (bayForkIndex (continuingBay k)).val + 1 < (headPoints (-1)).length := by
  show bayForkNat (continuingBay k) + 1 < (headPoints (-1)).length
  rw [headPoints_length]
  unfold bayForkNat continuingBay
  fin_cases k <;> first | decide | simp

def bayNextIndex (k : Fin 2) : Fin (headPoints (-1)).length :=
  ⟨(bayForkIndex (continuingBay k)).val + 1, continuing_next_lt k⟩

theorem bay_source_point (k : Bay) :
    point (headPoints (-1)) (bayForkIndex k) =
      (-1, 18, -(1 + 21 * (k.val : Int))) ∧
    forkBay (-1) (point (headPoints (-1)) (bayForkIndex k)) = some k := by
  fin_cases k <;> decide +kernel

theorem continuing_source_point (k : Fin 2) :
    point (headPoints (-1)) (bayNextIndex k) =
      (-1, 18, -(2 + 21 * (k.val : Int))) := by
  fin_cases k <;> decide +kernel

theorem bay_gate_face (p : Parity) (k : Bay) :
    roleTile p (.head (bayForkIndex k)) zp = some (.gateWire p k) := by
  fin_cases k <;> cases p <;> decide +kernel

theorem bay_gate_receiver (p : Parity) (k : Bay) :
    roleTile p (.gate k) zm = some (.gateWire p k) := by
  fin_cases k <;> cases p <;> decide +kernel

theorem continuing_faces (p : Parity) (k : Fin 2) :
    roleTile p (.head (bayForkIndex (continuingBay k))) zm =
        some (.route p (.headEdge (bayForkNat (continuingBay k)))) ∧
    roleTile p (.head (bayNextIndex k)) zp =
        some (.route p (.headEdge (bayForkNat (continuingBay k)))) := by
  fin_cases k <;> cases p <;> decide +kernel

#print axioms bay_source_point
#print axioms continuing_source_point
#print axioms bay_gate_face
#print axioms continuing_faces

end Tile.Construction.Passes.Fan.HeadBays
