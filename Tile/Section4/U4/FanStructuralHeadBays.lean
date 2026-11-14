/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralReleaseTailFork
public import Tile.Section4.U4.FanStructuralReleaseCut

@[expose] public section


/-! Source-indexed boundary facts for all three FAN head bays. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralHeadBays

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralCanonicalInventory

/-- The three source indices at which the head exposes a gate. -/
def bayForkNat (k : Bay) : Nat :=
  if k = 0 then 49 else if k = 1 then 92 else 135

/-- The head polyline has 136 cells (one closed fact, checked once by the kernel; consumers
rewrite with it instead of letting `decide` unfold the polyline). -/
theorem headPoints_length : (headPoints (-1)).length = 136 := by decide +kernel

/-- The first lower polyline has 141 cells (closed fact, checked once by the kernel). -/
theorem lowerPoints_true_length : (lowerPoints true 31).length = 141 := by decide +kernel

/-- The middle lower polyline has 137 cells (closed fact, checked once by the kernel). -/
theorem lowerPoints_false_length : (lowerPoints false 31).length = 137 := by decide +kernel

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

theorem bay_gate_mem_stock (p : Parity) (k : Bay) :
    roleTile p (.gate k) ∈ canonicalFanFamily.stock := by
  have hr := FanStructuralRouteCoverage.role_mem p (.gate k)
  simp only [canonicalFanFamily, Family.stock_union, Finset.mem_union]
  exact Or.inl (Or.inr hr)

theorem continuing_mem_stock (p : Parity) (k : Fin 2) :
    roleTile p (.head (bayNextIndex k)) ∈ canonicalFanFamily.stock := by
  have hr := FanStructuralRouteCoverage.role_mem p (.head (bayNextIndex k))
  simp only [canonicalFanFamily, Family.stock_union, Finset.mem_union]
  exact Or.inl (Or.inr hr)

/-- At bays zero and one the source head has exactly the two intended
source-native candidate kinds: the continuing head and the pending gate. -/
theorem continuing_two_incoming (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) (k : Fin 2) :
    roleTile p (.head (bayNextIndex k)) ∈
      incomingTiles S (roleTile p (.head (bayForkIndex (continuingBay k)))) zm ∧
    roleTile p (.gate (continuingBay k)) ∈
      incomingTiles S (roleTile p (.head (bayForkIndex (continuingBay k)))) zp := by
  constructor
  · rw [mem_incomingTiles, (continuing_faces p k).1]
    change _ ∈ S.tileSet ∧
      0 < S.glue.bond (roleTile p (.head (bayNextIndex k)) zp)
        (some (.route p (.headEdge (bayForkNat (continuingBay k)))))
    refine ⟨by simpa only [hstock] using continuing_mem_stock p k, ?_⟩
    rw [(continuing_faces p k).2]
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.headEdge (bayForkNat (continuingBay k))), rfl, rfl, hpos _⟩
  · rw [mem_incomingTiles, bay_gate_face]
    change _ ∈ S.tileSet ∧
      0 < S.glue.bond (roleTile p (.gate (continuingBay k)) zm)
        (some (.gateWire p (continuingBay k)))
    refine ⟨by simpa only [hstock] using bay_gate_mem_stock p (continuingBay k), ?_⟩
    rw [bay_gate_receiver]
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.gateWire p (continuingBay k), rfl, rfl, hpos _⟩

/-- At bay two the source-native boundary contributes the final pending gate.
There is deliberately no continuing-head conclusion here. -/
theorem terminal_gate_incoming (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    roleTile p (.gate 2) ∈
      incomingTiles S (roleTile p (.head (bayForkIndex 2))) zp := by
  rw [mem_incomingTiles, bay_gate_face]
  change _ ∈ S.tileSet ∧
    0 < S.glue.bond (roleTile p (.gate 2) zm) (some (.gateWire p 2))
  refine ⟨by simpa only [hstock] using bay_gate_mem_stock p 2, ?_⟩
  rw [bay_gate_receiver]
  exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
    ⟨.gateWire p 2, rfl, rfl, hpos _⟩

#print axioms bay_source_point
#print axioms continuing_source_point
#print axioms bay_gate_face
#print axioms continuing_faces
#print axioms continuing_two_incoming
#print axioms terminal_gate_incoming

end Tile.Section4.U4.FanStructuralHeadBays
