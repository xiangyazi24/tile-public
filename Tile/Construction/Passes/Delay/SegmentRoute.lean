/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.SegmentReceivers
public import Tile.Construction.Passes.Delay.IndexedRoute

@[expose] public section


/-! Local-step assembly of the source reset segment, with the input port
blocked by the previously occupied source position. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.SegmentRoute
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.SegmentGeometry
open Tile.Construction.Passes.Delay.SegmentReceivers
open Tile.Construction.Passes.Delay.Inventory

def lowerMove (μ : Mode) (p : Parity) (k : DKey) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length) : PhysicalMove 3 Label :=
  (lowerPosition first i,lowerTile μ p k first 31 0 i)

/-- The source no-reversal certificate ensures the outgoing assignment is
not masked by the serial constructor's incoming-face test. -/
theorem lower_output_face (μ : Mode) (p : Parity) (k : DKey) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length)
    (hi : i.val+1 < (lowerPoints 31 0 first).length) :
    (lowerMove μ p k first i).2 (lowerOutgoing first i) =
      some (.route μ p k (.lowerEdge first i.val)) := by
  simp only [lowerMove,lowerTile,lowerOutgoing,hi,dite_true]
  apply Tile.Construction.Passes.Delay.SerialClassifier.serialTile_internal_out
  simpa [lowerIncoming,lowerOutgoing,hi] using lower_ports_distinct first i

/-- The final source edge to the west chain is also free of input clobber. -/
theorem lower_final_output (μ : Mode) (p : Parity) (k : DKey) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length)
    (hi : ¬i.val+1 < (lowerPoints 31 0 first).length) :
    (lowerMove μ p k first i).2 xm =
      some (.west (Tile.Construction.Passes.Delay.West.label μ p k .entrance)) := by
  simp only [lowerMove,lowerTile,Tile.Construction.Passes.Delay.West.label]
  apply Tile.Construction.Passes.Delay.SerialClassifier.serialTile_final_out _ _ _ _ _ i hi xm _ rfl
  simpa [lowerIncoming,lowerOutgoing,hi] using lower_ports_distinct first i

theorem lower_other_empty (μ : Mode) (p : Parity) (k : DKey) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length) (e : Direction 3)
    (hin : e ≠ lowerIncoming first i) (hout : e ≠ lowerOutgoing first i) :
    (lowerMove μ p k first i).2 e = none := by
  simp only [lowerIncoming] at hin
  by_cases hi : i.val+1 < (lowerPoints 31 0 first).length
  · simp only [lowerOutgoing,hi,dite_true] at hout
    simp [lowerMove,lowerTile,serialTile,hi,hin,hout]
  · simp only [lowerOutgoing,hi,dite_false] at hout
    simp [lowerMove,lowerTile,serialTile,hi,hin,hout]

end Tile.Construction.Passes.Delay.SegmentRoute
