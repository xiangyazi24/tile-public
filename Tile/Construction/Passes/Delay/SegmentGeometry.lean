/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.RouteFacts

@[expose] public section


/-! Source geometry of the two reset-segment shapes. Only the `first` flag
changes the lower polyline; mode, parity and semantic keys do not enter these
position facts. The actual physical segment is normalized to these lists. -/

set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.SegmentGeometry
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation

/-- The actual lower source cell at an index, at the segment's canonical origin. -/
def lowerPosition (first : Bool) (i : Fin (lowerPoints 31 0 first).length) : Position 3 :=
  let q := point (lowerPoints 31 0 first) i
  pos q.1 q.2.1 q.2.2

def lowerIncoming (first : Bool) (i : Fin (lowerPoints 31 0 first).length) : Direction 3 :=
  Tile.Construction.Passes.Fan.StructuralGuide.toward (point (lowerPoints 31 0 first) i)
    (prior (lowerPoints 31 0 first) (31,8,5) i)

def lowerOutgoing (first : Bool) (i : Fin (lowerPoints 31 0 first).length) : Direction 3 :=
  if h : i.val + 1 < (lowerPoints 31 0 first).length then
    Tile.Construction.Passes.Fan.StructuralGuide.toward (point (lowerPoints 31 0 first) i)
      (point (lowerPoints 31 0 first) ⟨i.val+1,h⟩)
  else xm

/-- Both source polylines have 47 placements, although their marker detours differ. -/
theorem lower_length (first : Bool) : (lowerPoints 31 0 first).length = 47 := by
  cases first <;> decide

/-- Incoming and outgoing ports never coincide, including the entry and west boundary. -/
theorem lower_ports_distinct (first : Bool) :
    ∀ i, lowerIncoming first i ≠ lowerOutgoing first i := by
  cases first <;> decide

/-- Every internal edge is a unit lattice move with opposite receiver face. -/
theorem lower_internal_geometry (first : Bool) :
    ∀ i : Fin (lowerPoints 31 0 first).length,
      ∀ h : i.val+1 < (lowerPoints 31 0 first).length,
        nbr (lowerPosition first i) (lowerOutgoing first i) =
          lowerPosition first ⟨i.val+1,h⟩ ∧
        lowerIncoming first ⟨i.val+1,h⟩ = (lowerOutgoing first i).opposite := by
  cases first <;> decide

/-- Position list extracted from the source lower, west, and fork constructors. -/
def segmentPositions (first : Bool) : List (Position 3) :=
  (List.finRange (lowerPoints 31 0 first).length).map (lowerPosition first) ++
    (List.finRange 30).map (fun i => pos (29-(i.val : Int)) 8 5) ++ [pos (-1) 8 5]

theorem segmentPiece_positions (μ : Mode) (p : Parity) (k : DKey) (first : Bool) :
    (segmentPiece μ p k first 31 0).map Prod.fst = segmentPositions first := by
  simp [segmentPiece,lowerPiece,westPiece,segmentPositions,lowerPosition,
    List.map_map,Function.comp_def]

/-- The complete segment plus either selected next-piece entry has no repeated site. -/
theorem segment_exit_nodup (first final : Bool) :
    (segmentPositions first ++ [if final then pos (-1) 8 6 else pos (-1) 8 4]).Nodup := by
  cases first <;> cases final <;> decide

#print axioms lower_internal_geometry
#print axioms segmentPiece_positions
#print axioms segment_exit_nodup
end Tile.Construction.Passes.Delay.SegmentGeometry
