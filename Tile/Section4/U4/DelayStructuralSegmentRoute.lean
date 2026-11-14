/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralSegmentReceivers
public import Tile.Section4.U4.DelayStructuralIndexedRoute

@[expose] public section


/-! Local-step assembly of the source reset segment, with the input port
blocked by the previously occupied source position. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayStructuralSegmentRoute
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.DelayStructuralControl Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralRouteGeometry Tile.Section4.U4.DelayStructuralRoutePrefix
open Tile.Section4.U4.DelayStructuralRouteContinuation
open Tile.Section4.U4.DelayStructuralSegmentGeometry
open Tile.Section4.U4.DelayStructuralSegmentReceivers
open Tile.Section4.U4.DelayStructuralInventory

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
  apply DelayStructuralSerialClassifier.serialTile_internal_out
  simpa [lowerIncoming,lowerOutgoing,hi] using lower_ports_distinct first i

/-- The final source edge to the west chain is also free of input clobber. -/
theorem lower_final_output (μ : Mode) (p : Parity) (k : DKey) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length)
    (hi : ¬i.val+1 < (lowerPoints 31 0 first).length) :
    (lowerMove μ p k first i).2 xm =
      some (.west (DelayStructuralWest.label μ p k .entrance)) := by
  simp only [lowerMove,lowerTile,DelayStructuralWest.label]
  apply DelayStructuralSerialClassifier.serialTile_final_out _ _ _ _ _ i hi xm _ rfl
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

/-- One indexed internal edge of either lower shape under the entire local
DELAY stock. Accumulated route occupancy supplies only its predecessor and
vacancy; neither receiver uniqueness nor geometry is assumed. -/
theorem lower_internal_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : DelayStructuralWest.continuing (keyOf s) = true)
    (first : Bool) (i : Fin (lowerPoints 31 0 first).length)
    (hi : i.val+1 < (lowerPoints 31 0 first).length)
    (occupied : Finset (Position 3))
    (hprev : nbr (lowerPosition first i) (lowerIncoming first i) ∈ occupied)
    (hvacant : lowerPosition first ⟨i.val+1,hi⟩ ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨lowerMove μ p (keyOf s) first i, lowerOutgoing first i,
       lowerMove μ p (keyOf s) first ⟨i.val+1,hi⟩⟩ := by
  refine ⟨(lower_internal_geometry first i hi).1,hvacant,?_,?_⟩
  · have hface := lower_output_face μ p (keyOf s) first i hi
    simp only [indexedIncoming,hface,hpositive,↓reduceIte]
    ext tile
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      ((lowerOutgoing first i).opposite,
       some (.route μ p (keyOf s) (.lowerEdge first i.val))) tile]
    rw [hstock,← Family.mem_fibre,delayFamily_lowerEdge_fibre μ p s hs first i hi]
    rfl
  · intro d hne
    by_cases hd : d = lowerIncoming first i
    · left; subst d; exact hprev
    · right
      have hempty := lower_other_empty μ p (keyOf s) first i d hd hne
      simp [indexedIncoming,hempty]

#print axioms lower_internal_localStep
end Tile.Section4.U4.DelayStructuralSegmentRoute
