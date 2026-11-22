/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.ReturnLoRoute

@[expose] public section


/-! The last native return row hands off to Lo0 on xp. Its actual incoming
returnPath face remains on xm; the source row is below the north17 threshold. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.ReturnLoEntry
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StructuralReturn
open Tile.Construction.Passes.Fan.ReturnLo
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.StructuralGuide (toward)

/-- Final original return index before the native Lo suffix. -/
def lastIndex (p : Parity) (w : Bool) : Fin (returnPoints p w).length :=
  ⟨(returnPoints p w).length-1,by
    have h := Tile.Construction.Passes.Fan.ExcursionExit.return_length_pos p w
    omega⟩

/-- Last source row, including every native return patch. -/
def lastMove (p : Parity) (s : State) (b : Bool) : PhysicalMove 3 Label :=
  Tile.Construction.Passes.Fan.ReturnInternal.move p s b (lastIndex p (output s b).1)

/-- The final row lies on the ground horizontal exit and misses every native patch. -/
theorem last_geometry (p : Parity) (w : Bool) :
    returnPoint p w (lastIndex p w) = (if p then 6 else 4,1,0) ∧
    toward (returnPoint p w (lastIndex p w)) (predecessor p w (lastIndex p w)) = xm ∧
    toward (returnPoint p w (lastIndex p w)) (successor p w (lastIndex p w)) = xp ∧
    (lastIndex p w).val ≠ 0 ∧ crossesDown p w (lastIndex p w) = false ∧
    crossesIn p w (lastIndex p w) = false := by
  cases p <;> cases w <;> decide

/-- The last source row is untranslated at y=1. -/
theorem last_position (p : Parity) (s : State) (b : Bool) :
    (lastMove p s b).1 = pos (if p then 6 else 4) 1 0 := by
  change northShift (sourceStoreY (output s b).1)
    (pos (returnPoint p (output s b).1 (lastIndex p (output s b).1)).1
      (returnPoint p (output s b).1 (lastIndex p (output s b).1)).2.1
      (returnPoint p (output s b).1 (lastIndex p (output s b).1)).2.2) = _
  rw [(last_geometry p (output s b).1).1]
  cases hw : (output s b).1 <;> simp [northShift,sourceStoreY,hw,pos]

/-- Exact last-row tile exposes its source returnPath input and Lo0 output. -/
theorem last_tile (p : Parity) (s : State) (b : Bool) :
    (lastMove p s b).2 =
      tile2 xm (.north (.returnPath (transition p s b) (lastIndex p (output s b).1).val))
        xp (.north (.lo p (nextState s b) 0)) := by
  have hg := last_geometry p (output s b).1
  have hn : ¬(lastIndex p (output s b).1).val+1 < (returnPoints p (output s b).1).length := by
    simp only [lastIndex]
    omega
  funext e
  simp [lastMove,Tile.Construction.Passes.Fan.ReturnInternal.move,changedReturnTile,hg.2.2.2.1,
    hg.2.2.2.2.1,hg.2.2.2.2.2,returnTile,hg.2.1,hg.2.2.1,hn,tile2]

/-- The last native return tile selects the normalized, source-reachable Lo0 receiver. -/
theorem localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (loMove p (nextState s b) 0).1 ∉ occupied)
    (hback : nbr (lastMove p s b).1 xm ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨lastMove p s b,xp,loMove p (nextState s b) 0⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · rw [last_position]
    funext a
    cases p <;> fin_cases a <;>
      simp [loMove,nbr,Position.translate,Direction.step,AxisSign.coefficient,xp,pos]
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ xp (.north (.lo p (nextState s b) 0))
    · rw [last_tile]
      simp [tile2,xp,xm]
    · exact Tile.Construction.Passes.Fan.ReturnLoRoute.canonical_fibre p s b 0
        (by cases p <;> decide)
  · intro e he
    by_cases hb : e = xm
    · subst e
      exact Or.inl hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      rw [last_tile]
      simp [tile2,hb,he]

#print axioms last_tile
#print axioms localStep
end Tile.Construction.Passes.Fan.ReturnLoEntry
