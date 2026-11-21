/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.ReturnInternal

@[expose] public section


/-! The unique descending north17 return crossing. Its source index is
three or seven on the even path, seven or eleven on the odd path. The
inserted tile receives bridge-1-false on yp and emits bridge-1-true on ym. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.ReturnBridgeReceivers
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StructuralReturn
open Tile.Construction.Passes.Fan.StructuralGuide (toward)

/-- Index of the original row just above the inserted native return bridge. -/
def crossingIndex (p : Parity) (w : Bool) : Fin (returnPoints p w).length :=
  ⟨(if p then 4 else 0) + (if w then 4 else 0) + 3,
    by cases p <;> cases w <;> decide⟩

/-- The crossing is internal to every source return polyline. -/
theorem crossing_next_lt (p : Parity) (w : Bool) :
    (crossingIndex p w).val+1 < (returnPoints p w).length := by
  cases p <;> cases w <;> decide

/-- Source crossing markers select exactly the source producer index. -/
theorem crossesDown_iff (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) :
    crossesDown p w i = true ↔ i = crossingIndex p w := by
  decide +revert

/-- The lower receiving row immediately follows the source crossing producer. -/
theorem crossesIn_iff (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) :
    crossesIn p w i = true ↔ i = ⟨(crossingIndex p w).val+1,crossing_next_lt p w⟩ := by
  decide +revert

/-- Unpatched return rows use returnPath or Lo ports, never bridge ports. -/
theorem raw_no_bridge (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) (e : Direction 3)
    (tr : Transition) (k : Fin 2) (v : Bool) :
    returnTile p s b i e ≠ some (.north (.bridge tr k v)) := by
  simp only [returnTile]
  split_ifs <;> simp

/-- No patched return row receives the producer-side bridge label from above. -/
theorem changed_no_false (p q : Parity) (s u : State) (b c : Bool)
    (j : Fin (returnPoints q (output u c).1).length) :
    changedReturnTile q u c j yp ≠ some (.north (.bridge (transition p s b) 1 false)) := by
  simp only [changedReturnTile]
  split_ifs <;> try (solve | simp_all [yp,ym,zp,zm,xm])
  exact raw_no_bridge q u c j yp _ _ _

/-- The receiver-side bridge patch uniquely selects the successor source row. -/
theorem changed_true_receiver (p q : Parity) (s u : State) (b c : Bool)
    (j : Fin (returnPoints q (output u c).1).length)
    (hf : changedReturnTile q u c j yp = some (.north (.bridge (transition p s b) 1 true))) :
    changedReturnTile q u c j = changedReturnTile p s b
      ⟨(crossingIndex p (output s b).1).val+1,crossing_next_lt p (output s b).1⟩ := by
  simp only [changedReturnTile] at hf
  split_ifs at hf <;> try (solve | simp_all [yp,ym,zp,zm,xm])
  · have he := (NorthPort.bridge.inj (Label.north.inj (Option.some.inj hf))).1
    obtain ⟨hq,hu,hc⟩ := Tile.Construction.Passes.Fan.StoreStart.transition_key p q s u b c he
    subst q; subst u; subst c
    have hj : j = ⟨(crossingIndex p (output s b).1).val+1,crossing_next_lt p (output s b).1⟩ :=
      (crossesIn_iff p (output s b).1 j).mp (by simp_all only [and_true])
    subst j
    rfl
  · exact False.elim (raw_no_bridge q u c j yp _ _ _ hf)

#print axioms crossesDown_iff
#print axioms crossesIn_iff
#print axioms changed_true_receiver
end Tile.Construction.Passes.Fan.ReturnBridgeReceivers
