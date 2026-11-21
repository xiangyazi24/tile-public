/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.ReturnBridge

@[expose] public section


/-! Native Lo suffix in its semantic next-state coordinates. Physical Lo
rows depend on parity and nextState, so source transitions with the same
next state intentionally share receiver types. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.ReturnLo
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StructuralReturn
open Tile.Construction.Passes.Fan.StructuralGuide (toward)

/-- The even return uses three Lo rows; the odd return uses its final row only. -/
def count (p : Parity) : Nat := if p then 1 else 3

/-- The final native Lo row emits the guide entrance instead of Lo3. -/
def loTile (p : Parity) (q : State) (k : Nat) : PhysicalTile 3 Label :=
  tile2 xm (.north (.lo p q k)) xp
    (if k+1 < count p then .north (.lo p q (k+1)) else .guide p q .entrance)

/-- Source Lo occurrence at x=5,6,7 when even, x=7 when odd. -/
def loMove (p : Parity) (q : State) (k : Nat) : PhysicalMove 3 Label :=
  (pos ((if p then 7 else 5) + (k : Int)) 1 0,loTile p q k)

/-- Exact source Lo suffix after the final guide-face patch. -/
theorem nativeLo_decomposition (p : Parity) (s : State) (b : Bool) :
    ((if p then oddLoTail p s b else evenLoTail p s b).map fun (q,t) =>
      (q,changedLoTile p s b q t)) =
      (List.range (count p)).map (loMove p (nextState s b)) := by
  cases p <;> simp [oddLoTail,evenLoTail,changedLoTile,loMove,loTile,count,List.range_succ,pos]
  all_goals repeat' apply And.intro
  all_goals funext e; simp [changedLoTile,pos,tile2] <;> split_ifs <;> simp_all [xm,xp,zp]

/-- Lo receiving faces recover parity, next state and index, not the original transition. -/
theorem lo_receiver (p q : Parity) (s u : State) (i j : Nat)
    (hf : loTile q u j xm = some (.north (.lo p s i))) :
    q = p ∧ u = s ∧ j = i := by
  simpa [loTile,tile2] using hf

/-- Last original return row leaves horizontally toward the first Lo row. -/
theorem last_outgoing (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length)
    (hi : ¬i.val+1 < (returnPoints p w).length) :
    toward (returnPoint p w i) (successor p w i) = xp := by
  decide +revert

/-- Lo labels in original return rows are outputs on xp, never receivers on xm. -/
theorem raw_no_lo_xm (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) (q : Parity) (u : State) (k : Nat) :
    returnTile p s b i xm ≠ some (.north (.lo q u k)) := by
  intro hf
  simp only [returnTile] at hf
  split_ifs at hf <;> try (solve | simp at hf)
  have hd := last_outgoing p (output s b).1 i (by assumption)
  simp_all [xp,xm]

/-- Native return patches do not create any Lo receiver on xm. -/
theorem changed_no_lo_xm (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) (q : Parity) (u : State) (k : Nat) :
    changedReturnTile p s b i xm ≠ some (.north (.lo q u k)) := by
  simp only [changedReturnTile]
  split_ifs <;> try (solve | simp_all)
  exact raw_no_lo_xm p s b i q u k

#print axioms nativeLo_decomposition
#print axioms lo_receiver
#print axioms changed_no_lo_xm
end Tile.Construction.Passes.Fan.ReturnLo
