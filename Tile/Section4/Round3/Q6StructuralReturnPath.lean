/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralDoubleComposition
public import Tile.Section4.Round3.Q6StructuralReturnInternal

@[expose] public section


/-!
# Source order and semantic edges of the shared odd native return

Order is the actual shifted-return list followed by its actual patched LO
singleton. Semantic roles reuse the source family and its conditional bridge
subtype. The list index, rather than any ordering on the role sum, drives the
route. Both direct and double entrances will consume this same continuation.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.Q6StructuralReturnPath

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralNativeReturn Q6StructuralStationShift Q6StructuralStation
open Q6StructuralReturnInternal Q6StructuralResetReceivers

abbrev PathIndex (s : State) (b : Bool) := Fin (returnPoints true (step s b).1).length

/-- The existing semantic path role, retaining its source state and bit. -/
def pathRole (s : State) (b : Bool) (i : PathIndex s b) : ShiftedReturnRole :=
  .inl ⟨(s,b),i⟩

/-- The existing bridge subtype admits precisely the source crossing. -/
def bridgeRole (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown true (step s b).1 i=true) : ShiftedReturnRole :=
  .inr ⟨⟨(s,b),i⟩,hc⟩

/-- Original flatMap order; there is no unconditional extra bridge role. -/
def roles (s : State) (b : Bool) : List ShiftedReturnRole :=
  (List.finRange (returnPoints true (step s b).1).length).flatMap fun i =>
    if hc : crossesDown true (step s b).1 i=true then
      [pathRole s b i,bridgeRole s b i hc] else [pathRole s b i]

/-- The exact final native patch of an existing source role. -/
def roleCell (r : ShiftedReturnRole) : Position 3 × PhysicalTile 3 Label :=
  ((shiftedReturnRoleCell r).1,shiftedReturnRoleTile r)

/-- Original shifted-return source after its native patch. -/
def nativeSource (s : State) (b : Bool) : List (Position 3 × PhysicalTile 3 Label) :=
  (shiftedReturnPiece true s b).map fun (q,t) => (q,nativeReturnTile true s b q t)

/-- The semantic role list reproduces the source order and final patches. -/
theorem nativeSource_roles (s : State) (b : Bool) :
    nativeSource s b=(roles s b).map roleCell := by
  simp only [nativeSource,shiftedReturnPiece,roles,List.map_flatMap]
  congr 1
  funext i
  by_cases hc : crossesDown true (step s b).1 i=true
  · simp only [hc,if_true,dif_pos,List.map_cons,List.map_nil]
    rfl
  · simp only [hc,Bool.false_eq_true,if_false,dif_neg,List.map_cons,List.map_nil]
    rfl

/-- The retained odd LO singleton with the original native patch. -/
def loCell (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  (northShift (sourceStoreY (step s b).1) (pos 7 1 0),oddLoRoleTile (s,b))

/-- Shared continuation expressed directly as the two original source lists. -/
def nativeSchedule (s : State) (b : Bool) : List (Position 3 × PhysicalTile 3 Label) :=
  nativeSource s b ++
    (shiftedLoTail true s b).map fun (q,t) => (q,nativeLoTile true s b q t)

/-- Source identity includes the final LO patch; it adds no continuation beyond LO. -/
theorem nativeSchedule_roles (s : State) (b : Bool) :
    nativeSchedule s b=(roles s b).map roleCell ++ [loCell s b] := by
  rw [nativeSchedule,nativeSource_roles]
  rfl

/-- Schedule indices follow the actual list, not a Fintype enumeration of roles. -/
abbrev Index (s : State) (b : Bool) := Fin (nativeSchedule s b).length

def cell (s : State) (b : Bool) (i : Index s b) :
    Position 3 × PhysicalTile 3 Label := (nativeSchedule s b).get i

/-- Four source edge forms distinguish the inserted shift bridge and LO seam.
The crossing changes adjacency, so it is never treated as an ordinary shift. -/
inductive Edge (s : State) (b : Bool) where
  | ordinary (i : PathIndex s b)
      (hn : i.val+1<(returnPoints true (step s b).1).length)
      (hc : crossesDown true (step s b).1 i=false)
  | intoBridge (i : PathIndex s b) (hc : crossesDown true (step s b).1 i=true)
  | outOfBridge (i : PathIndex s b) (hc : crossesDown true (step s b).1 i=true)
      (hn : i.val+1<(returnPoints true (step s b).1).length)
  | toLo (i : PathIndex s b) (hlast : i.val+1=(returnPoints true (step s b).1).length)

/-- The source cell emitting a semantic return edge. -/
def current (s : State) (b : Bool) : Edge s b → Position 3 × PhysicalTile 3 Label
  | .ordinary i _ _ => roleCell (pathRole s b i)
  | .intoBridge i _ => roleCell (pathRole s b i)
  | .outOfBridge i hc _ => roleCell (bridgeRole s b i hc)
  | .toLo i _ => roleCell (pathRole s b i)

/-- The next source cell, including the retained LO endpoint. -/
def next (s : State) (b : Bool) : Edge s b → Position 3 × PhysicalTile 3 Label
  | .ordinary i hn _ => roleCell (pathRole s b ⟨i.val+1,hn⟩)
  | .intoBridge i hc => roleCell (bridgeRole s b i hc)
  | .outOfBridge i _ hn => roleCell (pathRole s b ⟨i.val+1,hn⟩)
  | .toLo _ _ => loCell s b

/-- Original path direction, except that the inserted bridge points south. -/
def out (s : State) (b : Bool) : Edge s b → Direction 3
  | .ordinary i _ _ => toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i)
  | .intoBridge i _ => toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i)
  | .outOfBridge _ _ _ => ym
  | .toLo i _ => toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i)

/-- Position of a translated return-path role, before any face patches. -/
def pathPos (w : Bool) (i : Fin (returnPoints true w).length) : Position 3 :=
  let q := returnPoint true w i
  northShift (sourceStoreY w) (pos q.1 q.2.1 q.2.2)

private theorem ordinary_geometry (w : Bool) :
    ∀ (i : Fin (returnPoints true w).length)
      (hn : i.val+1<(returnPoints true w).length),
      crossesDown true w i=false →
      nbr (pathPos w i) (toward (returnPoint true w i) (successor true w i))=
        pathPos w ⟨i.val+1,hn⟩ := by
  cases w <;> decide

private theorem intoBridge_geometry (w : Bool) :
    ∀ (i : Fin (returnPoints true w).length), crossesDown true w i=true →
      nbr (pathPos w i) (toward (returnPoint true w i) (successor true w i))=
        pos 5 (sourceStoreY w) 3 := by
  cases w <;> decide

private theorem outOfBridge_geometry (w : Bool) :
    ∀ (i : Fin (returnPoints true w).length)
      (hn : i.val+1<(returnPoints true w).length), crossesDown true w i=true →
      nbr (pos 5 (sourceStoreY w) 3) ym=pathPos w ⟨i.val+1,hn⟩ := by
  cases w <;> decide

private theorem toLo_geometry (w : Bool) :
    ∀ (i : Fin (returnPoints true w).length),
      i.val+1=(returnPoints true w).length →
      nbr (pathPos w i) (toward (returnPoint true w i) (successor true w i))=
        northShift (sourceStoreY w) (pos 7 1 0) := by
  cases w <;> decide

/-- All four source edge forms have exact lattice adjacency, including both
sides of the inserted bridge and the final patched LO singleton. -/
theorem edge_geometry (s : State) (b : Bool) (e : Edge s b) :
    nbr (current s b e).1 (out s b e)=(next s b e).1 := by
  cases e with
  | ordinary i hn hc => exact ordinary_geometry (step s b).1 i hn hc
  | intoBridge i hc => exact intoBridge_geometry (step s b).1 i hc
  | outOfBridge i hc hn => exact outOfBridge_geometry (step s b).1 i hn hc
  | toLo i hl => exact toLo_geometry (step s b).1 i hl

end Tile.Section4.Round3.Q6StructuralReturnPath
#print axioms Tile.Section4.Round3.Q6StructuralReturnPath.nativeSource_roles
#print axioms Tile.Section4.Round3.Q6StructuralReturnPath.nativeSchedule_roles

#print axioms Tile.Section4.Round3.Q6StructuralReturnPath.edge_geometry
