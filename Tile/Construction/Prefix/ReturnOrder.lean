/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReturnFaces

@[expose] public section


/-!
# The original return flatMap as one source-indexed schedule

The raw path has one downward crossing. The order inserts its bridge after
that crossing and retains the final patched LO. This index is identified with
the original source list by equality, independently of the receiver proof.
-/
set_option autoImplicit false
namespace Tile.Construction.Prefix.ReturnOrder
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store
open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift
open Tile.Construction.Prefix.Station
open Tile.Construction.Prefix.ReturnPath Tile.Construction.Prefix.ReturnFaces
open Tile.Construction.Prefix.ResetReceivers

/-- Raw index at which the source inserts its one downward bridge. -/
def crossing (w : Bool) : Nat := if w then 11 else 7

theorem crossing_lt (w : Bool) : crossing w<(returnPoints true w).length := by
  cases w <;> decide

/-- There are two extra cells beyond the raw path: the bridge and final LO. -/
abbrev Count (w : Bool) := (returnPoints true w).length+2

/-- Source order specialized to arbitrary path/bridge/LO payloads. -/
def ordered {α : Type} (w : Bool) (path : Fin (returnPoints true w).length → α)
    (bridge lo : α) (j : Fin (Count w)) : α :=
  if hj : j.val≤crossing w then path ⟨j.val,lt_of_le_of_lt hj (crossing_lt w)⟩
  else if j.val=crossing w+1 then bridge
  else if hj : j.val<(returnPoints true w).length+1 then path ⟨j.val-1,by omega⟩
  else lo

/-- Pure source-order identity; payloads remain abstract, so no states or
physical tiles are enumerated to establish the flatMap order. -/
theorem flatMap_order {α : Type} (w : Bool) (path : Fin (returnPoints true w).length → α)
    (bridge lo : α) :
    ((List.finRange (returnPoints true w).length).flatMap fun i =>
      if crossesDown true w i then [path i,bridge] else [path i]) ++ [lo]=
    List.ofFn (ordered w path bridge lo) := by
  cases w <;> rfl

/-- Exact source path cell indexed independently of the conditional bridge. -/
def pathCell (s : State) (b : Bool) (i : PathIndex s b) := roleCell (pathRole s b i)

/-- Bridge payload; it is used in the schedule only at the witnessed crossing. -/
def bridgeCell (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  ((returnBridge true s b).1,nativeReturnTile true s b (returnBridge true s b).1
      (returnBridge true s b).2)

/-- One continuous order for the original return source and final patched LO. -/
def move (s : State) (b : Bool) (j : Fin (Count (step s b).1)) :=
  ordered (step s b).1 (pathCell s b) (bridgeCell s b) (loCell s b) j

/-- The explicit source-indexed schedule is exactly the original two patched
source lists, including the one inserted bridge and retained LO endpoint. -/
theorem nativeSchedule_order (s : State) (b : Bool) :
    nativeSchedule s b=List.ofFn (move s b) := by
  rw [nativeSchedule_roles]
  have hm : (roles s b).map roleCell=
      (List.finRange (returnPoints true (step s b).1).length).flatMap (fun i =>
        if crossesDown true (step s b).1 i then [pathCell s b i,bridgeCell s b]
        else [pathCell s b i]) := by
    simp only [roles,List.map_flatMap]
    congr 1
    funext i
    split_ifs <;> rfl
  rw [hm]
  exact flatMap_order (step s b).1 (pathCell s b) (bridgeCell s b) (loCell s b)

theorem crossing_room (w : Bool) : crossing w+2<(returnPoints true w).length := by
  cases w <;> decide

theorem crossing_iff (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    crossesDown true w i=true ↔ i.val=crossing w := by
  cases w <;> decide

theorem not_crossing (w : Bool) (i : Fin (returnPoints true w).length)
    (h : i.val≠crossing w) : crossesDown true w i=false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  exact h ((crossing_iff w i).mp hc)

/-- Every adjacent schedule pair chooses its actual semantic source edge.
The two bridge indices are separate, and the final edge retains LO. -/
def edgeAt (s : State) (b : Bool) (k : Fin (Count (step s b).1-1)) : Edge s b := by
  have hc := crossing_room (step s b).1
  have hk := k.isLt
  simp only [Count] at hk
  by_cases h0 : k.val<crossing (step s b).1
  · exact .ordinary ⟨k.val,by omega⟩
      (by change k.val+1<(returnPoints true (step s b).1).length; omega)
      (not_crossing (step s b).1 _ (by change k.val≠crossing (step s b).1; omega))
  · by_cases h1 : k.val=crossing (step s b).1
    · exact .intoBridge ⟨k.val,by omega⟩ ((crossing_iff (step s b).1 _).mpr h1)
    · by_cases h2 : k.val=crossing (step s b).1+1
      · exact .outOfBridge ⟨crossing (step s b).1,by omega⟩
          ((crossing_iff (step s b).1 _).mpr rfl)
          (by change crossing (step s b).1+1<(returnPoints true (step s b).1).length; omega)
      · by_cases h3 : k.val<(returnPoints true (step s b).1).length
        · exact .ordinary ⟨k.val-1,by omega⟩
            (by change k.val-1+1<(returnPoints true (step s b).1).length; omega)
            (not_crossing (step s b).1 _ (by change k.val-1≠crossing (step s b).1; omega))
        · exact .toLo ⟨(returnPoints true (step s b).1).length-1,by omega⟩
            (by change (returnPoints true (step s b).1).length-1+1=(returnPoints true
                    (step s b).1).length; omega)

/-- Current cells agree with the exact source order. -/
theorem edgeAt_current (s : State) (b : Bool) (k : Fin (Count (step s b).1-1)) :
    current s b (edgeAt s b k)=move s b ⟨k.val,by have := k.isLt; omega⟩ := by
  have hc := crossing_room (step s b).1
  have hk := k.isLt
  simp only [Count] at hk
  dsimp only [edgeAt]
  split_ifs <;> simp only [current,move,ordered,pathCell]
  all_goals split_ifs <;> try omega
  all_goals first
    | rfl
    | (apply congrArg (fun i => roleCell (pathRole s b i)); apply Fin.ext; dsimp only; omega)

/-- Successor cells agree with the next index of the exact source order. -/
theorem edgeAt_next (s : State) (b : Bool) (k : Fin (Count (step s b).1-1)) :
    next s b (edgeAt s b k)=move s b ⟨k.val+1,by have := k.isLt; omega⟩ := by
  have hc := crossing_room (step s b).1
  have hk := k.isLt
  simp only [Count] at hk
  dsimp only [edgeAt]
  split_ifs <;> simp only [next,move,ordered,pathCell]
  all_goals split_ifs <;> try omega
  all_goals first
    | rfl
    | (apply congrArg (fun i => roleCell (pathRole s b i)); apply Fin.ext; dsimp only; omega)

private theorem map_ordered {α β : Type} (f : α → β) (w : Bool)
    (path : Fin (returnPoints true w).length → α) (bridge lo : α) (j : Fin (Count w)) :
    f (ordered w path bridge lo j)=ordered w (fun i => f (path i)) (f bridge) (f lo) j := by
  unfold ordered
  split_ifs <;> rfl

/-- Geometry-only projection of the exact ordered source, including bridge and LO. -/
def point (w : Bool) : Fin (Count w) → Position 3 :=
  ordered w (pathPos w) (pos 5 (sourceStoreY w) 3)
    (northShift (sourceStoreY w) (pos 7 1 0))

/-- Source face patches do not change this geometry projection. -/
theorem move_position (s : State) (b : Bool) (j : Fin (Count (step s b).1)) :
    (move s b j).1=point (step s b).1 j :=
  map_ordered Prod.fst (step s b).1 (pathCell s b) (bridgeCell s b) (loCell s b) j

private theorem point_injective (w : Bool) : Function.Injective (point w) := by
  cases w <;> decide

theorem point_bounds (w : Bool) : ∀ j : Fin (Count w),
    3≤point w j 0 ∧ point w j 0≤7 ∧ 0≤point w j 2 := by
  cases w <;> decide

/-- The preceding store/double prefix stays west, at the decision fork, or
below the return plane. This geometric predicate will be proved for each entrance. -/
def Before (q : Position 3) : Prop := q 0≤2 ∨ q 0=31 ∨ q 2<0

/-- Exact occupied prefix of the shared source order. -/
def occupied (base : Finset (Position 3)) (w : Bool) (n : Nat) : Finset (Position 3) :=
  base ∪ (Finset.univ.filter (fun i : Fin (Count w) => i.val<n)).image (point w)

/-- Adding the current cell advances precisely one source-prefix index. -/
theorem occupied_succ (base : Finset (Position 3)) (w : Bool) (n : Nat) (hn : n<Count w) :
    occupied base w (n+1)=insert (point w ⟨n,hn⟩) (occupied base w n) := by
  have hf : Finset.univ.filter (fun i : Fin (Count w) => i.val<n+1)=
      insert ⟨n,hn⟩ (Finset.univ.filter (fun i : Fin (Count w) => i.val<n)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  simp only [occupied,hf,Finset.image_insert,Finset.union_insert]

/-- Injectivity and the separation of the incoming prefix supply freshness
for every successive source cell, without checking generated coordinates. -/
theorem next_fresh (base : Finset (Position 3)) (w : Bool)
    (hb : ∀ q ∈ base,Before q) (j : Fin (Count w)) (n : Nat) (hn : n≤j.val) :
    point w j ∉ occupied base w n := by
  intro hm
  rcases Finset.mem_union.mp hm with hm | hm
  · have h := hb _ hm
    have hg := point_bounds w j
    rcases h with h | h | h <;> omega
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hm
    have hij := point_injective w he
    have hi := (Finset.mem_filter.mp hi).2
    subst i
    omega

def rawIn (w tail : Bool) (i : Fin (returnPoints true w).length) : Direction 3 :=
  if tail && i.val=0 then zm else toward (returnPoint true w i) (predecessor true w i)

def rawOut (w : Bool) (i : Fin (returnPoints true w).length) : Direction 3 :=
  toward (returnPoint true w i) (successor true w i)

/-- Input face in source order, preserving the changed tail entrance. -/
def incoming (w tail : Bool) : Fin (Count w) → Direction 3 :=
  ordered w (rawIn w tail) yp xm

/-- Output face of each active source move; the LO endpoint value is unused. -/
def outgoing (w : Bool) : Fin (Count w) → Direction 3 :=
  ordered w (rawOut w) ym zp

/-- The pre-existing parent at the direct store or tail double entrance. -/
def parent (w tail : Bool) : Position 3 :=
  if tail then pos 3 (sourceStoreY w+1) (-1) else pos 2 (sourceStoreY w+1) 0

private theorem incoming_parent (w tail : Bool) : ∀ j : Fin (Count w),
    nbr (point w j) (incoming w tail j)=
      if j.val=0 then parent w tail
      else point w ⟨j.val-1,by have := j.isLt; omega⟩ := by
  cases w <;> cases tail <;> decide

/-- Every active source cell's other faces are blank except its input. -/
theorem move_other (s : State) (b : Bool) (j : Fin (Count (step s b).1))
    (hj : j.val<Count (step s b).1-1) (d : Direction 3)
    (hin : d≠incoming (step s b).1 (hasTail s) j)
    (hout : d≠outgoing (step s b).1 j) : (move s b j).2 d=none := by
  have hc := crossing_room (step s b).1
  have hb : crossesDown true (step s b).1 ⟨crossing (step s b).1,by omega⟩=true :=
    (crossing_iff (step s b).1 _).mpr rfl
  simp only [move,incoming,outgoing,ordered] at hin hout ⊢
  split_ifs at hin hout ⊢ <;> first
    | exact path_other s b _ d hin hout
    | exact bridge_other s b _ hb d hin hout
    | (simp only [Count] at hj; omega)

/-- Semantic edge output agrees with the original list's output direction. -/
theorem edgeAt_out (s : State) (b : Bool) (k : Fin (Count (step s b).1-1)) :
    out s b (edgeAt s b k)=outgoing (step s b).1 ⟨k.val,by have := k.isLt; omega⟩ := by
  have hc := crossing_room (step s b).1
  have hk := k.isLt
  simp only [Count] at hk
  dsimp only [edgeAt]
  split_ifs <;> simp only [out,outgoing,ordered,rawOut]
  all_goals split_ifs <;> try omega
  all_goals first
    | rfl
    | (apply congrArg (fun i => toward (returnPoint true (step s b).1 i)
          (successor true (step s b).1 i)); apply Fin.ext; dsimp only; omega)

/-- The input neighbor is either the actual entrance parent or an earlier
source cell, hence occupied in the exact recurrence. -/
theorem input_occupied (base : Finset (Position 3)) (w tail : Bool)
    (hb : parent w tail ∈ base) (j : Fin (Count w)) :
    nbr (point w j) (incoming w tail j) ∈ occupied base w j.val := by
  rw [incoming_parent]
  by_cases hz : j.val=0
  · simp only [hz,if_true]
    exact Finset.mem_union_left _ hb
  · simp only [hz,if_false]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨⟨j.val-1,by have := j.isLt; omega⟩,?_,rfl⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    change j.val-1<j.val
    omega

end Tile.Construction.Prefix.ReturnOrder
#print axioms Tile.Construction.Prefix.ReturnOrder.flatMap_order
#print axioms Tile.Construction.Prefix.ReturnOrder.nativeSchedule_order

#print axioms Tile.Construction.Prefix.ReturnOrder.edgeAt_current
#print axioms Tile.Construction.Prefix.ReturnOrder.edgeAt_next

#print axioms Tile.Construction.Prefix.ReturnOrder.move_position
#print axioms Tile.Construction.Prefix.ReturnOrder.occupied_succ
#print axioms Tile.Construction.Prefix.ReturnOrder.next_fresh

#print axioms Tile.Construction.Prefix.ReturnOrder.move_other
#print axioms Tile.Construction.Prefix.ReturnOrder.edgeAt_out
#print axioms Tile.Construction.Prefix.ReturnOrder.input_occupied
