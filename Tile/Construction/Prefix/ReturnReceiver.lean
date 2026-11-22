/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReturnFaces

@[expose] public section


/-!
# Receiver classification for the shared native-return path

Internal ports recover the original station state and bit. The remaining
classification is over actual source roles, with emitting occurrences removed
by the opposite-face requirement. LO needs its separate successor-state proof.
-/
set_option autoImplicit false
namespace Tile.Construction.Prefix.ReturnReceiver
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store
open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift
open Tile.Construction.Prefix.Station
open Tile.Construction.Prefix.ReturnInternal Tile.Construction.Prefix.ResetReceivers
open Tile.Construction.Prefix.ReturnPath
open Tile.Construction.Prefix.ReturnFaces Tile.Construction.Prefix.StoreExit

private theorem raw_of_native (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (d : Direction 3) (n : NorthPort)
    (hf : nativeReturnTile true s b q t d=some (wrapped s (.north n))) :
    t d=some (.north n) := by
  by_cases hs : hasTail s=true
  · unfold nativeReturnTile at hf
    split_ifs at hf <;>
      cases ht : t d <;> simp_all [wrapNative,wrapped]
  · simpa [nativeReturnTile,wrapNative,wrapped,hs] using hf

/-- A path label occurs only on its indexed receiver or its predecessor's
emitting face. Bridge replacements cannot create another occurrence. -/
theorem path_occurrence (s : State) (b : Bool) (k : Nat) (i : PathIndex s b)
    (d : Direction 3)
    (hf : (roleCell (pathRole s b i)).2 d=some (internalLabel s b (.path k))) :
    (i.val=k+1 ∧ d=toward (returnPoint true (step s b).1 i) (predecessor true (step s b).1 i)) ∨
    (i.val=k ∧ d=toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i)) := by
  change nativeReturnTile true s b (pathPos (step s b).1 i) (shiftedReturnTile true s b i) d=_ at hf
  have hr := raw_of_native s b _ _ d (.returnPath (transition true s b) (k+1)) hf
  dsimp only [shiftedReturnTile,returnTile] at hr
  split_ifs at hr <;> simp_all

private theorem bridge_no_path (s : State) (b : Bool) (k : Nat) (d : Direction 3) :
    nativeReturnTile true s b (returnBridge true s b).1 (returnBridge true s b).2 d ≠
      some (internalLabel s b (.path k)) := by
  intro hf
  have hr := raw_of_native s b _ _ d (.returnPath (transition true s b) (k+1)) hf
  dsimp only [returnBridge,tile2] at hr
  split_ifs at hr <;> simp_all

/-- A canonical internal path receiver is an actual translated path role of
this station; the conditional bridge cannot receive a returnPath label. -/
theorem station_path_source (s : State) (b : Bool) (k : Nat)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (hf : t d=some (internalLabel s b (.path k))) :
    ∃ i : PathIndex s b,t=(roleCell (pathRole s b i)).2 := by
  obtain ⟨q,⟨⟨q0,t0⟩,hm,he⟩⟩ := station_internal_source_state s b (.path k) t ht d hf
  cases he
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hm
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact ⟨i,rfl⟩
    · cases hm; exact False.elim (bridge_no_path s b k d hf)
  · cases hm; exact ⟨i,rfl⟩

/-- Full odd station-stock uniqueness at an ordinary return edge. Source
indices identify the receiver; the emitting occurrence lies on the opposite face. -/
theorem station_path_unique (s : State) (b : Bool) (i : PathIndex s b)
    (hn : i.val+1<(returnPoints true (step s b).1).length)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t (toward (returnPoint true (step s b).1 i)
        (successor true (step s b).1 i)).opposite=
      some (internalLabel s b (.path i.val))) :
    t=(roleCell (pathRole s b ⟨i.val+1,hn⟩)).2 := by
  obtain ⟨j,rfl⟩ := station_path_source s b i.val t ht _ hf
  rcases path_occurrence s b i.val j _ hf with ⟨hj,hd⟩ | ⟨hj,hd⟩
  · have he : j=⟨i.val+1,hn⟩ := Fin.ext hj
    cases he
    rfl
  · have he : j=i := Fin.ext hj
    subst j
    exact False.elim (Direction.opposite_ne_self _ hd)

private theorem native_return_mem (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ shiftedReturnPiece true s b) :
    nativeReturnTile true s b q t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,q,?_⟩
  have hmap : (q,nativeReturnTile true s b q t) ∈
      (shiftedReturnPiece true s b).map (fun (q,t) => (q,nativeReturnTile true s b q t)) :=
    List.mem_map.mpr ⟨(q,t),hm,rfl⟩
  simp only [stationPiece,nativePiece,List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hmap)))))

/-- Existing source-role membership specializes generic native-return inclusion. -/
theorem role_mem (r : ShiftedReturnRole) :
    (roleCell r).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  exact native_return_mem (returnRoleInput r).1 (returnRoleInput r).2
    (shiftedReturnRoleCell r).1 (shiftedReturnRoleCell r).2 (shiftedReturnRole_mem r)

/-- The ordinary source edge has exactly its actual successor as receiver in
the entire typed odd station stock, without generated row assumptions. -/
theorem station_path_fibre (s : State) (b : Bool) (i : PathIndex s b)
    (hn : i.val+1<(returnPoints true (step s b).1).length)
    (hc : crossesDown true (step s b).1 i=false) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (out s b (.ordinary i hn hc)).opposite
      (some (port s b (.ordinary i hn hc)))=
      {(next s b (.ordinary i hn hc)).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_path_unique s b i hn t ht hf
  · rintro rfl
    exact ⟨role_mem (pathRole s b ⟨i.val+1,hn⟩),edge_input s b (.ordinary i hn hc)⟩

/-- Source cell of the bridge, used only after an actual source occurrence or
a crossing witness has supplied membership. -/
def bridgeCell (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  ((returnBridge true s b).1,
    nativeReturnTile true s b (returnBridge true s b).1 (returnBridge true s b).2)

private theorem station_internal_cells (s : State) (b : Bool) (k : InternalPort)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (hf : t d=some (internalLabel s b k)) :
    (∃ i : PathIndex s b,t=(roleCell (pathRole s b i)).2) ∨ t=(bridgeCell s b).2 := by
  obtain ⟨q,⟨⟨q0,t0⟩,hm,he⟩⟩ := station_internal_source_state s b k t ht d hf
  cases he
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hm
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact Or.inl ⟨i,rfl⟩
    · cases hm; exact Or.inr rfl
  · cases hm; exact Or.inl ⟨i,rfl⟩

private theorem path_bridge_occurrence (s : State) (b : Bool) (v : Bool)
    (i : PathIndex s b) (d : Direction 3)
    (hf : (roleCell (pathRole s b i)).2 d=some (internalLabel s b (.bridge v))) :
    if v then crossesIn true (step s b).1 i=true ∧ d=yp
    else crossesDown true (step s b).1 i=true ∧ d=ym := by
  change nativeReturnTile true s b (pathPos (step s b).1 i) (shiftedReturnTile true s b i) d=_ at hf
  have hr := raw_of_native s b _ _ d (.bridge (transition true s b) 1 v) hf
  cases v <;> dsimp only [shiftedReturnTile,returnTile] at hr <;>
    split_ifs at hr <;> simp_all

private theorem bridge_occurrence (s : State) (b : Bool) (v : Bool) (d : Direction 3)
    (hf : (bridgeCell s b).2 d=some (internalLabel s b (.bridge v))) :
    d=if v then ym else yp := by
  have hr := raw_of_native s b _ _ d (.bridge (transition true s b) 1 v) hf
  cases v <;> dsimp only [returnBridge,tile2] at hr <;>
    split_ifs at hr <;> simp_all

private theorem crossing_index (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    crossesDown true w i=true → i.val=if w then 11 else 7 := by
  cases w <;> decide

private theorem crossed_index (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    crossesIn true w i=true → i.val=if w then 12 else 8 := by
  cases w <;> decide

/-- Bridge-in is received only by the inserted bridge in the actual stock. -/
theorem station_bridge_in_unique (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown true (step s b).1 i=true)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t yp=some (internalLabel s b (.bridge false))) :
    t=(roleCell (bridgeRole s b i hc)).2 := by
  rcases station_internal_cells s b (.bridge false) t ht yp hf with ⟨j,rfl⟩ | he
  · have h := path_bridge_occurrence s b false j yp hf
    have hne : yp ≠ ym := by decide
    exact False.elim (hne h.2)
  · exact he

/-- Bridge-out is received only by the next translated source role; the
bridge's own output is on the other face. -/
theorem station_bridge_out_unique (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown true (step s b).1 i=true)
    (hn : i.val+1<(returnPoints true (step s b).1).length)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t yp=some (internalLabel s b (.bridge true))) :
    t=(roleCell (pathRole s b ⟨i.val+1,hn⟩)).2 := by
  rcases station_internal_cells s b (.bridge true) t ht yp hf with ⟨j,rfl⟩ | he
  · have hj := (path_bridge_occurrence s b true j yp hf).1
    have hi := crossing_index (step s b).1 i hc
    have hj := crossed_index (step s b).1 j hj
    have he : j=⟨i.val+1,hn⟩ := by
      apply Fin.ext
      change j.val=i.val+1
      split_ifs at hi hj <;> omega
    cases he
    rfl
  · rw [he] at hf
    have hd := bridge_occurrence s b true yp hf
    have hne : yp ≠ ym := by decide
    exact False.elim (hne hd)

/-- Actual bridge-in receiver fibre in the entire typed odd station stock. -/
theorem station_bridge_in_fibre (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown true (step s b).1 i=true) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (out s b (.intoBridge i hc)).opposite
      (some (port s b (.intoBridge i hc)))={(next s b (.intoBridge i hc)).2} := by
  have ho := crossing_out (step s b).1 i hc
  have hop : ym.opposite=yp := by decide
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    apply station_bridge_in_unique s b i hc t ht
    simpa [out,ho,hop,port] using hf
  · rintro rfl
    exact ⟨role_mem (bridgeRole s b i hc),edge_input s b (.intoBridge i hc)⟩

/-- Actual bridge-out receiver fibre in the entire typed odd station stock. -/
theorem station_bridge_out_fibre (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown true (step s b).1 i=true)
    (hn : i.val+1<(returnPoints true (step s b).1).length) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (out s b (.outOfBridge i hc hn)).opposite
      (some (port s b (.outOfBridge i hc hn)))={(next s b (.outOfBridge i hc hn)).2} := by
  have hop : ym.opposite=yp := by decide
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    apply station_bridge_out_unique s b i hc hn t ht
    simpa [out,hop,port] using hf
  · rintro rfl
    exact ⟨role_mem (pathRole s b ⟨i.val+1,hn⟩),edge_input s b (.outOfBridge i hc hn)⟩

end Tile.Construction.Prefix.ReturnReceiver
#print axioms Tile.Construction.Prefix.ReturnReceiver.path_occurrence

#print axioms Tile.Construction.Prefix.ReturnReceiver.station_path_source

#print axioms Tile.Construction.Prefix.ReturnReceiver.station_path_unique

#print axioms Tile.Construction.Prefix.ReturnReceiver.role_mem
#print axioms Tile.Construction.Prefix.ReturnReceiver.station_path_fibre

#print axioms Tile.Construction.Prefix.ReturnReceiver.station_bridge_in_unique
#print axioms Tile.Construction.Prefix.ReturnReceiver.station_bridge_out_unique

#print axioms Tile.Construction.Prefix.ReturnReceiver.station_bridge_in_fibre
#print axioms Tile.Construction.Prefix.ReturnReceiver.station_bridge_out_fibre
