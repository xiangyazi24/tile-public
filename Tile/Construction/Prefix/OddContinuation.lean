/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.PostLoRoute
public import Tile.Construction.Prefix.PolylineAdjacency

@[expose] public section


/-! Indexed occupied prefixes for the source marker and BACKWRITE routes.
The same recurrence feeds the finite route combinator for either path. -/

set_option autoImplicit false

namespace Tile.Construction.Prefix.OddContinuation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PostLoRoute
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station
open Tile.Construction.Prefix.Tail
open Tile.Construction.Prefix.ReturnPath Tile.Construction.Prefix.ResetReceivers
open Tile.Construction.Prefix.NativeReturn (Pt toward)

def edgeKey : Tile.Construction.Prefix.PrefixStructuralReader.Label → Option Bool
  | .markEdge true _ _ => some false
  | .backwriteEdge _ => some true
  | _ => none

private theorem edgeKey_none_of_detourKey_none (l : Label)
    (h : detourKey l=none) : edgeKey l=none := by
  cases l <;> try rfl
  case markEdge p next i =>
    cases p
    · rfl
    · change (some false : Option Bool)=none at h
      cases h
  case backwriteEdge i =>
    change (some true : Option Bool)=none at h
    cases h

private theorem noDetour_noEdge (t : PhysicalTile 3 Label)
    (h : NoDetour t) (d : Direction 3) : (t d).bind edgeKey=none := by
  have hd := h d
  cases ht : t d with
  | none => rfl
  | some l =>
    have hl : detourKey l=none := by simpa only [ht,Option.bind_some] using hd
    simpa only [ht,Option.bind_some] using edgeKey_none_of_detourKey_none l hl

private theorem lo_noEdge (s : State) (b : Bool) (d : Direction 3) :
    ((loCell s b).2 d).bind edgeKey=none := by
  cases hw : (step s b).1 <;> by_cases ht : hasTail s=true <;>
    by_cases hb : isTrigger s b=true <;>
    rcases d with ⟨a,sgn⟩ <;> fin_cases a <;> cases sgn <;>
    simp [loCell,oddLoRoleTile,nativeLoTile,Tile.Construction.Prefix.StationShift.northShift,
      Tile.Construction.Prefix.Store.sourceStoreY,wrapNative,Tile.Construction.Prefix.Store.tile2,
      hw,ht,hb,edgeKey,xp,xm,zm,zp,pos]

private theorem native_noEdge (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ nativePiece true s b)
    (d : Direction 3) : (t d).bind edgeKey=none := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact noDetour_noEdge _ (reader_noDetour s b r) d
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact noDetour_noEdge _ (store_source_noDetour s b q0 t0 hm) d
  · split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact noDetour_noEdge _ (double_noDetour s b i) d
    · simp at h
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact noDetour_noEdge _ (return_source_noDetour s b q0 t0 hm) d
  · have he : t=(loCell s b).2 := by
      simpa [Tile.Construction.Prefix.StationShift.shiftedLoTail,
          Tile.Construction.Prefix.NativeReturn.oddLoTail,
        loCell,oddLoRoleTile] using congrArg Prod.snd
          (List.mem_singleton.mp (show (q,t) ∈ [loCell s b] from h))
    rw [he]
    exact lo_noEdge s b d

/-- An internal marker or BACKWRITE edge in the full odd station stock must
come from one of those two source path constructors. -/
theorem station_edge_source (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (l : Label) (hl : edgeKey l≠none) (h : t d=some l) :
    (∃ s b i,t=markerTile true (step s b).2 i) ∨
      ∃ i,t=Tile.Construction.Prefix.Backwrite.backwriteTile i := by
  have hn : (t d).bind edgeKey≠none := by simpa only [h,Option.bind_some] using hl
  obtain ⟨s,b,q,ht⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  simp only [stationPiece,List.mem_append] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · exact False.elim (hn (native_noEdge s b q t ht d))
  · split_ifs at ht
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
      exact Or.inl ⟨s,b,i,(congrArg Prod.snd he).symm⟩
    · simp at ht
  · split_ifs at ht
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
      exact Or.inr ⟨i,(congrArg Prod.snd he).symm⟩
    · simp at ht
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
    cases he
    exact False.elim (hn (noDetour_noEdge _ (guide_noDetour s b _ i) d))
  · have he := List.mem_singleton.mp ht
    cases he
    exact False.elim (hn (noDetour_noEdge _ (fork_noDetour s b) d))

private theorem backwrite_not_markEdge (i : Fin 534) (d : Direction 3)
    (next : State) (j : Nat) :
    Tile.Construction.Prefix.Backwrite.backwriteTile i d ≠ some (.markEdge true next j) := by
  intro h
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile at h
  split_ifs at h
  · unfold Tile.Construction.Prefix.Backwrite.incoming at h
    split_ifs at h <;> cases h
  · unfold Tile.Construction.Prefix.Backwrite.outgoing at h
    split_ifs at h <;> cases h

private theorem marker_not_backwriteEdge (next : State) (i : Fin 90)
    (d : Direction 3) (j : Fin 533) :
    markerTile true next i d ≠ some (.backwriteEdge j) := by
  intro h
  unfold markerTile at h
  split_ifs at h
  · unfold markerIncoming at h
    split_ifs at h <;> cases h
  · unfold markerOutgoing at h
    split_ifs at h <;> cases h

/-- Full-stock source ownership of every indexed marker interior receiver. -/
theorem marker_edge_source (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (next : State) (j : Nat)
    (h : t d=some (.markEdge true next j)) :
    ∃ s b i,t=markerTile true (step s b).2 i := by
  rcases station_edge_source t ht d _ (by simp [edgeKey]) h with hm | ⟨i,he⟩
  · exact hm
  · rw [he] at h
    exact False.elim (backwrite_not_markEdge i d next j h)

/-- Full-stock source ownership of every indexed BACKWRITE interior receiver. -/
theorem backwrite_edge_source (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (j : Fin 533)
    (h : t d=some (.backwriteEdge j)) :
    ∃ i,t=Tile.Construction.Prefix.Backwrite.backwriteTile i := by
  rcases station_edge_source t ht d _ (by simp [edgeKey]) h with ⟨s,b,i,he⟩ | hb
  · rw [he] at h
    exact False.elim (marker_not_backwriteEdge _ i d j h)
  · exact hb

private theorem marker_edge_index (next₀ : State) (i : Fin 90)
    (d : Direction 3) (next : State) (j : Nat)
    (h : markerTile true next₀ i d=some (.markEdge true next j)) :
    next₀=next ∧ (i.val=j ∨ i.val=j+1) := by
  unfold markerTile at h
  split_ifs at h
  · unfold markerIncoming at h
    split_ifs at h with hi
    · cases h
    · have he := Option.some.inj h
      cases he
      exact ⟨rfl,Or.inr (by omega)⟩
  · unfold markerOutgoing at h
    split_ifs at h with hi
    · have he := Option.some.inj h
      cases he
      exact ⟨rfl,Or.inl rfl⟩
    · cases h

private theorem backwrite_edge_index (i : Fin 534) (d : Direction 3)
    (j : Fin 533)
    (h : Tile.Construction.Prefix.Backwrite.backwriteTile i d=some (.backwriteEdge j)) :
    i.val=j.val ∨ i.val=j.val+1 := by
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile at h
  split_ifs at h
  · unfold Tile.Construction.Prefix.Backwrite.incoming at h
    split_ifs at h with hi
    · cases h

    · have he := Option.some.inj h
      cases he
      apply Or.inr
      change i.val = (i.val - 1) + 1
      omega
  · unfold Tile.Construction.Prefix.Backwrite.outgoing at h
    split_ifs at h with hi
    · have he := Option.some.inj h
      cases he
      exact Or.inl rfl
    · cases h

/-- The full stock has at most the producer and successor source indices for
an internal marker edge; the queried face will select the successor. -/
theorem marker_edge_candidates (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (next : State) (j : Nat)
    (h : t d=some (.markEdge true next j)) :
    ∃ s b i, t=markerTile true (step s b).2 i ∧
      (step s b).2=next ∧ (i.val=j ∨ i.val=j+1) := by
  obtain ⟨s,b,i,he⟩ := marker_edge_source t ht d next j h
  have hi := marker_edge_index (step s b).2 i d next j (by simpa only [he] using h)
  exact ⟨s,b,i,he,hi⟩

/-- The analogous two-index reduction for every BACKWRITE interior edge. -/
theorem backwrite_edge_candidates (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (j : Fin 533)
    (h : t d=some (.backwriteEdge j)) :
    ∃ i, t=Tile.Construction.Prefix.Backwrite.backwriteTile i ∧
      (i.val=j.val ∨ i.val=j.val+1) := by
  obtain ⟨i,he⟩ := backwrite_edge_source t ht d j h
  exact ⟨i,he,backwrite_edge_index i d j (by simpa only [he] using h)⟩

/-- A producer marker's incoming face cannot carry its own outgoing edge key.
This is a source-constructor fact and does not inspect generated tiles. -/
private theorem marker_producer_not_receiver (next : State) (i : Fin 90)
    (d : Direction 3)
    (hd : d ≠ toward (markerPoint i) (markerNext i)) :
    markerTile true next i d ≠ some (.markEdge true next i.val) := by
  intro h
  unfold markerTile at h
  split_ifs at h with hin hout
  · unfold markerIncoming at h
    split_ifs at h with hz
    · cases h
    · have he := Option.some.inj h
      injection he with _ _ heIdx
      omega

/-- On a face distinct from the producer's outgoing face, the only source
index carrying marker edge j is its successor j+1. -/
theorem marker_edge_successor (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (next : State) (j : Nat) (hj : j + 1 < 90)
    (hd : d ≠ toward (markerPoint ⟨j, by omega⟩)
      (markerNext ⟨j, by omega⟩))
    (h : t d = some (.markEdge true next j)) :
    t = markerTile true next ⟨j+1,hj⟩ := by
  obtain ⟨s,b,i,he,hn,hi⟩ := marker_edge_candidates t ht d next j h
  rcases hi with hi | hi
  · have hie : i = ⟨j, by omega⟩ := Fin.ext hi
    rw [hie,hn] at he
    rw [he] at h
    exact False.elim (marker_producer_not_receiver next ⟨j,by omega⟩ d hd h)
  · have hie : i = ⟨j+1,hj⟩ := Fin.ext hi
    simpa only [hie,hn] using he

private theorem backwrite_producer_not_receiver (j : Fin 533)
    (d : Direction 3)
    (hd : d ≠ toward
      (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val, by omega⟩)
      (Tile.Construction.Prefix.Backwrite.successor ⟨j.val, by omega⟩)) :
    Tile.Construction.Prefix.Backwrite.backwriteTile ⟨j.val, by omega⟩ d ≠
      some (.backwriteEdge j) := by
  intro h
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile at h
  split_ifs at h with hin hout
  · unfold Tile.Construction.Prefix.Backwrite.incoming at h
    split_ifs at h with hz
    · cases h
    · have he := Option.some.inj h
      injection he with heIdx
      have hv := congrArg Fin.val heIdx
      change j.val - 1 = j.val at hv
      change j.val ≠ 0 at hz
      omega

/-- The queried nonproducer face narrows every BACKWRITE edge receiver to its
unique successor source index. -/
theorem backwrite_edge_successor (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (j : Fin 533)
    (hd : d ≠ toward
      (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val, by omega⟩)
      (Tile.Construction.Prefix.Backwrite.successor ⟨j.val, by omega⟩))
    (h : t d = some (.backwriteEdge j)) :
    t = Tile.Construction.Prefix.Backwrite.backwriteTile ⟨j.val+1,by omega⟩ := by
  obtain ⟨i,he,hi⟩ := backwrite_edge_candidates t ht d j h
  rcases hi with hi | hi
  · have hie : i = ⟨j.val,by omega⟩ := Fin.ext hi
    rw [hie] at he
    rw [he] at h
    exact False.elim (backwrite_producer_not_receiver j d hd h)
  · have hie : i = ⟨j.val+1,by omega⟩ := Fin.ext hi
    simpa only [hie] using he

/-- Source ownership yields the full-stock marker edge fibre once geometry
supplies the opposite queried face and the successor input face. -/
theorem marker_edge_fibre_of_faces (s : State) (b : Bool)
    (hs : hasTail s = true) (j : Nat) (hj : j + 1 < 90)
    (d : Direction 3)
    (hd : d ≠ toward (markerPoint ⟨j,by omega⟩)
      (markerNext ⟨j,by omega⟩))
    (hrecv : (markerCell s b ⟨j+1,hj⟩).2 d =
      some (.markEdge true (step s b).2 j)) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre d
      (some (.markEdge true (step s b).2 j)) =
      {(markerCell s b ⟨j+1,hj⟩).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact marker_edge_successor t ht d _ j hj hd hf
  · intro he
    subst t
    exact ⟨marker_mem s b hs _,hrecv⟩

/-- The same exact full-stock fibre reduction for BACKWRITE source edges. -/
theorem backwrite_edge_fibre_of_faces (s : State) (b : Bool)
    (hs : isTrigger s b = true) (j : Fin 533) (d : Direction 3)
    (hd : d ≠ toward
      (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
      (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩))
    (hrecv : (backwriteCell ⟨j.val+1,by omega⟩).2 d =
      some (.backwriteEdge j)) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre d (some (.backwriteEdge j)) =
      {(backwriteCell ⟨j.val+1,by omega⟩).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact backwrite_edge_successor t ht d j hd hf
  · intro he
    subst t
    exact ⟨backwrite_mem s b hs _,hrecv⟩

/-- For the actual outgoing face, only the successor input-face equation
remains; the producer-face exclusion follows from direction reversal. -/
theorem marker_edge_fibre_of_successor_input (s : State) (b : Bool)
    (hs : hasTail s = true) (j : Nat) (hj : j + 1 < 90)
    (hrecv : (markerCell s b ⟨j+1,hj⟩).2
      (toward (markerPoint ⟨j,by omega⟩)
        (markerNext ⟨j,by omega⟩)).opposite =
      some (.markEdge true (step s b).2 j)) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre
      (toward (markerPoint ⟨j,by omega⟩)
        (markerNext ⟨j,by omega⟩)).opposite
      (some (.markEdge true (step s b).2 j)) =
      {(markerCell s b ⟨j+1,hj⟩).2} := by
  apply marker_edge_fibre_of_faces s b hs j hj _
  · exact Direction.opposite_ne_self _
  · exact hrecv

theorem backwrite_edge_fibre_of_successor_input (s : State) (b : Bool)
    (hs : isTrigger s b = true) (j : Fin 533)
    (hrecv : (backwriteCell ⟨j.val+1,by omega⟩).2
      (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
        (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩)).opposite =
      some (.backwriteEdge j)) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre
      (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
        (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩)).opposite
      (some (.backwriteEdge j)) =
      {(backwriteCell ⟨j.val+1,by omega⟩).2} := by
  apply backwrite_edge_fibre_of_faces s b hs j _
  · exact Direction.opposite_ne_self _
  · exact hrecv

/-- The marker source emits the same indexed glue that its next source role
receives on the geometric opposite face. -/
theorem marker_successor_input (s : State) (b : Bool)
    (j : Nat) (hj : j + 1 < 90) :
    (markerCell s b ⟨j+1,hj⟩).2
      (toward (markerPoint ⟨j,by omega⟩)
        (markerNext ⟨j,by omega⟩)).opposite =
      some (.markEdge true (step s b).2 j) := by
  have hnext : markerNext ⟨j,by omega⟩ = markerPoint ⟨j+1,hj⟩ := by
    unfold markerNext
    simp only [hj,dite_true]
  have hprev : markerPrev ⟨j+1,hj⟩ = markerPoint ⟨j,by omega⟩ := by
    unfold markerPrev
    simp only [show j+1 ≠ 0 by omega,ite_false]
    congr 1
  have hface := (Tile.Construction.Prefix.PolylineAdjacency.marker_indexed_geometry j hj).2
  have hinput :
      (toward (markerPoint ⟨j,by omega⟩)
        (markerNext ⟨j,by omega⟩)).opposite =
      toward (markerPoint ⟨j+1,hj⟩) (markerPrev ⟨j+1,hj⟩) := by
    rw [hnext,hprev]
    exact hface.symm
  change markerTile true (step s b).2 ⟨j+1,hj⟩
    (toward (markerPoint ⟨j,by omega⟩)
      (markerNext ⟨j,by omega⟩)).opposite = _
  rw [hinput]
  simp [markerTile,markerIncoming]

theorem backwrite_successor_input (j : Fin 533) :
    (backwriteCell ⟨j.val+1,by omega⟩).2
      (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
        (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩)).opposite =
      some (.backwriteEdge j) := by
  have hnext : Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩ =
      Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val+1,by omega⟩ := by
    unfold Tile.Construction.Prefix.Backwrite.successor
    simp only [show j.val + 1 < 534 by omega,dite_true]
  have hprev : Tile.Construction.Prefix.Backwrite.predecessor ⟨j.val+1,by omega⟩ =
      Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩ := by
    unfold Tile.Construction.Prefix.Backwrite.predecessor
    simp only [show j.val + 1 ≠ 0 by omega,ite_false]
    congr 1
  have hface :=
    (Tile.Construction.Prefix.PolylineAdjacency.backwrite_indexed_geometry j.val (by omega)).2
  have hinput :
      (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
        (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩)).opposite =
      toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val+1,by omega⟩)
        (Tile.Construction.Prefix.Backwrite.predecessor ⟨j.val+1,by omega⟩) := by
    rw [hnext,hprev]
    exact hface.symm
  change Tile.Construction.Prefix.Backwrite.backwriteTile ⟨j.val+1,by omega⟩
    (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
      (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩)).opposite = _
  rw [hinput]
  simp [Tile.Construction.Prefix.Backwrite.backwriteTile,
      Tile.Construction.Prefix.Backwrite.incoming]

/-- Exact full-stock marker interior receiver at every source index. -/
theorem marker_edge_fibre (s : State) (b : Bool)
    (hs : hasTail s = true) (j : Nat) (hj : j + 1 < 90) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre
      (toward (markerPoint ⟨j,by omega⟩)
        (markerNext ⟨j,by omega⟩)).opposite
      (some (.markEdge true (step s b).2 j)) =
      {(markerCell s b ⟨j+1,hj⟩).2} := by
  exact marker_edge_fibre_of_successor_input s b hs j hj
    (marker_successor_input s b j hj)

/-- Exact full-stock BACKWRITE interior receiver at every source index. -/
theorem backwrite_edge_fibre (s : State) (b : Bool)
    (hs : isTrigger s b = true) (j : Fin 533) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre
      (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
        (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩)).opposite
      (some (.backwriteEdge j)) =
      {(backwriteCell ⟨j.val+1,by omega⟩).2} := by
  exact backwrite_edge_fibre_of_successor_input s b hs j
    (backwrite_successor_input j)

def prefixOccupied {n : Nat} (base : Finset (Position 3))
    (move : Fin n → Position 3 ×
        PhysicalTile 3 Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (j : Nat) : Finset (Position 3) :=
  base ∪ ((Finset.univ.filter (fun i : Fin n => i.val < j)).image (fun i => (move i).1))

/-- Advancing an indexed source route inserts precisely its current cell. -/
theorem prefixOccupied_succ {n : Nat} (base : Finset (Position 3))
    (move : Fin n → Position 3 ×
        PhysicalTile 3 Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (j : Nat) (hj : j < n) :
    prefixOccupied base move (j + 1) =
      insert (move ⟨j, hj⟩).1 (prefixOccupied base move j) := by
  ext q
  simp only [prefixOccupied, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro (h | ⟨i, hi, he⟩)
    · exact Or.inr (Or.inl h)
    · by_cases hij : i.val = j
      · left
        have hi' : i = ⟨j, hj⟩ := Fin.ext hij
        simpa [hi'] using he.symm
      · right; right
        exact ⟨i, by omega, he⟩
  · rintro (h | h | ⟨i, hi, he⟩)
    · right
      exact ⟨⟨j, hj⟩, by simp, h.symm⟩
    · exact Or.inl h
    · right
      exact ⟨i, by omega, he⟩

theorem prefixOccupied_zero {n : Nat} (base : Finset (Position 3))
    (move : Fin n → Position 3 ×
        PhysicalTile 3 Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    prefixOccupied base move 0 = base := by
  simp [prefixOccupied]

/-- Every marker role is fresh against its actual post-LO base and strict
source prefix. -/
theorem marker_prefix_fresh (s : State) (b final : Bool) (i : Fin 90) :
    (markerCell s b i).1 ∉
      prefixOccupied (insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 true)) (markerCell s b) i.val := by
  exact marker_occupied_prefix_fresh s b final i

/-- The same source-indexed freshness holds on the trigger BACKWRITE branch. -/
theorem backwrite_prefix_fresh (b final w : Bool) (i : Fin 534) :
    (backwriteCell i).1 ∉
      prefixOccupied (insert (pos 7 1 0) (postLoOccupied b final w false))
        backwriteCell i.val := by
  exact backwrite_occupied_prefix_fresh b final w i

private theorem pt_of_pos_eq {q r : Tile.Construction.Prefix.NativeReturn.Pt}
    (h : pos q.1 q.2.1 q.2.2 = pos r.1 r.2.1 r.2.2) : q = r := by
  apply Prod.ext
  · simpa [pos] using congr_fun h 0
  · apply Prod.ext
    · simpa [pos] using congr_fun h 1
    · simpa [pos] using congr_fun h 2

/-- A simple adjacent source chain cannot immediately reverse direction: its
predecessor and successor occur at distinct source indices. -/
private theorem chain_noUturn (xs : List Pt)
    (hc : Tile.Construction.Prefix.PolylineAdjacency.Chain xs) (hn : xs.Nodup)
    (j : Nat) (hj : j + 2 < xs.length) :
    toward (xs[j+1]'(by omega)) (xs[j]'(by omega)) ≠
      toward (xs[j+1]'(by omega)) (xs[j+2]'hj) := by
  have hl := Tile.Construction.Prefix.PolylineAdjacency.chain_indexed xs hc j (by omega)
  have hr := Tile.Construction.Prefix.PolylineAdjacency.chain_indexed xs hc (j+1) (by omega)
  have hprev := Tile.Construction.Prefix.PolylineAdjacency.Link.geometry hl
  have hnext := Tile.Construction.Prefix.PolylineAdjacency.Link.geometry hr
  change nbr (pos (xs[j]'(by omega)).1 (xs[j]'(by omega)).2.1
      (xs[j]'(by omega)).2.2)
    (toward (xs[j]'(by omega)) (xs[j+1]'(by omega))) =
    pos (xs[j+1]'(by omega)).1 (xs[j+1]'(by omega)).2.1
      (xs[j+1]'(by omega)).2.2 at hprev
  change nbr (pos (xs[j+1]'(by omega)).1 (xs[j+1]'(by omega)).2.1
      (xs[j+1]'(by omega)).2.2)
    (toward (xs[j+1]'(by omega)) (xs[j+2]'hj)) =
    pos (xs[j+2]'hj).1 (xs[j+2]'hj).2.1 (xs[j+2]'hj).2.2 at hnext
  have hrev := hl.2.2.2
  intro he
  have hback :
      nbr (pos (xs[j+1]'(by omega)).1 (xs[j+1]'(by omega)).2.1
        (xs[j+1]'(by omega)).2.2)
        (toward (xs[j+1]'(by omega)) (xs[j]'(by omega))) =
      pos (xs[j]'(by omega)).1 (xs[j]'(by omega)).2.1
        (xs[j]'(by omega)).2.2 := by
    rw [hrev,← hprev]
    exact nbr_nbr_opposite _ _
  rw [he] at hback
  have hp : xs[j]'(by omega) = xs[j+2]'hj := pt_of_pos_eq (hback.symm.trans hnext)
  have hi := hn.getElem_inj_iff.mp hp
  omega

private theorem marker_noUturn (j : Fin 90) (hj : j.val + 1 < 90) :
    toward (markerPoint j) (markerPrev j) ≠
      toward (markerPoint j) (markerNext j) := by
  by_cases hz : j.val = 0
  · have he : j = 0 := Fin.ext hz
    subst j
    decide
  · have h := chain_noUturn markerPoints
      Tile.Construction.Prefix.PolylineAdjacency.markerPoints_chain
      Tile.Construction.Prefix.PathGeometry.markerPoints_nodup (j.val-1)
      (by simpa [marker_length] using (show j.val - 1 + 2 < 90 by omega))
    have he1 : j.val - 1 + 1 = j.val := by omega
    have he2 : j.val - 1 + 2 = j.val + 1 := by omega
    simp only [he1,he2] at h
    have hp : markerPrev j = markerPoint ⟨j.val-1,by omega⟩ := by
      simp [markerPrev,hz]
    have hn : markerNext j = markerPoint ⟨j.val+1,hj⟩ := by
      simp [markerNext,hj]
    rw [hp,hn]
    exact h

private theorem backwrite_noUturn (j : Fin 534) (hj : j.val + 1 < 534) :
    toward (Tile.Construction.Prefix.Backwrite.backwritePoint j)
      (Tile.Construction.Prefix.Backwrite.predecessor j) ≠
    toward (Tile.Construction.Prefix.Backwrite.backwritePoint j)
      (Tile.Construction.Prefix.Backwrite.successor j) := by
  by_cases hz : j.val = 0
  · have he : j = 0 := Fin.ext hz
    subst j
    decide
  · have h := chain_noUturn Tile.Construction.Prefix.Backwrite.backwritePoints
      Tile.Construction.Prefix.PolylineAdjacency.backwritePoints_chain
      Tile.Construction.Prefix.PathGeometry.backwritePoints_nodup (j.val-1)
      (by simpa [Tile.Construction.Prefix.Backwrite.backwrite_length] using
        (show j.val - 1 + 2 < 534 by omega))
    have he1 : j.val - 1 + 1 = j.val := by omega
    have he2 : j.val - 1 + 2 = j.val + 1 := by omega
    simp only [he1,he2] at h
    have hp : Tile.Construction.Prefix.Backwrite.predecessor j =
        Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val-1,by omega⟩ := by
      simp [Tile.Construction.Prefix.Backwrite.predecessor,hz]
    have hn : Tile.Construction.Prefix.Backwrite.successor j =
        Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val+1,hj⟩ := by
      simp [Tile.Construction.Prefix.Backwrite.successor,hj]
    rw [hp,hn]
    exact h

/-- Exact source glue on every marker interior output face. -/
theorem marker_edge_output (s : State) (b : Bool) (j : Fin 90)
    (hj : j.val + 1 < 90) :
    (markerCell s b j).2
      (toward (markerPoint j) (markerNext j)) =
      some (.markEdge true (step s b).2 j.val) := by
  change markerTile true (step s b).2 j
    (toward (markerPoint j) (markerNext j)) = _
  have hd : toward (markerPoint j) (markerNext j) ≠
      toward (markerPoint j) (markerPrev j) := (marker_noUturn j hj).symm
  simp [markerTile,hd,markerOutgoing,hj]

/-- Exact source glue on every BACKWRITE interior output face. -/
theorem backwrite_edge_output (j : Fin 533) :
    (backwriteCell ⟨j.val,by omega⟩).2
      (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
        (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩)) =
      some (.backwriteEdge j) := by
  change Tile.Construction.Prefix.Backwrite.backwriteTile ⟨j.val,by omega⟩
    (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
      (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩)) = _
  have hj : j.val + 1 < 534 := by have := j.isLt; omega
  have hd : toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
      (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩) ≠
      toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
        (Tile.Construction.Prefix.Backwrite.predecessor ⟨j.val,by omega⟩) :=
    (backwrite_noUturn ⟨j.val,by omega⟩ hj).symm
  simp [Tile.Construction.Prefix.Backwrite.backwriteTile,hd,
    Tile.Construction.Prefix.Backwrite.outgoing,hj]

/-- The marker input face points to LO at role zero and to the immediately
preceding source marker at every later role, both already occupied. -/
theorem marker_predecessor_occupied (s : State) (b final : Bool)
    (j : Fin 90) :
    nbr (markerCell s b j).1 (toward (markerPoint j) (markerPrev j)) ∈
      prefixOccupied (insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 true)) (markerCell s b) j.val := by
  by_cases hz : j.val = 0
  · have he : j = 0 := Fin.ext hz
    subst j
    have hp : nbr (markerCell s b 0).1
        (toward (markerPoint 0) (markerPrev 0)) = pos 7 1 0 := by
      change nbr (pos (markerPoint 0).1 (markerPoint 0).2.1
        (markerPoint 0).2.2) (toward (markerPoint 0) (markerPrev 0)) = _
      decide
    rw [hp]
    change pos 7 1 0 ∈ insert (pos 7 1 0)
      (postLoOccupied b final (step s b).1 true) ∪ _
    exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  · have hj : j.val - 1 + 1 < 90 := by have := j.isLt; omega
    have hg := Tile.Construction.Prefix.PolylineAdjacency.marker_indexed_geometry
      (j.val-1) hj
    have hprev : markerPrev j = markerPoint ⟨j.val-1,by omega⟩ := by
      simp [markerPrev,hz]
    have he : j.val - 1 + 1 = j.val := by omega
    have hrev : nbr (markerCell s b j).1
        (toward (markerPoint j) (markerPrev j)) =
        (markerCell s b ⟨j.val-1,by omega⟩).1 := by
      rw [hprev]
      have hpos := hg.1
      have hdir := hg.2
      simp only [he] at hpos hdir
      change nbr (pos (markerPoint ⟨j.val-1,by omega⟩).1
        (markerPoint ⟨j.val-1,by omega⟩).2.1
        (markerPoint ⟨j.val-1,by omega⟩).2.2)
        (toward (markerPoint ⟨j.val-1,by omega⟩) (markerPoint j)) =
        pos (markerPoint j).1 (markerPoint j).2.1
          (markerPoint j).2.2 at hpos
      change nbr (pos (markerPoint j).1 (markerPoint j).2.1
        (markerPoint j).2.2)
        (toward (markerPoint j) (markerPoint ⟨j.val-1,by omega⟩)) = _
      rw [hdir,← hpos]
      exact nbr_nbr_opposite _ _
    rw [hrev]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨⟨j.val-1,by omega⟩,?_,rfl⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    omega

/-- Every BACKWRITE input points to the occupied LO parent or an earlier source role. -/
theorem backwrite_predecessor_occupied (b final w : Bool)
    (j : Fin 534) :
    nbr (backwriteCell j).1 (toward (Tile.Construction.Prefix.Backwrite.backwritePoint j)
        (Tile.Construction.Prefix.Backwrite.predecessor j)) ∈
      prefixOccupied (insert (pos 7 1 0)
        (postLoOccupied b final w false)) (backwriteCell) j.val := by
  by_cases hz : j.val = 0
  · have he : j = 0 := Fin.ext hz
    subst j
    have hp : nbr (backwriteCell 0).1
        (toward (Tile.Construction.Prefix.Backwrite.backwritePoint 0)
            (Tile.Construction.Prefix.Backwrite.predecessor 0)) = pos 7 1 0 := by
      change nbr (pos (Tile.Construction.Prefix.Backwrite.backwritePoint 0).1
          (Tile.Construction.Prefix.Backwrite.backwritePoint 0).2.1
        (Tile.Construction.Prefix.Backwrite.backwritePoint 0).2.2)
            (toward (Tile.Construction.Prefix.Backwrite.backwritePoint 0)
            (Tile.Construction.Prefix.Backwrite.predecessor 0)) = _
      decide
    rw [hp]
    change pos 7 1 0 ∈ insert (pos 7 1 0)
      (postLoOccupied b final w false) ∪ _
    exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  · have hj : j.val - 1 + 1 < 534 := by have := j.isLt; omega
    have hg := Tile.Construction.Prefix.PolylineAdjacency.backwrite_indexed_geometry
      (j.val-1) hj
    have hprev : Tile.Construction.Prefix.Backwrite.predecessor j =
        Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val-1,by omega⟩ := by
      simp [Tile.Construction.Prefix.Backwrite.predecessor,hz]
    have he : j.val - 1 + 1 = j.val := by omega
    have hrev : nbr (backwriteCell j).1
        (toward (Tile.Construction.Prefix.Backwrite.backwritePoint j)
            (Tile.Construction.Prefix.Backwrite.predecessor j)) =
        (backwriteCell ⟨j.val-1,by omega⟩).1 := by
      rw [hprev]
      have hpos := hg.1
      have hdir := hg.2
      simp only [he] at hpos hdir
      change nbr (pos (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val-1,by omega⟩).1
        (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val-1,by omega⟩).2.1
        (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val-1,by omega⟩).2.2)
        (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val-1,by omega⟩)
            (Tile.Construction.Prefix.Backwrite.backwritePoint j)) =
        pos (Tile.Construction.Prefix.Backwrite.backwritePoint j).1
            (Tile.Construction.Prefix.Backwrite.backwritePoint j).2.1
          (Tile.Construction.Prefix.Backwrite.backwritePoint j).2.2 at hpos
      change nbr (pos (Tile.Construction.Prefix.Backwrite.backwritePoint j).1
          (Tile.Construction.Prefix.Backwrite.backwritePoint j).2.1
        (Tile.Construction.Prefix.Backwrite.backwritePoint j).2.2)
        (toward (Tile.Construction.Prefix.Backwrite.backwritePoint j)
            (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val-1,by omega⟩)) = _
      rw [hdir,← hpos]
      exact nbr_nbr_opposite _ _
    rw [hrev]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨⟨j.val-1,by omega⟩,?_,rfl⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    omega

/-- Every non-output marker port is either its occupied input or blank. -/
theorem marker_edge_other (S : System 3 Label)
    (s : State) (b final : Bool) (j : Fin 90)
    (hj : j.val + 1 < 90) (d : Direction 3)
    (hd : d ≠ toward (markerPoint j) (markerNext j)) :
    nbr (markerCell s b j).1 d ∈
      prefixOccupied (insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 true)) (markerCell s b) j.val ∨
      indexedIncoming S (canonicalIndex S.tileSet) (markerCell s b j).2 d = ∅ := by
  by_cases hi : d = toward (markerPoint j) (markerPrev j)
  · left
    simpa only [hi] using marker_predecessor_occupied s b final j
  · right
    have hb : (markerCell s b j).2 d = none := by
      change markerTile true (step s b).2 j d = none
      simp [markerTile,hi,hd]
    simp [indexedIncoming,hb]

/-- Every non-output BACKWRITE port is either its occupied input or blank. -/
theorem backwrite_edge_other (S : System 3 Label)
    (b final w : Bool) (j : Fin 534)
    (d : Direction 3)
    (hd : d ≠ toward (Tile.Construction.Prefix.Backwrite.backwritePoint j)
      (Tile.Construction.Prefix.Backwrite.successor j)) :
    nbr (backwriteCell j).1 d ∈
      prefixOccupied (insert (pos 7 1 0)
        (postLoOccupied b final w false)) backwriteCell j.val ∨
      indexedIncoming S (canonicalIndex S.tileSet) (backwriteCell j).2 d = ∅ := by
  by_cases hi : d = toward (Tile.Construction.Prefix.Backwrite.backwritePoint j)
      (Tile.Construction.Prefix.Backwrite.predecessor j)
  · left
    simpa only [hi] using backwrite_predecessor_occupied b final w j
  · right
    have hb : (backwriteCell j).2 d = none := by
      change Tile.Construction.Prefix.Backwrite.backwriteTile j d = none
      simp [Tile.Construction.Prefix.Backwrite.backwriteTile,hi,hd]
    simp [indexedIncoming,hb]

/-- Source-indexed marker interior, conditional only on physical glue strength. -/
theorem marker_edge_localStep (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s = true)
    (j : Fin 90) (hj : j.val + 1 < 90)
    (hstrength : 0 < S.glue.strength (.markEdge true (step s b).2 j.val)) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (prefixOccupied (insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 true)) (markerCell s b) j.val)
      ⟨markerCell s b j,toward (markerPoint j) (markerNext j),
        markerCell s b ⟨j.val+1,hj⟩⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · have hn : markerNext j = markerPoint ⟨j.val+1,hj⟩ := by
      simp [markerNext,hj]
    rw [hn]
    have hg := (Tile.Construction.Prefix.PolylineAdjacency.marker_indexed_geometry j.val hj).1
    change nbr (pos (markerPoint j).1 (markerPoint j).2.1 (markerPoint j).2.2)
      (toward (markerPoint j) (markerPoint ⟨j.val+1,hj⟩)) =
      pos (markerPoint ⟨j.val+1,hj⟩).1
        (markerPoint ⟨j.val+1,hj⟩).2.1
        (markerPoint ⟨j.val+1,hj⟩).2.2
    exact hg
  · have hf := marker_prefix_fresh s b final ⟨j.val+1,hj⟩
    rw [prefixOccupied_succ _ _ j.val j.isLt] at hf
    exact fun hm => hf (Finset.mem_insert_of_mem hm)
  · change indexedIncoming S _ (markerCell s b j).2 _ = _
    have ho := marker_edge_output s b j hj
    simp only [indexedIncoming,ho,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup
        ((toward (markerPoint j) (markerNext j)).opposite,
          some (.markEdge true (step s b).2 j.val)) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre
          (toward (markerPoint j) (markerNext j)).opposite
          (some (.markEdge true (step s b).2 j.val)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
        Tile.Construction.Family.Family.mem_fibre,hstock]
    rw [hi]
    exact marker_edge_fibre s b hs j.val hj
  · exact marker_edge_other S s b final j hj

/-- Source-indexed BACKWRITE interior, conditional only on physical glue strength. -/
theorem backwrite_edge_localStep (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : isTrigger s b = true)
    (j : Fin 533)
    (hstrength : 0 < S.glue.strength (.backwriteEdge j)) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (prefixOccupied (insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 false)) backwriteCell j.val)
      ⟨backwriteCell ⟨j.val,by omega⟩,
        toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
          (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩),
        backwriteCell ⟨j.val+1,by omega⟩⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · have hj : j.val + 1 < 534 := by have := j.isLt; omega
    have hn : Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩ =
        Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val+1,hj⟩ := by
      simp [Tile.Construction.Prefix.Backwrite.successor,hj]
    rw [hn]
    have hg := (Tile.Construction.Prefix.PolylineAdjacency.backwrite_indexed_geometry j.val hj).1
    change nbr (pos (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩).1
      (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩).2.1
      (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩).2.2)
      (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
        (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val+1,hj⟩)) =
      pos (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val+1,hj⟩).1
        (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val+1,hj⟩).2.1
        (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val+1,hj⟩).2.2
    exact hg
  · have hf := backwrite_prefix_fresh b final (step s b).1 ⟨j.val+1,by omega⟩
    rw [prefixOccupied_succ _ _ j.val (by omega : j.val < 534)] at hf
    exact fun hm => hf (Finset.mem_insert_of_mem hm)
  · change indexedIncoming S _ (backwriteCell ⟨j.val,by omega⟩).2 _ = _
    have ho := backwrite_edge_output j
    simp only [indexedIncoming,ho,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup
        ((toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
          (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩)).opposite,
          some (.backwriteEdge j)) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre
          (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
            (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩)).opposite
          (some (.backwriteEdge j)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
        Tile.Construction.Family.Family.mem_fibre,hstock]
    rw [hi]
    exact backwrite_edge_fibre s b hs j
  · intro d hd
    exact backwrite_edge_other S b final (step s b).1 ⟨j.val,by omega⟩
      d hd

/-- Entire source-indexed marker interior route, starting at marker role zero. -/
theorem marker_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s = true)
    (hstrength : ∀ j : Fin 90, j.val + 1 < 90 →
      0 < S.glue.strength (.markEdge true (step s b).2 j.val)) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (pos 7 1 0) (postLoOccupied b final (step s b).1 true))
      (List.ofFn (markerCell s b)) := by
  let base := insert (pos 7 1 0) (postLoOccupied b final (step s b).1 true)
  let occupied := prefixOccupied base (markerCell s b)
  have hstep : ∀ j (hj : j+1<90), ∃ out,
      LocalStepOK S (canonicalIndex S.tileSet) (occupied j)
        ⟨markerCell s b ⟨j,by omega⟩,out,markerCell s b ⟨j+1,hj⟩⟩ := by
    intro j hj
    exact ⟨toward (markerPoint ⟨j,by omega⟩)
      (markerNext ⟨j,by omega⟩),
      marker_edge_localStep S hstock s b final hs ⟨j,by omega⟩ hj
        (hstrength ⟨j,by omega⟩ hj)⟩
  have hoccupied : ∀ j (hj : j<90), occupied (j+1) =
      insert (markerCell s b ⟨j,hj⟩).1 (occupied j) := by
    intro j hj
    exact prefixOccupied_succ _ _ j hj
  have hr := Tile.Construction.Prefix.StoreSchedule.route_ofFn S (canonicalIndex S.tileSet) 90
    (markerCell s b) occupied hstep hoccupied
  simpa only [occupied,prefixOccupied_zero,base] using hr

/-- The source guide positions identify their indices, independent of the
first-role input patch. -/
theorem guide_position_injective (s : State) (b : Bool) :
    Function.Injective (fun i : Fin 63 => (guideCell s b i).1) := by
  intro i j he
  have hp : Tile.Construction.Prefix.Guide.thisPoint i =
      Tile.Construction.Prefix.Guide.thisPoint j :=
    pt_of_pos_eq he
  have hnodup := Tile.Construction.Prefix.PathGeometry.guidePoints_drop_one_nodup
  have hi : i.val < (Tile.Construction.Prefix.Guide.guidePoints.drop 1).length := by
    simp [Tile.Construction.Prefix.Guide.guide_length]
    omega
  have hj : j.val < (Tile.Construction.Prefix.Guide.guidePoints.drop 1).length := by
    simp [Tile.Construction.Prefix.Guide.guide_length]
    omega
  have hp' : (Tile.Construction.Prefix.Guide.guidePoints.drop 1)[i.val]'hi =
      (Tile.Construction.Prefix.Guide.guidePoints.drop 1)[j.val]'hj := by
    simpa only [List.getElem_drop, Tile.Construction.Prefix.Guide.thisPoint,
      Tile.Construction.Prefix.Guide.sourcePoint, Nat.add_comm] using hp
  exact Fin.ext (hnodup.getElem_inj_iff.mp hp')

/-- Every guide role is fresh relative to earlier guide source roles. -/
theorem guide_strict_prefix_fresh (s : State) (b : Bool) (i : Fin 63) :
    (guideCell s b i).1 ∉
      ((Finset.univ.filter (fun j : Fin 63 => j.val < i.val)).image
        (fun j => (guideCell s b j).1)) := by
  intro hm
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
  have hij := guide_position_injective s b he
  have hj := (Finset.mem_filter.mp hj).2
  subst j
  omega

#print axioms prefixOccupied_succ
#print axioms station_edge_source
#print axioms marker_edge_source
#print axioms backwrite_edge_source
#print axioms marker_edge_candidates
#print axioms backwrite_edge_candidates
#print axioms marker_edge_successor
#print axioms backwrite_edge_successor
#print axioms marker_edge_fibre_of_faces
#print axioms backwrite_edge_fibre_of_faces
#print axioms marker_edge_fibre_of_successor_input
#print axioms backwrite_edge_fibre_of_successor_input
#print axioms marker_successor_input
#print axioms backwrite_successor_input
#print axioms marker_edge_fibre
#print axioms backwrite_edge_fibre
#print axioms marker_prefix_fresh
#print axioms backwrite_prefix_fresh
#print axioms marker_edge_output
#print axioms backwrite_edge_output
#print axioms guide_position_injective
#print axioms marker_predecessor_occupied
#print axioms backwrite_predecessor_occupied
#print axioms marker_edge_other
#print axioms backwrite_edge_other
#print axioms marker_edge_localStep
#print axioms backwrite_edge_localStep
#print axioms marker_routeOK
#print axioms guide_strict_prefix_fresh

end Tile.Construction.Prefix.OddContinuation
