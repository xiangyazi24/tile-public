/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralReturnBridge

@[expose] public section


/-! The ordinary indexed edges of the actual native DELAY return path.
The sole north17 crossing is handled by the two bridge LocalSteps. -/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralReturnRoute

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralReturn
open Tile.Section4.U4.DelayStructuralStation
open Tile.Section4.U4.DelayStructuralInventory
open Tile.Section4.U4.DelayStructuralReturnIndexed
open Tile.Section4.U4.DelayStructuralReturnReceivers
open Tile.Section4.U4.DelayStructuralReturnBridge
open Tile.Section4.U4.DelayStructuralStore
open Tile.Section4.U4.DelayStructuralPassRouteRun
open Tile.Section4.U4.DelayStructuralGuide
open Tile.Section4.U4.DelayStructuralReader
open Tile.Section4.U4.DelayStructuralReaderRoute
open Tile.Section4.U4.DelayStructuralStorePrefix
open Tile.Section4.U4.DelayStructuralStoreBridge
open Tile.Section4.U4.DelayStructuralStoreCorner

def outputDir (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Direction 3 :=
  Tile.Section4.U4.FanStructuralGuide.toward
    (returnPoint p w i) (successor p w i)

def inputDir (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Direction 3 :=
  Tile.Section4.U4.FanStructuralGuide.toward
    (returnPoint p w i) (predecessor p w i)

theorem ordinary_output_face (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : i.val + 1 < (returnPoints p (delta s b).1).length)
    (hn : crossesDown p (delta s b).1 i = false) :
    (returnMove μ p s b i).2 (outputDir p (delta s b).1 i) =
      some (.north μ (.returnPath (transitionOf p s b) (i.val + 1))) := by
  have hneq : inputDir p (delta s b).1 i ≠
      outputDir p (delta s b).1 i := return_no_reverse p (delta s b).1 i
  have hpatch : ¬(crossesIn p (delta s b).1 i = true ∧
      outputDir p (delta s b).1 i = yp) := by
    rintro ⟨hc,he⟩
    have hd : inputDir p (delta s b).1 i = yp :=
      crossing_in_input_dir p (delta s b).1 i hc
    exact hneq (hd.trans he.symm)
  simp only [inputDir,outputDir] at hneq hpatch
  simp only [successor,hi,↓reduceDIte] at hneq hpatch
  have hneq' :
      Tile.Section4.U4.FanStructuralGuide.toward
        (returnPoint p (delta s b).1 i)
        (returnPoint p (delta s b).1 ⟨i.val + 1, hi⟩) ≠
      Tile.Section4.U4.FanStructuralGuide.toward
        (returnPoint p (delta s b).1 i)
        (predecessor p (delta s b).1 i) := by
    intro he
    exact hneq he.symm
  simp [returnMove,changedReturnTile,returnTile,outputDir,
    hn,hneq',hpatch,successor,hi]

theorem ordinary_other_empty (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hn : crossesDown p (delta s b).1 i = false)
    (d : Direction 3)
    (hout : d ≠ outputDir p (delta s b).1 i)
    (hin : d ≠ inputDir p (delta s b).1 i) :
    (returnMove μ p s b i).2 d = none := by
  have hpatch : ¬(crossesIn p (delta s b).1 i = true ∧ d = yp) := by
    rintro ⟨hc,he⟩
    have hd : inputDir p (delta s b).1 i = yp :=
      crossing_in_input_dir p (delta s b).1 i hc
    exact hin (he.trans hd.symm)
  simp only [inputDir,outputDir] at hout hin
  simp [returnMove,changedReturnTile,returnTile,hn,hout,hin,hpatch]

def shiftedReturnPos (w : Bool) (q : Pt) : Position 3 :=
  northShift (sourceStoreY w) (pos q.1 q.2.1 q.2.2)

private theorem ordinary_neighbor_raw (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hi : i.val + 1 < (returnPoints p w).length)
    (hn : crossesDown p w i = false) :
    nbr (shiftedReturnPos w (returnPoint p w i))
      (outputDir p w i) =
      shiftedReturnPos w (returnPoint p w ⟨i.val + 1, hi⟩) := by
  ext k
  fin_cases k <;> cases p <;> cases w <;> decide +revert

theorem ordinary_neighbor_next (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : i.val + 1 < (returnPoints p (delta s b).1).length)
    (hn : crossesDown p (delta s b).1 i = false) :
    nbr (returnMove μ p s b i).1 (outputDir p (delta s b).1 i) =
      (returnMove μ p s b ⟨i.val + 1, hi⟩).1 := by
  simpa [returnMove,shiftedReturnPos] using
    ordinary_neighbor_raw p (delta s b).1 i hi hn

/-- One non-bridge source return edge under the actual typed DELAY family.
The route induction supplies the occupied predecessor and vacant successor. -/
theorem ordinary_return_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : i.val + 1 < (returnPoints p (delta s b).1).length)
    (hn : crossesDown p (delta s b).1 i = false)
    (occupied : Finset (Position 3))
    (hprev : nbr (returnMove μ p s b i).1
      (inputDir p (delta s b).1 i) ∈ occupied)
    (hvacant : (returnMove μ p s b ⟨i.val + 1, hi⟩).1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨returnMove μ p s b i, outputDir p (delta s b).1 i,
        returnMove μ p s b ⟨i.val + 1, hi⟩⟩ := by
  refine ⟨ordinary_neighbor_next μ p s b i hi hn,hvacant,?_,?_⟩
  · have hface := ordinary_output_face μ p s b i hi hn
    have hdir : outputDir p (delta s b).1 i =
        Tile.Section4.U4.FanStructuralGuide.toward
          (returnPoint p (delta s b).1 i)
          (returnPoint p (delta s b).1 ⟨i.val + 1, hi⟩) := by
      simp [outputDir,successor,hi]
    have hnextIn : crossesIn p (delta s b).1
        ⟨i.val + 1, hi⟩ = false := by
      rw [← crossing_next_iff p (delta s b).1 i hi]
      exact hn
    simp only [indexedIncoming,hface,hpositive,↓reduceIte]
    ext tile
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      ((outputDir p (delta s b).1 i).opposite,
        some (.north μ (.returnPath (transitionOf p s b) (i.val+1)))) tile]
    rw [hstock,hdir]
    rw [← Family.mem_fibre,
      delayFamily_returnPath_succ_fibre μ p s b i hi hnextIn]
  · intro d hne
    by_cases hp : d = inputDir p (delta s b).1 i
    · left
      subst d
      exact hprev
    · right
      have hnone := ordinary_other_empty μ p s b i hn d hne hp
      simp [indexedIncoming,hnone]

def bridgePos (p : Parity) (w : Bool) : Position 3 :=
  pos (if p == .odd then 5 else 3) (sourceStoreY w) 3

/-- The exact source return positions, including the one inserted bridge.
This list projects physical positions only and does not evaluate any tile. -/
def sourceReturnPositions (p : Parity) (w : Bool) :
    List (Position 3) :=
  (List.finRange (returnPoints p w).length).flatMap fun i =>
    let q := returnPoint p w i
    let first := shiftedReturnPos w q
    if crossesDown p w i then [first,bridgePos p w] else [first]

theorem nativeReturnPath_positions (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (nativeReturnPath μ p s b).map Prod.fst =
      sourceReturnPositions p (delta s b).1 := by
  simp only [nativeReturnPath_eq_chunks,sourceReturnPositions,
    List.map_flatMap]
  congr 1
  funext i
  by_cases hc : crossesDown p (delta s b).1 i = true <;>
    simp [returnChunk,hc,returnMove,returnBridge,
      shiftedReturnPos,bridgePos]

/-- The four source return polylines (parity × written bit) have no repeated
physical positions after the one bridge is inserted. This bounded geometry
check does not inspect stock tiles or driver states. -/
theorem sourceReturnPositions_nodup (p : Parity) (w : Bool) :
    (sourceReturnPositions p w).Nodup := by
  cases p <;> cases w <;> decide +revert

/-- Freshness for the actual typed native return path. The bounded check
above concerns only the four source polylines; this transports it to the
driver's physical placements without evaluating their tile labels. -/
theorem nativeReturnPath_positions_nodup (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    ((nativeReturnPath μ p s b).map Prod.fst).Nodup := by
  rw [nativeReturnPath_positions]
  exact sourceReturnPositions_nodup p (delta s b).1

/-- The route induction may use a static entry cut: no return placement is
initially occupied. This is a position assertion, separate from stock. -/
def ReturnVacant (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (B : Finset (Position 3)) : Prop :=
  ∀ x ∈ nativeReturnPath μ p s b, x.1 ∉ B

theorem return_vacant_of_member (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (B : Finset (Position 3))
    (hcut : ReturnVacant μ p s b B)
    (x : PhysicalMove 3 Label) (hx : x ∈ nativeReturnPath μ p s b) :
    x.1 ∉ B := hcut x hx

def occupiedAfter (B : Finset (Position 3))
    (prior : List (PhysicalMove 3 Label)) : Finset (Position 3) :=
  prior.foldl (fun acc move => insert move.1 acc) B

private theorem mem_occupiedAfter (B : Finset (Position 3))
    (prior : List (PhysicalMove 3 Label)) (q : Position 3) :
    q ∈ occupiedAfter B prior ↔ q ∈ B ∨ q ∈ prior.map Prod.fst := by
  induction prior generalizing B with
  | nil => simp [occupiedAfter]
  | cons move rest ih =>
      simpa [occupiedAfter,ih,Finset.mem_insert,or_assoc,or_left_comm,
        or_comm] using
        (ih (insert move.1 B))

/-- The indexed return-edge dispatcher only needs to handle adjacent moves
in their actual source order. This list induction transports its occupied
prefix exactly, including the inserted bridge move. -/
private theorem route_of_ordered_edges
    (S : System 3 Label) (index : PortIndex 3 Label)
    (B : Finset (Position 3))
    (route : List (PhysicalMove 3 Label))
    (hedge : ∀ (pre : List (PhysicalMove 3 Label))
      (current next : PhysicalMove 3 Label)
      (post : List (PhysicalMove 3 Label)),
      route = pre ++ current :: next :: post →
      ∃ out, LocalStepOK S index (occupiedAfter B pre)
        ⟨current,out,next⟩) :
    RouteOK S index B route := by
  have go (pre rest : List (PhysicalMove 3 Label))
      (hshape : route = pre ++ rest) :
      RouteOK S index (occupiedAfter B pre) rest := by
    induction rest generalizing pre with
    | nil => trivial
    | cons current rest ih =>
      cases rest with
      | nil => trivial
      | cons next post =>
        change (∃ out, LocalStepOK S index (occupiedAfter B pre)
          ⟨current,out,next⟩) ∧
          RouteOK S index (insert current.1 (occupiedAfter B pre))
            (next :: post)
        constructor
        · exact hedge pre current next post hshape
        · have htail := ih (pre ++ [current]) (by
            simpa only [List.append_assoc,List.singleton_append] using hshape)
          simpa [occupiedAfter,List.foldl_append] using htail
  simpa [occupiedAfter] using go [] route (by simp)

/-- Every later return position stays vacant after any earlier source prefix;
this is the only use of the bounded polyline no-alias certificate. -/
private theorem return_next_vacant
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (B : Finset (Position 3))
    (hcut : ReturnVacant μ p s b B)
    (pre : List (PhysicalMove 3 Label))
    (current next : PhysicalMove 3 Label)
    (post : List (PhysicalMove 3 Label))
    (hshape : nativeReturnPath μ p s b =
      pre ++ current :: next :: post) :
    next.1 ∉ occupiedAfter B pre := by
  rw [mem_occupiedAfter]
  intro hmem
  rcases hmem with hB | hpre
  · exact hcut next (by rw [hshape]; simp) hB
  · have hnodup := nativeReturnPath_positions_nodup μ p s b
    rw [hshape,List.map_append] at hnodup
    obtain ⟨_,_,hdis⟩ := List.nodup_append.mp hnodup
    exact (hdis next.1 hpre next.1 (by simp)) rfl

/-- Drop source indices rather than a raw number of placements: the unique
crossing contributes two physical moves while consuming one source index. -/
def returnSuffix (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (k : Nat) : List (PhysicalMove 3 Label) :=
  ((List.finRange (returnPoints p (delta s b).1).length).drop k).flatMap
    (returnChunk μ p s b)

private theorem returnSuffix_zero (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    returnSuffix μ p s b 0 = nativeReturnPath μ p s b := by
  rw [nativeReturnPath_eq_chunks]
  simp [returnSuffix]

private theorem returnSuffix_cons (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (k : Nat)
    (hk : k < (returnPoints p (delta s b).1).length) :
    returnSuffix μ p s b k =
      returnChunk μ p s b ⟨k,hk⟩ ++
        returnSuffix μ p s b (k+1) := by
  unfold returnSuffix
  have hlen : k < (List.finRange
      (returnPoints p (delta s b).1).length).length := by
    simpa using hk
  rw [List.drop_eq_getElem_cons hlen]
  simp [List.getElem_finRange]

private theorem returnSuffix_head (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (k : Nat)
    (hk : k < (returnPoints p (delta s b).1).length) :
    ∃ tail, returnSuffix μ p s b k =
      returnMove μ p s b ⟨k,hk⟩ :: tail := by
  rw [returnSuffix_cons μ p s b k hk]
  by_cases hc : crossesDown p (delta s b).1 ⟨k,hk⟩ = true
  · refine ⟨returnBridge μ p s b :: returnSuffix μ p s b (k+1),?_⟩
    simp [returnChunk,hc]
  · have hc0 : crossesDown p (delta s b).1 ⟨k,hk⟩ = false := by
      cases h : crossesDown p (delta s b).1 ⟨k,hk⟩ <;> simp_all
    refine ⟨returnSuffix μ p s b (k+1),?_⟩
    simp [returnChunk,hc0]

private theorem tail_vacant_after_insert
    (A : Finset (Position 3)) (current : PhysicalMove 3 Label)
    (rest : List (PhysicalMove 3 Label))
    (hvac : ∀ m ∈ current :: rest, m.1 ∉ A)
    (hnodup : ((current :: rest).map Prod.fst).Nodup) :
    ∀ m ∈ rest, m.1 ∉ insert current.1 A := by
  intro m hm hmem
  rw [Finset.mem_insert] at hmem
  rcases hmem with he | hA
  · have hnd : (current.1 :: rest.map Prod.fst).Nodup := by
      simpa using hnodup
    have hhead := (List.nodup_cons.mp hnd).1
    apply hhead
    exact List.mem_map.mpr ⟨m,hm,he⟩
  · exact hvac m (List.mem_cons_of_mem current hm) hA

private theorem tail_positions_nodup
    (current : PhysicalMove 3 Label)
    (rest : List (PhysicalMove 3 Label))
    (hnodup : ((current :: rest).map Prod.fst).Nodup) :
    (rest.map Prod.fst).Nodup := by
  have hnd : (current.1 :: rest.map Prod.fst).Nodup := by
    simpa using hnodup
  exact (List.nodup_cons.mp hnd).2

def firstReturnIndex (p : Parity) (w : Bool) :
    Fin (returnPoints p w).length :=
  ⟨0, by cases p <;> cases w <;> decide⟩

/-- The source entry blocker and all initially vacant native return sites.
No stock or global seed occupancy is inferred from this cut. -/
def ReturnPathCut (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (B : Finset (Position 3)) : Prop :=
  nbr (returnMove μ p s b
      (firstReturnIndex p (delta s b).1)).1
      (inputDir p (delta s b).1
        (firstReturnIndex p (delta s b).1)) ∈ B ∧
    ReturnVacant μ p s b B

private theorem next_input_after_ordinary (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : i.val + 1 < (returnPoints p (delta s b).1).length)
    (hn : crossesDown p (delta s b).1 i = false) :
    nbr (returnMove μ p s b ⟨i.val+1,hi⟩).1
      (inputDir p (delta s b).1 ⟨i.val+1,hi⟩) =
      (returnMove μ p s b i).1 := by
  have hdir : inputDir p (delta s b).1 ⟨i.val+1,hi⟩ =
      (outputDir p (delta s b).1 i).opposite := by
    simp only [inputDir,outputDir,return_next_predecessor,
      successor,hi,↓reduceDIte]
    exact (return_adjacent_opposite p (delta s b).1 i hi).symm
  rw [hdir,← ordinary_neighbor_next μ p s b i hi hn]
  exact nbr_nbr_opposite _ _

private theorem next_input_after_bridge (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : i.val + 1 < (returnPoints p (delta s b).1).length)
    (hc : crossesDown p (delta s b).1 i = true) :
    nbr (returnMove μ p s b ⟨i.val+1,hi⟩).1
      (inputDir p (delta s b).1 ⟨i.val+1,hi⟩) =
      (returnBridge μ p s b).1 := by
  have hin := crossing_next_is_in p (delta s b).1 i hi hc
  have hdir : inputDir p (delta s b).1 ⟨i.val+1,hi⟩ = yp :=
    crossing_in_input_dir p (delta s b).1 ⟨i.val+1,hi⟩ hin
  rw [hdir,←bridge_down_neighbor_next μ p s b i hi hc]
  have hop : ym.opposite = yp := by decide
  rw [←hop]
  exact nbr_nbr_opposite _ _

/-- Route induction by remaining source indices. The single crossing adds
two placements inside one source-index step. -/
private theorem returnSuffix_route_aux
    (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (r k : Nat)
    (hrem : k + r = (returnPoints p (delta s b).1).length)
    (hprev : ∀ hk : k < (returnPoints p (delta s b).1).length,
      nbr (returnMove μ p s b ⟨k,hk⟩).1
        (inputDir p (delta s b).1 ⟨k,hk⟩) ∈ occupied)
    (hvac : ∀ m ∈ returnSuffix μ p s b k, m.1 ∉ occupied)
    (hnodup : ((returnSuffix μ p s b k).map Prod.fst).Nodup) :
    RouteOK S (canonicalIndex S.tileSet) occupied
      (returnSuffix μ p s b k) := by
  induction r generalizing k occupied with
  | zero =>
      have hkN : k = (returnPoints p (delta s b).1).length := by omega
      subst k
      unfold returnSuffix
      have hdrop : (List.finRange
          (returnPoints p (delta s b).1).length).drop
          (returnPoints p (delta s b).1).length = [] := by
        apply List.drop_eq_nil_of_le
        simp
      rw [hdrop]
      trivial
  | succ r ih =>
      have hk : k < (returnPoints p (delta s b).1).length := by omega
      let i : Fin (returnPoints p (delta s b).1).length := ⟨k,hk⟩
      rw [returnSuffix_cons μ p s b k hk] at hvac hnodup ⊢
      by_cases hc : crossesDown p (delta s b).1 i = true
      · have hchunk : returnChunk μ p s b i =
            [returnMove μ p s b i,returnBridge μ p s b] := by
          simp [returnChunk,hc]
        rw [hchunk] at hvac hnodup ⊢
        simp only [List.cons_append,List.nil_append] at hvac hnodup ⊢
        have hv0 : ∀ m ∈ returnMove μ p s b i ::
            returnBridge μ p s b :: returnSuffix μ p s b (k+1),
            m.1 ∉ occupied := hvac
        have hnd0 : ((returnMove μ p s b i ::
            returnBridge μ p s b :: returnSuffix μ p s b (k+1)).map
            Prod.fst).Nodup := hnodup
        have hlocal1 := crossing_down_bridge_localStep
          S hstock hpositive μ p s b i hc occupied
          (by simpa only [i,inputDir] using hprev hk)
          (hv0 (returnBridge μ p s b) (by simp))
        have hv1 := tail_vacant_after_insert occupied
          (returnMove μ p s b i)
          (returnBridge μ p s b :: returnSuffix μ p s b (k+1))
          hv0 hnd0
        have hnd1 := tail_positions_nodup
          (returnMove μ p s b i)
          (returnBridge μ p s b :: returnSuffix μ p s b (k+1)) hnd0
        by_cases hnext : k+1 < (returnPoints p (delta s b).1).length
        · let j : Fin (returnPoints p (delta s b).1).length :=
            ⟨k+1,hnext⟩
          obtain ⟨tail,hhead⟩ :=
            returnSuffix_head μ p s b (k+1) hnext
          have hlocal2 := bridge_next_localStep
            S hstock hpositive μ p s b i
            (by simpa [i] using hnext) hc
            (insert (returnMove μ p s b i).1 occupied)
            (Finset.mem_insert_self _ _)
            (by
              have heq : (⟨i.val+1, by simpa [i] using hnext⟩ : Fin _) =
                  j := Fin.ext (by simp [i,j])
              rw [heq]
              apply hv1
              right
              rw [hhead]
              exact List.Mem.head _)
          have hv2 := tail_vacant_after_insert
            (insert (returnMove μ p s b i).1 occupied)
            (returnBridge μ p s b) (returnSuffix μ p s b (k+1))
            hv1 hnd1
          have hnd2 := tail_positions_nodup
            (returnBridge μ p s b) (returnSuffix μ p s b (k+1)) hnd1
          have hprevNext : ∀ hk' : k+1 <
              (returnPoints p (delta s b).1).length,
              nbr (returnMove μ p s b ⟨k+1,hk'⟩).1
                (inputDir p (delta s b).1 ⟨k+1,hk'⟩) ∈
                insert (returnBridge μ p s b).1
                  (insert (returnMove μ p s b i).1 occupied) := by
            intro hk'
            have he := next_input_after_bridge μ p s b i
              (by simpa [i] using hk') hc
            rw [show (⟨k+1,hk'⟩ : Fin _) =
                ⟨i.val+1,by simpa [i] using hk'⟩ from Fin.ext (by simp [i])]
            rw [he]
            exact Finset.mem_insert_self _ _
          have hrec := ih
            (insert (returnBridge μ p s b).1
              (insert (returnMove μ p s b i).1 occupied)) (k+1)
            (by omega) hprevNext hv2 hnd2
          rw [hhead] at hrec ⊢
          exact ⟨⟨ym,hlocal1⟩,⟨⟨ym,hlocal2⟩,hrec⟩⟩
        · have hkN : k+1 = (returnPoints p (delta s b).1).length := by
            omega
          have hsuf : returnSuffix μ p s b (k+1) = [] := by
            rw [hkN]
            unfold returnSuffix
            have hdrop : (List.finRange
                (returnPoints p (delta s b).1).length).drop
                (returnPoints p (delta s b).1).length = [] := by
              apply List.drop_eq_nil_of_le
              simp
            rw [hdrop]
            rfl
          rw [hsuf]
          exact ⟨⟨ym,hlocal1⟩,trivial⟩
      · have hc0 : crossesDown p (delta s b).1 i = false := by
          cases h : crossesDown p (delta s b).1 i <;> simp_all
        have hchunk : returnChunk μ p s b i = [returnMove μ p s b i] := by
          simp [returnChunk,hc0]
        rw [hchunk] at hvac hnodup ⊢
        simp only [List.singleton_append] at hvac hnodup ⊢
        by_cases hnext : k+1 < (returnPoints p (delta s b).1).length
        · let j : Fin (returnPoints p (delta s b).1).length :=
            ⟨k+1,hnext⟩
          obtain ⟨tail,hhead⟩ :=
            returnSuffix_head μ p s b (k+1) hnext
          have hnextVac : (returnMove μ p s b j).1 ∉ occupied := by
            apply hvac
            right
            rw [hhead]
            exact List.Mem.head _
          have hlocal := ordinary_return_localStep
            S hstock hpositive μ p s b i
            (by simpa [i] using hnext) hc0 occupied
            (by simpa [i] using hprev hk) hnextVac
          have hv1 := tail_vacant_after_insert occupied
            (returnMove μ p s b i) (returnSuffix μ p s b (k+1))
            hvac hnodup
          have hnd1 := tail_positions_nodup
            (returnMove μ p s b i) (returnSuffix μ p s b (k+1))
            hnodup
          have hprevNext : ∀ hk' : k+1 <
              (returnPoints p (delta s b).1).length,
              nbr (returnMove μ p s b ⟨k+1,hk'⟩).1
                (inputDir p (delta s b).1 ⟨k+1,hk'⟩) ∈
                insert (returnMove μ p s b i).1 occupied := by
            intro hk'
            have he := next_input_after_ordinary μ p s b i
              (by simpa [i] using hk') hc0
            rw [show (⟨k+1,hk'⟩ : Fin _) =
                ⟨i.val+1,by simpa [i] using hk'⟩ from Fin.ext (by simp [i])]
            rw [he]
            exact Finset.mem_insert_self _ _
          have hrec := ih
            (insert (returnMove μ p s b i).1 occupied) (k+1)
            (by omega) hprevNext hv1 hnd1
          rw [hhead] at hrec ⊢
          exact ⟨⟨outputDir p (delta s b).1 i,
            by simpa [j,i] using hlocal⟩,hrec⟩
        · have hkN : k+1 = (returnPoints p (delta s b).1).length := by
            omega
          have hsuf : returnSuffix μ p s b (k+1) = [] := by
            rw [hkN]
            unfold returnSuffix
            have hdrop : (List.finRange
                (returnPoints p (delta s b).1).length).drop
                (returnPoints p (delta s b).1).length = [] := by
              apply List.drop_eq_nil_of_le
              simp
            rw [hdrop]
            rfl
          rw [hsuf]
          trivial

theorem nativeReturnPath_route
    (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (B : Finset (Position 3))
    (hcut : ReturnPathCut μ p s b B) :
    RouteOK S (canonicalIndex S.tileSet) B
      (nativeReturnPath μ p s b) := by
  have hzero := returnSuffix_zero μ p s b
  have hnd := nativeReturnPath_positions_nodup μ p s b
  have hprev : ∀ hk : 0 < (returnPoints p (delta s b).1).length,
      nbr (returnMove μ p s b ⟨0,hk⟩).1
        (inputDir p (delta s b).1 ⟨0,hk⟩) ∈ B := by
    intro hk
    simpa [ReturnPathCut,firstReturnIndex] using hcut.1
  have hv : ∀ m ∈ returnSuffix μ p s b 0, m.1 ∉ B := by
    rw [returnSuffix_zero]
    exact hcut.2
  have h := returnSuffix_route_aux S hstock hpositive μ p s b B
    (returnPoints p (delta s b).1).length 0 (by omega) hprev
    hv
    (by simpa [returnSuffix_zero] using hnd)
  simpa [returnSuffix_zero] using h

private theorem return_route_splice (S : System 3 Label)
    (index : PortIndex 3 Label) (A : Finset (Position 3))
    (pre : List (PhysicalMove 3 Label))
    (sentinel : PhysicalMove 3 Label)
    (post : List (PhysicalMove 3 Label))
    (hpre : RouteOK S index A (pre ++ [sentinel]))
    (hpost : RouteOK S index (occupiedAfter A pre)
      (sentinel :: post)) :
    RouteOK S index A (pre ++ sentinel :: post) := by
  induction pre generalizing A with
  | nil => exact hpost
  | cons a pre ih =>
      cases pre with
      | nil => exact ⟨hpre.1,hpost⟩
      | cons c rest =>
          exact ⟨hpre.1,ih (insert a.1 A) hpre.2 hpost⟩

/-- Append the native return path to any certified source preRoute ending at
the parity-selected terminal producer. The same splice is used by both station
parities; the caller still supplies its physical preRoute cut. -/
theorem fullReturnPrefix_route
    (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (preRoute : List (PhysicalMove 3 Label))
    (hsplit : preRoute = preRoute.dropLast ++ [lastTerminal μ p s b])
    (A : Finset (Position 3))
    (hpre : RouteOK S (canonicalIndex S.tileSet) A
      (preRoute))
    (hT4 : (penultimateTerminal μ p s b).1 ∈
      occupiedAfter A (preRoute).dropLast)
    (hcut : ReturnPathCut μ p s b
      (insert (lastTerminal μ p s b).1
        (occupiedAfter A (preRoute).dropLast))) :
    RouteOK S (canonicalIndex S.tileSet) A
      (preRoute ++ nativeReturnPath μ p s b) := by
  let pre := (preRoute).dropLast
  let t5 := lastTerminal μ p s b
  let B := occupiedAfter A pre
  have hpre' : RouteOK S (canonicalIndex S.tileSet) A
      (pre ++ [t5]) := by
    change RouteOK S (canonicalIndex S.tileSet) A (preRoute.dropLast ++ [lastTerminal μ p s b])
    rw [←hsplit]
    exact hpre
  have h0 : 0 < (returnPoints p (delta s b).1).length :=
    (firstReturnIndex p (delta s b).1).isLt
  have hfirstMem : firstReturn μ p s b ∈
      nativeReturnPath μ p s b := by
    obtain ⟨tail,hhead⟩ := returnSuffix_head μ p s b 0 h0
    rw [returnSuffix_zero] at hhead
    have heq : returnMove μ p s b ⟨0,h0⟩ =
        firstReturn μ p s b := by rfl
    rw [heq] at hhead
    rw [hhead]
    exact List.Mem.head _
  have hfirstVac : (firstReturn μ p s b).1 ∉ B := by
    intro hm
    exact hcut.2 (firstReturn μ p s b) hfirstMem
      (Finset.mem_insert_of_mem hm)
  have hlocal := terminal_returnHead_localStep_parity
    S hstock hpositive μ p s b B hT4 hfirstVac
  have hroute := nativeReturnPath_route S hstock hpositive
    μ p s b (insert t5.1 B) hcut
  obtain ⟨tail,hhead⟩ := returnSuffix_head μ p s b 0 h0
  rw [returnSuffix_zero] at hhead
  have hfirst : returnMove μ p s b ⟨0,h0⟩ =
      firstReturn μ p s b := by
    rfl
  rw [hfirst] at hhead
  have hpost : RouteOK S (canonicalIndex S.tileSet) B
      (t5 :: nativeReturnPath μ p s b) := by
    rw [hhead] at hroute ⊢
    exact ⟨⟨xp,hlocal⟩,hroute⟩
  have hspliced := return_route_splice S
    (canonicalIndex S.tileSet) A pre t5
    (nativeReturnPath μ p s b) hpre' hpost
  have hshape : preRoute ++ nativeReturnPath μ p s b =
      pre ++ t5 :: nativeReturnPath μ p s b := by
    change preRoute ++ nativeReturnPath μ p s b = _
    calc
      preRoute ++ nativeReturnPath μ p s b =
          (preRoute.dropLast ++ [lastTerminal μ p s b]) ++ nativeReturnPath μ p s b :=
        congrArg (fun xs => xs ++ nativeReturnPath μ p s b) hsplit
      _ = _ := by simp [pre,t5,List.append_assoc]
  rw [hshape]
  exact hspliced


#check nativeReturnPath_route
#print axioms nativeReturnPath_route
end Tile.Section4.U4.DelayStructuralReturnRoute

#print axioms Tile.Section4.U4.DelayStructuralReturnRoute.fullReturnPrefix_route
