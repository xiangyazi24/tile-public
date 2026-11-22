/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.ReturnCompose
public import Tile.Construction.Passes.Fan.ReturnGuide

@[expose] public section


/-! Patched native Lo tail to source guide entrance. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.GuideCompose

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.ReaderJoint
open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralStore
open Tile.Construction.Passes.Fan.StructuralReturn Tile.Construction.Passes.Fan.StructuralExcursion
open Tile.Construction.Passes.Fan.ReturnLo
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.RouteOK
open Tile.Construction.Passes.Fan.StationRoute
open Tile.Construction.Passes.Fan.ReturnCompose
open Tile.Construction.Passes.Fan.RouteComposition
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The patched Lo row is the final move of the actual native return. -/
theorem nativeReturn_last (p : Parity) (s : State) (b : Bool) :
    nativeReturnPiece p s b =
      (nativeReturnPiece p s b).dropLast ++ [lastLoMove p s b] := by
  rw [nativeReturnPiece,nativeLo_decomposition]
  cases p <;> simp [count,lastLoMove,List.range_succ,
    List.append_assoc]

private theorem mem_occupiedAfter_iff (A : Finset (Position 3))
    (xs : List (PhysicalMove 3 Label)) (q : Position 3) :
    q ∈ occupiedAfter A xs ↔ q ∈ A ∨ q ∈ xs.map Prod.fst := by
  induction xs generalizing A with
  | nil => simp [occupiedAfter]
  | cons x xs ih =>
    rw [show occupiedAfter A (x :: xs) = occupiedAfter (insert x.1 A) xs by rfl]
    rw [ih]
    simp only [List.map_cons,List.mem_cons,Finset.mem_insert]
    tauto

def prefixOccupied (p : Parity) (s : State) (b : Bool) : Finset (Position 3) :=
  occupiedAfter (readerInitial b)
    (readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
      (nativeReturnPiece p s b).dropLast)

private theorem prefix_mem_iff (p : Parity) (s : State) (b : Bool) (q : Position 3) :
    q ∈ prefixOccupied p s b ↔
      q ∈ readerInitial b ∨ q ∈ Tile.Construction.Passes.Fan.Positions.readerPositions b ∨
        q ∈ Tile.Construction.Passes.Fan.Positions.nativeStorePositions p b (output s b).1 ∨
          q ∈ Tile.Construction.Passes.Fan.Positions.excursionPositions (output s b) ∨
            q ∈ (Tile.Construction.Passes.Fan.Positions.nativeReturnPositions p
                (output s b).1).dropLast := by
  simp only [prefixOccupied,mem_occupiedAfter_iff,List.map_append,List.mem_append]
  have hr : (readerPiece p s b).map Prod.fst =
      Tile.Construction.Passes.Fan.Positions.readerPositions b := rfl
  rw [hr,Tile.Construction.Passes.Fan.Positions.nativeStore_positions,
    Tile.Construction.Passes.Fan.Positions.excursion_positions,List.map_dropLast,
    Tile.Construction.Passes.Fan.Positions.nativeReturn_positions]
  tauto

private theorem guide0_in_positions : guidePos 0 ∈
    Tile.Construction.Passes.Fan.Positions.guidePositions := by
  decide

private theorem prev_in_prefix (p : Parity) (s : State) (b : Bool) :
    pos 6 1 0 ∈ prefixOccupied p s b := by
  rw [prefix_mem_iff]
  right; right; right; right
  have h : ∀ (q : Parity) (w : Bool),
      pos 6 1 0 ∈ (Tile.Construction.Passes.Fan.Positions.nativeReturnPositions q w).dropLast := by
    intro q w
    cases q <;> cases w <;> decide +kernel
  exact h p (output s b).1

private theorem guide0_fresh_prefix (p : Parity) (s : State) (b : Bool) :
    guidePos 0 ∉ prefixOccupied p s b := by
  rw [prefix_mem_iff]
  intro h
  rcases h with hi | h
  · have hg : ∀ c : Bool, guidePos 0 ∉ readerInitial c := by
      intro c
      cases c <;> decide
    exact hg b hi
  · rcases h with hr | h
    · exact (List.disjoint_left.mp (Tile.Construction.Passes.Fan.Positions.readerGuideDisjoint b))
        hr (List.mem_append_left _ guide0_in_positions)
    · rcases h with hs | h
      · exact (List.disjoint_left.mp
          (Tile.Construction.Passes.Fan.Positions.storeGuideDisjoint p b (output s b)))
          hs (List.mem_append_left _ guide0_in_positions)
      · rcases h with he | ht
        · exact (List.disjoint_left.mp
            (Tile.Construction.Passes.Fan.Positions.excursionGuideDisjoint (output s b)))
            he (List.mem_append_left _ guide0_in_positions)
        · have ht' : guidePos 0 ∈
              Tile.Construction.Passes.Fan.Positions.nativeReturnPositions p (output s b).1 :=
            (List.dropLast_sublist _).subset ht
          exact (List.disjoint_left.mp
            (Tile.Construction.Passes.Fan.Positions.returnGuideDisjoint p (output s b).1))
            ht' (List.mem_append_left _ guide0_in_positions)

/-- The patched last Lo row checks the actual first guide placement over the
complete reader/store/excursion/return prefix. -/
theorem return_guide_prefix_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet) (prefixOccupied p s b)
      ⟨lastLoMove p s b,xp,(guidePos 0,guideTile p (nextState s b) 0)⟩ := by
  exact return_guide_localStep S hstock hpos p s b _
    (prev_in_prefix p s b) (guide0_fresh_prefix p s b)

/-- The first guide cell extends the actual native return route. -/
theorem reader_store_excursion_return_guide0_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
      (readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
        nativeReturnPiece p s b ++
          [(guidePos 0,guideTile p (nextState s b) 0)]) := by
  let sentinel : PhysicalMove 3 Label :=
    (guidePos 0,guideTile p (nextState s b) 0)
  have hh := reader_store_excursion_return_route S hstock hpos p s b
  rw [nativeReturn_last] at hh
  have hpre : RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
      ((readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
        (nativeReturnPiece p s b).dropLast) ++ [lastLoMove p s b]) := by
    simpa only [List.append_assoc] using hh
  have hpost : RouteOK S (canonicalIndex S.tileSet) (prefixOccupied p s b)
      [lastLoMove p s b,sentinel] := by
    exact ⟨⟨xp,return_guide_prefix_localStep S hstock hpos p s b⟩,trivial⟩
  have h := route_splice S (canonicalIndex S.tileSet) (readerInitial b)
    (readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
      (nativeReturnPiece p s b).dropLast)
    (lastLoMove p s b) [sentinel]
    hpre (by simpa only [prefixOccupied] using hpost)
  have hshape : readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
      nativeReturnPiece p s b ++ [sentinel] =
      (readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
        (nativeReturnPiece p s b).dropLast) ++ lastLoMove p s b :: [sentinel] := by
    conv => lhs; rw [nativeReturn_last]
    simp only [List.append_assoc,List.singleton_append]
  rw [hshape]
  exact h

private def fullOccupied (p : Parity) (s : State) (b : Bool) : Finset (Position 3) :=
  occupiedAfter (readerInitial b) (nativeStationPiece p s b)

private theorem full_mem_iff (p : Parity) (s : State) (b : Bool) (q : Position 3) :
    q ∈ fullOccupied p s b ↔
      q ∈ readerInitial b ∨ q ∈ Tile.Construction.Passes.Fan.Positions.readerPositions b ∨
        q ∈ Tile.Construction.Passes.Fan.Positions.nativeStorePositions p b (output s b).1 ∨
          q ∈ Tile.Construction.Passes.Fan.Positions.excursionPositions (output s b) ∨
            q ∈ Tile.Construction.Passes.Fan.Positions.nativeReturnPositions p (output s b).1 := by
  simp only [fullOccupied,nativeStationPiece,mem_occupiedAfter_iff,
    List.map_append,List.mem_append]
  have hr : (readerPiece p s b).map Prod.fst =
      Tile.Construction.Passes.Fan.Positions.readerPositions b := rfl
  rw [hr,Tile.Construction.Passes.Fan.Positions.nativeStore_positions,
    Tile.Construction.Passes.Fan.Positions.excursion_positions,
        Tile.Construction.Passes.Fan.Positions.nativeReturn_positions]
  tauto

private theorem initial_guide_disjoint (b : Bool) :
    ∀ q ∈ Tile.Construction.Passes.Fan.Positions.guidePositions ++ [pos 31 1 0],
      q ∉ readerInitial b := by
  have h : (Tile.Construction.Passes.Fan.Positions.guidePositions ++ [pos 31 1 0]).all
      (fun q => decide (q ∉ readerInitial b)) = true := by
    cases b <;> decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

private theorem guideFork_positions (p : Parity) (s : State) (b : Bool) :
    ((guidePiece p (nextState s b) ++ [(pos 31 1 0,forkTile p s b)]).map Prod.fst) =
      Tile.Construction.Passes.Fan.Positions.guidePositions ++ [pos 31 1 0] := by
  rfl

private theorem guideFork_fresh_native (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ guidePiece p (nextState s b) ++ [(pos 31 1 0,forkTile p s b)],
      m.1 ∉ fullOccupied p s b := by
  intro m hm hp
  have hg : m.1 ∈ Tile.Construction.Passes.Fan.Positions.guidePositions ++ [pos 31 1 0] := by
    rw [← guideFork_positions p s b]
    exact List.mem_map_of_mem hm
  rw [full_mem_iff] at hp
  rcases hp with hi | h
  · exact initial_guide_disjoint b m.1 hg hi
  · rcases h with hr | h
    · exact (List.disjoint_left.mp (Tile.Construction.Passes.Fan.Positions.readerGuideDisjoint b))
        hr hg
    · rcases h with hs | h
      · exact (List.disjoint_left.mp
          (Tile.Construction.Passes.Fan.Positions.storeGuideDisjoint p b (output s b))) hs hg
      · rcases h with he | ht
        · exact (List.disjoint_left.mp
            (Tile.Construction.Passes.Fan.Positions.excursionGuideDisjoint (output s b))) he hg
        · exact (List.disjoint_left.mp
            (Tile.Construction.Passes.Fan.Positions.returnGuideDisjoint p (output s b).1)) ht hg

private theorem lastLo_in_full (p : Parity) (s : State) (b : Bool) :
    pos 7 1 0 ∈ fullOccupied p s b := by
  have hl : (lastLoMove p s b).1 = pos 7 1 0 := by
    cases p <;> simp [lastLoMove,loMove]
  rw [← hl,full_mem_iff]
  right; right; right; right
  rw [← Tile.Construction.Passes.Fan.Positions.nativeReturn_positions]
  apply List.mem_map_of_mem
  have hh := nativeReturn_last p s b
  rw [hh]
  simp

private theorem guide_head (p : Parity) (q : State) :
    guidePiece p q = (guidePos 0,guideTile p q 0) :: (guidePiece p q).drop 1 := by
  have hn : 0 < (guidePiece p q).length := by simp [guidePiece]
  have hh : (guidePiece p q)[0] = (guidePos 0,guideTile p q 0) := by
    simp [guidePiece,guidePos,guideIndex]
  cases he : guidePiece p q with
  | nil => simp [he] at hn
  | cons x xs =>
    have hx : x = (guidePos 0,guideTile p q 0) := by simpa [he] using hh
    subst x
    simp

/-- The complete source station route ends at the decision fork sentinel. -/
theorem stationPiece_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (readerInitial b) (stationPiece p s b) := by
  let sentinel : PhysicalMove 3 Label :=
    (guidePos 0,guideTile p (nextState s b) 0)
  have hpre := reader_store_excursion_return_guide0_route S hstock hpos p s b
  have hbase := guide_fork_route S hstock hpos p s b
  have hext := route_addOccupied S (canonicalIndex S.tileSet)
    {pos 7 1 0} (fullOccupied p s b)
    (guidePiece p (nextState s b) ++ [(pos 31 1 0,forkTile p s b)])
    hbase (guideFork_fresh_native p s b)
  have hsub : {pos 7 1 0} ⊆ fullOccupied p s b := by
    exact Finset.singleton_subset_iff.mpr (lastLo_in_full p s b)
  rw [Finset.union_eq_right.mpr hsub] at hext
  rw [guide_head] at hext
  have h := route_splice S (canonicalIndex S.tileSet) (readerInitial b)
    (nativeStationPiece p s b) sentinel
    ((guidePiece p (nextState s b)).drop 1 ++ [(pos 31 1 0,forkTile p s b)])
    (by simpa only [nativeStationPiece,sentinel,List.append_assoc] using hpre)
    (by simpa only [fullOccupied,sentinel,List.cons_append] using hext)
  have hshape : stationPiece p s b = nativeStationPiece p s b ++
      sentinel :: ((guidePiece p (nextState s b)).drop 1 ++
        [(pos 31 1 0,forkTile p s b)]) := by
    unfold stationPiece
    conv => lhs; rw [guide_head]
    simp only [sentinel,List.append_assoc,List.cons_append]
  rw [hshape]
  exact h

#print axioms nativeReturn_last
#print axioms return_guide_prefix_localStep
#print axioms reader_store_excursion_return_guide0_route
#print axioms stationPiece_route

end Tile.Construction.Passes.Fan.GuideCompose
