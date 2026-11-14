/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralStoreRoute

@[expose] public section


/-! Source reader/store handoff. This consumes the SA fibre of the actual
patched store-start tile and retains the reader prefix's occupied cells. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.Q6StructuralStoreSchedule
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralStationShift Q6StructuralStation Q6StructuralStoreRoute
open Q6StructuralResetReceivers

private theorem start_position (s : State) (b : Bool) :
    (startCell s b).1 = pos 0 (sourceStartY b) 0 := by
  cases b with
  | false => cases hw : (step s false).1 <;>
      simp [startCell,northShift,sourceStartY,sourceStoreY,hw,pos]
  | true => cases hw : (step s true).1 <;>
      simp [startCell,northShift,sourceStartY,sourceStoreY,hw,pos]

/-- At the store handoff, all seven preceding reader cells are occupied. -/
def entryOccupied (b final : Bool) : Finset (Position 3) :=
  insert (readerPos b .branchBack)
    (Q6StructuralReaderSchedule.occupied b final .back)

private theorem low_output (s : State) (b : Bool) :
    readerTile true s b .branchLow xm = some (startPort s b) := by
  cases b <;> by_cases hs : hasTail s=true <;>
    simp [readerTile,rawTile,startPort,hs,xm,xp,ym,yp,zm,zp]

/-- First store edge in the complete typed odd source inventory. The parent
branchBack cell is occupied; no other face of branchLow is live. -/
theorem store_entry_localStep (S : System 3 Label)
    (hstock : S.tileSet=Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hstrength : 0<S.glue.strength (startPort s b)) :
    LocalStepOK S (canonicalIndex S.tileSet) (entryOccupied b final)
      ⟨(readerPos b .branchLow,readerTile true s b .branchLow),xm,startCell s b⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (readerPos b .branchLow) xm=(startCell s b).1
    rw [start_position]
    cases b <;> decide
  · change (startCell s b).1 ∉ entryOccupied b final
    rw [start_position]
    cases b <;> cases final <;> decide
  · change indexedIncoming S _ (readerTile true s b .branchLow) xm = _
    simp only [indexedIncoming,low_output,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup (xp,some (startPort s b)) =
        Q6StructuralOddFamily.stationFamily.fibre xp (some (startPort s b)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),Family.mem_fibre,hstock]
    change (canonicalIndex S.tileSet).lookup (xp,some (startPort s b)) = _
    rw [hi,station_start_fibre]
  · intro e he
    by_cases hp : e=(if b then ym else yp)
    · left
      subst e
      have hn : nbr (readerPos b .branchLow) (if b then ym else yp)=readerPos b .branchBack := by
        cases b <;> decide
      change nbr (readerPos b .branchLow) (if b then ym else yp) ∈ entryOccupied b final
      rw [hn]
      exact Finset.mem_insert_self _ _
    · right
      have hb : readerTile true s b .branchLow e=none := by
        simp [readerTile,rawTile,he,hp]
      change indexedIncoming S _ (readerTile true s b .branchLow) e=∅
      rw [indexedIncoming,hb]

set_option backward.isDefEq.respectTransparency false in
inductive InitialEdge where
  | start | second | bridge
  deriving DecidableEq, Fintype

def initialSource : InitialEdge → StoreInitialRole
  | .start => .start | .second => .second | .bridge => .bridgeStart

def initialTarget : InitialEdge → StoreInitialRole
  | .start => .second | .second => .bridgeStart | .bridge => .northCorner

def initialOut : InitialEdge → Direction 3
  | .start => xm | .second | .bridge => zp

def initialOrdinal : InitialEdge → Nat
  | .start => 0 | .second => 1 | .bridge => 2

def initialRoles : List StoreInitialRole := [.start,.second,.bridgeStart,.northCorner]

def initialPos (b : Bool) : StoreInitialRole → Position 3
  | .start => pos 0 (sourceStartY b) 0
  | .second => pos (-1) (sourceStartY b) 0
  | .bridgeStart => pos (-1) (sourceStartY b) 1
  | .northCorner => pos (-1) (sourceStartY b) 2

private theorem initial_position (s : State) (b : Bool) (r : StoreInitialRole) :
    (initialCell s b r).1=initialPos b r := by
  rw [initialCell_eq]
  cases r <;> rfl

def initialOccupied (b final : Bool) (k : InitialEdge) : Finset (Position 3) :=
  ((initialRoles.take (initialOrdinal k)).map (initialPos b)).foldl
    (fun acc p => insert p acc)
    (insert (readerPos b .branchLow) (entryOccupied b final))

private theorem initial_output (s : State) (b : Bool) (k : InitialEdge) :
    (initialCell s b (initialSource k)).2 (initialOut k) =
      some (initialPort s b (initialTarget k)) := by
  rw [initialCell_eq]
  cases k <;> by_cases hs : hasTail s=true <;>
    simp [initialSource,initialOut,initialTarget,storeInitialCell,startTile,
      startSecondTile,bridgeStartTile,tile2,wrapNative,initialPort,initialRawPort,
      hs,xp,xm,zp,zm]

private theorem initial_receiving_fibre (s : State) (b : Bool) (k : InitialEdge) :
    Q6StructuralOddFamily.stationFamily.fibre (initialOut k).opposite
      (some (initialPort s b (initialTarget k))) = {(initialCell s b (initialTarget k)).2} := by
  have hx : xm.opposite=xp := by decide
  have hz : zp.opposite=zm := by decide
  cases k with
  | start => simpa [initialOut,initialTarget,initialFace,hx] using station_initial_fibre s b .second
  | second => simpa [initialOut,initialTarget,initialFace,hz] using station_initial_fibre s b .bridgeStart
  | bridge => simpa [initialOut,initialTarget,initialFace,hz] using station_initial_fibre s b .northCorner

private theorem initial_other_faces (s : State) (b final : Bool) (k : InitialEdge)
    (e : Direction 3) (hne : e ≠ initialOut k) :
    nbr (initialCell s b (initialSource k)).1 e ∈ initialOccupied b final k ∨
      (initialCell s b (initialSource k)).2 e=none := by
  rw [initial_position]
  rcases e with ⟨axis,sign⟩
  by_cases hs : hasTail s = true
  all_goals cases k <;> cases b <;> cases final <;> fin_cases axis <;> cases sign
  all_goals first
    | exact False.elim (hne rfl)
    | exact Or.inl (by decide)
    | (right; rw [initialCell_eq]
       simp [initialSource,storeInitialCell,startTile,startSecondTile,bridgeStartTile,
         tile2,wrapNative,hs,xp,xm,yp,ym,zp,zm])

/-- The first three internal store edges, with the complete original station
receiver fibres and all preceding reader/source cells occupied. -/
theorem store_initial_localStep (S : System 3 Label)
    (hstock : S.tileSet=Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (k : InitialEdge)
    (hstrength : 0<S.glue.strength (initialPort s b (initialTarget k))) :
    LocalStepOK S (canonicalIndex S.tileSet) (initialOccupied b final k)
      ⟨initialCell s b (initialSource k),initialOut k,initialCell s b (initialTarget k)⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (initialCell s b (initialSource k)).1 (initialOut k) =
      (initialCell s b (initialTarget k)).1
    rw [initial_position,initial_position]
    cases k <;> cases b <;> decide
  · change (initialCell s b (initialTarget k)).1 ∉ initialOccupied b final k
    rw [initial_position]
    cases k <;> cases b <;> cases final <;> decide
  · change indexedIncoming S _ (initialCell s b (initialSource k)).2 (initialOut k) = _
    simp only [indexedIncoming,initial_output,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup
        ((initialOut k).opposite,some (initialPort s b (initialTarget k))) =
        Q6StructuralOddFamily.stationFamily.fibre (initialOut k).opposite
          (some (initialPort s b (initialTarget k))) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),Family.mem_fibre,hstock]
    rw [hi,initial_receiving_fibre]
  · intro e he
    rcases initial_other_faces s b final k e he with ho | hn
    · exact Or.inl ho
    · right
      change indexedIncoming S _ (initialCell s b (initialSource k)).2 e=∅
      rw [indexedIncoming,hn]

/-- The ordered four-role route is exactly the prefix of the source's
shifted store list after native patching, not merely a list of stock members. -/
theorem store_initial_source_prefix (s : State) (b : Bool) :
    (((shiftedStorePiece true s b).map fun qt =>
      (qt.1,nativeStoreTile true s b qt.1 qt.2)).take 4) =
        initialRoles.map (initialCell s b) := by
  have hlt : ∀ x w : Bool,sourceStartY x<sourceStoreY w := by decide
  have hn (k : StoreInitialRole) : (storeInitialCell (s,b) k).1 ≠
      pos (storeX true) (sourceStoreY (step s b).1) 2 := by
    intro he
    have hy := congrArg (fun p : Position 3 => p 1) he
    have hqy : (storeInitialCell (s,b) k).1 1=sourceStartY b := by cases k <;> rfl
    change (storeInitialCell (s,b) k).1 1=sourceStoreY (step s b).1 at hy
    rw [hqy] at hy
    exact (ne_of_lt (hlt b (step s b).1)) hy
  have hr : ∃ rest,rawStorePiece true s b =
      initialRoles.map (storeInitialCell (s,b)) ++ rest := by
    refine ⟨(rawStorePiece true s b).drop 4,?_⟩
    simp [rawStorePiece,initialRoles,storeInitialCell,storeX,List.append_assoc]
  obtain ⟨rest,hr⟩ := hr
  let trans := fun (qt : Position 3 × PhysicalTile 3 Label) =>
    let y := sourceStoreY (step s b).1
    let translated := (northShift y qt.1,shiftedStoreTile true s b qt.1 qt.2)
    if qt.1=pos (storeX true) y 2 then [storeBridge true s b,translated] else [translated]
  let native := fun (qt : Position 3 × PhysicalTile 3 Label) =>
    (qt.1,nativeStoreTile true s b qt.1 qt.2)
  change (((rawStorePiece true s b).flatMap trans).map native).take 4 = _
  rw [hr,List.flatMap_append,List.map_append]
  have hi : ((initialRoles.map (storeInitialCell (s,b))).flatMap trans).map native =
      initialRoles.map (initialCell s b) := by
    simp [initialRoles,trans,native,hn .start,hn .second,hn .bridgeStart,hn .northCorner,
      initialCell]
  rw [hi]
  rfl

/-- The four initial store roles occur in their original source order.
`store_initial_source_prefix` identifies this exact list with the source prefix.
This route ends at northCorner and does not assert the north-run continuation. -/
theorem store_initial_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ k,0<S.glue.strength (initialPort s b (initialTarget k))) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      (initialRoles.map (initialCell s b)) := by
  refine ⟨⟨_,store_initial_localStep S hstock s b final .start (hstrength .start)⟩,?_⟩
  have hp0 := initial_position s b StoreInitialRole.start
  have hp1 := initial_position s b StoreInitialRole.second
  rw [hp0]
  refine ⟨⟨_,store_initial_localStep S hstock s b final .second (hstrength .second)⟩,?_⟩
  rw [hp1]
  exact ⟨⟨_,store_initial_localStep S hstock s b final .bridge (hstrength .bridge)⟩,True.intro⟩

/-! The north run is indexed by its source length. Prefix occupancy contains
all eight reader cells, all four initial store cells, and exactly the earlier
run positions. -/

def northPos (b : Bool) (j : Nat) : Position 3 :=
  pos (storeX true) (sourceStartY b+1+(j : Int)) 2

def northBaseOccupied (b final : Bool) : Finset (Position 3) :=
  initialRoles.foldl (fun occupied k => insert (initialPos b k) occupied)
    (insert (readerPos b .branchLow) (entryOccupied b final))

def northOccupied (b final : Bool) (j : Nat) : Finset (Position 3) :=
  northBaseOccupied b final ∪ (Finset.range j).image (northPos b)

private theorem north_position (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    (northCell s b i).1=northPos b i.val := northCell_position s b i

private theorem north_output (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1))
    (hi : i.val+1<northRunCount b (step s b).1) :
    (northCell s b i).2 yp=some (northPort s b (i.val+1)) := by
  rw [northCell_faces]
  have hn : i.val+1 ≠ northRunCount b (step s b).1 := Nat.ne_of_lt hi
  by_cases hs : hasTail s=true <;>
    simp [wrapNative,northPort,hs,hn,yp,ym]

private theorem north_fresh (b final : Bool) (j : Nat) :
    northPos b (j+1) ∉ northOccupied b final j := by
  simp only [northOccupied,Finset.mem_union,not_or]
  constructor
  · cases b <;> cases final <;>
      simp [northBaseOccupied,initialRoles,initialPos,entryOccupied,
        Q6StructuralReaderSchedule.occupied,Q6StructuralReaderSchedule.initialOccupied,
        Q6StructuralReaderSchedule.ordinal,Q6StructuralReaderSchedule.roles,
        readerPos,northPos,sourceStartY,storeX,pos] <;> omega
  · intro he
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp he
    have hy := congrArg (fun p : Position 3 => p 1) he
    change sourceStartY b+1+(k : Int)=sourceStartY b+1+((j+1 : Nat) : Int) at hy
    have hk' := Finset.mem_range.mp hk
    omega

private theorem north_previous (b final : Bool) (j : Nat) :
    nbr (northPos b j) ym ∈ northOccupied b final j := by
  cases j with
  | zero =>
    apply Finset.mem_union_left
    cases b <;> cases final <;> decide
  | succ j =>
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨j,Finset.mem_range.mpr (Nat.lt_succ_self j),?_⟩
    ext a
    fin_cases a <;> simp [northPos,nbr,ym,pos,Direction.step,AxisSign.coefficient] <;> omega

private theorem north_other_faces (s : State) (b final : Bool)
    (i : Fin (northRunCount b (step s b).1)) (e : Direction 3) (he : e ≠ yp) :
    nbr (northCell s b i).1 e ∈ northOccupied b final i.val ∨
      (northCell s b i).2 e=none := by
  by_cases hi : e=ym
  · subst e
    left
    rw [north_position]
    exact north_previous b final i.val
  · right
    rw [northCell_faces]
    by_cases hs : hasTail s=true <;> simp [wrapNative,hi,he,hs]

/-- Each nonfinal north-run edge uses the source-dependent successor and
canonical receivers from the full original odd station stock. -/
theorem store_north_localStep (S : System 3 Label)
    (hstock : S.tileSet=Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (i : Fin (northRunCount b (step s b).1))
    (hi : i.val+1<northRunCount b (step s b).1)
    (hstrength : 0<S.glue.strength (northPort s b (i.val+1))) :
    LocalStepOK S (canonicalIndex S.tileSet) (northOccupied b final i.val)
      ⟨northCell s b i,yp,northCell s b ⟨i.val+1,hi⟩⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (northCell s b i).1 yp=(northCell s b ⟨i.val+1,hi⟩).1
    rw [north_position,north_position]
    ext a
    fin_cases a <;> simp [northPos,nbr,yp,pos,Direction.step,AxisSign.coefficient] <;> omega
  · change (northCell s b ⟨i.val+1,hi⟩).1 ∉ northOccupied b final i.val
    rw [north_position]
    exact north_fresh b final i.val
  · change indexedIncoming S _ (northCell s b i).2 yp = _
    simp only [indexedIncoming,north_output s b i hi,hstrength,↓reduceIte]
    have hop : yp.opposite=ym := by decide
    rw [hop]
    have hindex : (canonicalIndex S.tileSet).lookup (ym,some (northPort s b (i.val+1))) =
        Q6StructuralOddFamily.stationFamily.fibre ym (some (northPort s b (i.val+1))) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),Family.mem_fibre,hstock]
    rw [hindex,station_north_fibre s b ⟨i.val+1,hi⟩]
  · intro e he
    rcases north_other_faces s b final i e he with ho | hn
    · exact Or.inl ho
    · right
      change indexedIncoming S _ (northCell s b i).2 e=∅
      rw [indexedIncoming,hn]

/-- Every source bit choice has a nonempty north run. -/
theorem northRun_pos (b w : Bool) : 0<northRunCount b w := by
  cases b <;> cases w <;> decide

def cornerOccupied (b final : Bool) : Finset (Position 3) :=
  insert (initialPos b .bridgeStart) (initialOccupied b final .bridge)

/-- The north corner feeds the first dependent run role; its south face is
blocked by bridgeStart, which is already present in the source prefix. -/
theorem store_corner_localStep (S : System 3 Label)
    (hstock : S.tileSet=Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : 0<S.glue.strength (northPort s b 0)) :
    LocalStepOK S (canonicalIndex S.tileSet) (cornerOccupied b final)
      ⟨initialCell s b .northCorner,yp,northCell s b ⟨0,northRun_pos b (step s b).1⟩⟩ := by
  have hout : (initialCell s b .northCorner).2 yp=some (northPort s b 0) := by
    rw [initialCell_eq]
    by_cases hs : hasTail s=true <;>
      simp [storeInitialCell,northCornerTile,tile2,wrapNative,northPort,hs,ym,yp,zm]
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (initialCell s b .northCorner).1 yp=
      (northCell s b ⟨0,northRun_pos b (step s b).1⟩).1
    rw [initial_position,north_position]
    change nbr (initialPos b .northCorner) yp=northPos b 0
    cases b <;> decide
  · change (northCell s b ⟨0,northRun_pos b (step s b).1⟩).1 ∉ cornerOccupied b final
    rw [north_position]
    change northPos b 0 ∉ cornerOccupied b final
    cases b <;> cases final <;> decide
  · change indexedIncoming S _ (initialCell s b .northCorner).2 yp = _
    simp only [indexedIncoming,hout,hstrength,↓reduceIte]
    have hop : yp.opposite=ym := by decide
    rw [hop]
    have hindex : (canonicalIndex S.tileSet).lookup (ym,some (northPort s b 0)) =
        Q6StructuralOddFamily.stationFamily.fibre ym (some (northPort s b 0)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),Family.mem_fibre,hstock]
    rw [hindex,station_north_fibre s b ⟨0,northRun_pos b (step s b).1⟩]
  · intro e he
    by_cases hz : e=zm
    · subst e
      left
      change nbr (initialCell s b .northCorner).1 zm ∈ cornerOccupied b final
      rw [initial_position]
      cases b <;> cases final <;> decide
    · right
      have hnone : (initialCell s b .northCorner).2 e=none := by
        rw [initialCell_eq]
        by_cases hs : hasTail s=true <;>
          simp [storeInitialCell,northCornerTile,tile2,wrapNative,hs,hz,he]
      change indexedIncoming S _ (initialCell s b .northCorner).2 e=∅
      rw [indexedIncoming,hnone]

/-- Compose a source-indexed finite schedule from its adjacent steps and
exact occupied-prefix recurrence. This lemma makes no inventory assumptions. -/
theorem route_ofFn (S : System 3 Label) (index : PortIndex 3 Label)
    (n : Nat) (move : Fin n → Position 3 × PhysicalTile 3 Label)
    (occupied : Nat → Finset (Position 3))
    (hstep : ∀ j (hj : j+1<n), ∃ out,
      LocalStepOK S index (occupied j)
        ⟨move ⟨j,by omega⟩,out,move ⟨j+1,hj⟩⟩)
    (hoccupied : ∀ j (hj : j<n), occupied (j+1)=insert (move ⟨j,hj⟩).1 (occupied j)) :
    RouteOK S index (occupied 0) (List.ofFn move) := by
  induction n generalizing occupied with
  | zero => simp [List.ofFn_zero,RouteOK]
  | succ n ih =>
    cases n with
    | zero => simp [List.ofFn_succ,List.ofFn_zero,RouteOK]
    | succ n =>
      have ht := ih (fun i => move i.succ) (fun j => occupied (j+1))
        (by
          intro j hj
          simpa [Nat.add_assoc] using hstep (j+1) (by omega))
        (by
          intro j hj
          simpa [Nat.add_assoc] using hoccupied (j+1) (by omega))
      have hh := hstep 0 (by omega)
      have ho := hoccupied 0 (by omega)
      have hz (h : 0<n+2) : (⟨0,h⟩ : Fin (n+2))=0 := by
        apply Fin.ext
        simp
      have h1 (h : 0+1<n+2) : (⟨0+1,h⟩ : Fin (n+2))=(0 : Fin (n+1)).succ := by
        apply Fin.ext
        simp
      simpa only [List.ofFn_succ,RouteOK,ho,hz,h1] using And.intro hh ht

/-- The occupied source prefix grows by exactly the current run position. -/
theorem northOccupied_succ (b final : Bool) (j : Nat) :
    northOccupied b final (j+1)=insert (northPos b j) (northOccupied b final j) := by
  simp [northOccupied,Finset.range_add_one,Finset.image_insert,Finset.union_insert]

/-- The complete dependent north-run subroute, stopping before its inserted
bridge. The list is the source run's own Fin index order. -/
theorem store_north_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ j,0<S.glue.strength (northPort s b j)) :
    RouteOK S (canonicalIndex S.tileSet) (northOccupied b final 0)
      (List.ofFn (northCell s b)) := by
  apply route_ofFn S (canonicalIndex S.tileSet) _ (northCell s b) (northOccupied b final)
  · intro j hj
    exact ⟨yp,store_north_localStep S hstock s b final ⟨j,by omega⟩ hj (hstrength (j+1))⟩
  · intro j hj
    rw [north_position]
    exact northOccupied_succ b final j

/-- The final north-run output reaches the source-inserted crossing bridge,
not the translated top terminal. -/
theorem store_north_bridge_localStep (S : System 3 Label)
    (hstock : S.tileSet=Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (i : Fin (northRunCount b (step s b).1))
    (hi : i.val+1=northRunCount b (step s b).1)
    (hstrength : 0<S.glue.strength (bridgePort s b false)) :
    LocalStepOK S (canonicalIndex S.tileSet) (northOccupied b final i.val)
      ⟨northCell s b i,yp,bridgeCell s b⟩ := by
  have hpos : (bridgeCell s b).1=northPos b (i.val+1) := by
    have hh := northRun_height b (step s b).1
    have hy : sourceStoreY (step s b).1=sourceStartY b+1+((i.val+1 : Nat) : Int) := by
      rw [hi]
      omega
    simp [bridgeCell,storeBridge,northPos,hy]
  have hout : (northCell s b i).2 yp=some (bridgePort s b false) := by
    rw [northCell_faces]
    by_cases hs : hasTail s=true <;> simp [wrapNative,bridgePort,hs,hi,ym,yp]
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (northCell s b i).1 yp=(bridgeCell s b).1
    rw [north_position,hpos]
    ext a
    fin_cases a <;> simp [northPos,nbr,yp,pos,Direction.step,AxisSign.coefficient] <;> omega
  · change (bridgeCell s b).1 ∉ northOccupied b final i.val
    rw [hpos]
    exact north_fresh b final i.val
  · change indexedIncoming S _ (northCell s b i).2 yp = _
    simp only [indexedIncoming,hout,hstrength,↓reduceIte]
    have hop : yp.opposite=ym := by decide
    rw [hop]
    have hindex : (canonicalIndex S.tileSet).lookup (ym,some (bridgePort s b false)) =
        Q6StructuralOddFamily.stationFamily.fibre ym (some (bridgePort s b false)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),Family.mem_fibre,hstock]
    rw [hindex,station_bridge_fibre]
  · intro e he
    rcases north_other_faces s b final i e he with ho | hn
    · exact Or.inl ho
    · right
      change indexedIncoming S _ (northCell s b i).2 e=∅
      rw [indexedIncoming,hn]

/-! The six odd terminal roles remain after the inserted bridge. Their final
native returnPort patch is preserved; this subroute stops at that role. -/

def terminalPos (w : Bool) : StoreTerminalRole → Position 3
  | .topDrop => pos (-1) (sourceStoreY w+1) 2
  | .lowerTurn => pos (-1) (sourceStoreY w+1) 1
  | .eastZero => pos 0 (sourceStoreY w+1) 1
  | .eastOne => pos 1 (sourceStoreY w+1) 1
  | .eastDrop => pos 2 (sourceStoreY w+1) 1
  | .returnPort => pos 2 (sourceStoreY w+1) 0

private theorem terminal_position (s : State) (b : Bool) (k : StoreTerminalRole) :
    (terminalCell s b k).1=terminalPos (step s b).1 k := by
  cases k <;> simp [terminalCell,storeTerminalCell,storeTerminalIndex,oddTerminal,
    terminalPos,northShift,pos]

def terminalRoles : List StoreTerminalRole :=
  [.topDrop,.lowerTurn,.eastZero,.eastOne,.eastDrop,.returnPort]

def terminalSource : TerminalBodyRole → StoreTerminalRole
  | .lowerTurn => .topDrop | .eastZero => .lowerTurn | .eastOne => .eastZero
  | .eastDrop => .eastOne | .returnPort => .eastDrop

def terminalOut : TerminalBodyRole → Direction 3
  | .lowerTurn | .returnPort => zm
  | .eastZero | .eastOne | .eastDrop => xp

def terminalBaseOccupied (b final w : Bool) : Finset (Position 3) :=
  insert (pos (storeX true) (sourceStoreY w) 2)
    (northOccupied b final (northRunCount b w))

def terminalOccupied (b final w : Bool) (k : TerminalBodyRole) : Finset (Position 3) :=
  ((terminalRoles.take (terminalBodyIndex k)).foldl
    (fun occupied r => insert (terminalPos w r) occupied) (terminalBaseOccupied b final w))

private theorem terminal_output (s : State) (b : Bool) (k : TerminalBodyRole) :
    (terminalCell s b (terminalSource k)).2 (terminalOut k)=some (terminalBodyPort s b k) := by
  cases k <;> by_cases hs : hasTail s=true <;>
    simp [terminalCell,terminalSource,terminalOut,terminalBodyPort,terminalBodyIndex,
      storeTerminalCell,storeTerminalIndex,oddTerminal,northShift,nativeStoreTile,
      wrapNative,shiftedStoreTile,storeSite,storeX,tile2,hs,xp,xm,ym,yp,zm,zp,pos]

private theorem terminal_other_faces (s : State) (b final : Bool) (k : TerminalBodyRole)
    (e : Direction 3) (he : e ≠ terminalOut k) :
    nbr (terminalCell s b (terminalSource k)).1 e ∈ terminalOccupied b final (step s b).1 k ∨
      (terminalCell s b (terminalSource k)).2 e=none := by
  rw [terminal_position]
  rcases e with ⟨axis,sign⟩
  cases k <;> fin_cases axis <;> cases sign
  all_goals first
    | exact False.elim (he rfl)
    | (left; generalize (step s b).1=w; cases b <;> cases final <;> cases w <;> decide)
    | (right; by_cases hs : hasTail s=true <;>
        simp [terminalCell,terminalSource,storeTerminalCell,storeTerminalIndex,
          oddTerminal,northShift,nativeStoreTile,wrapNative,shiftedStoreTile,
          storeSite,storeX,tile2,hs,xp,xm,ym,yp,zm,zp,pos] <;> omega)

/-- All five source terminal edges, including the final arrival at the
native-patched returnPort. No continuation from returnPort is asserted here. -/
theorem store_terminal_localStep (S : System 3 Label)
    (hstock : S.tileSet=Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (k : TerminalBodyRole)
    (hstrength : 0<S.glue.strength (terminalBodyPort s b k)) :
    LocalStepOK S (canonicalIndex S.tileSet) (terminalOccupied b final (step s b).1 k)
      ⟨terminalCell s b (terminalSource k),terminalOut k,terminalCell s b (terminalBodyRole k)⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (terminalCell s b (terminalSource k)).1 (terminalOut k)=
      (terminalCell s b (terminalBodyRole k)).1
    rw [terminal_position,terminal_position]
    generalize (step s b).1=w
    cases k <;> cases w <;> decide
  · change (terminalCell s b (terminalBodyRole k)).1 ∉ terminalOccupied b final (step s b).1 k
    rw [terminal_position]
    generalize (step s b).1=w
    cases k <;> cases b <;> cases final <;> cases w <;> decide
  · change indexedIncoming S _ (terminalCell s b (terminalSource k)).2 (terminalOut k)=_
    simp only [indexedIncoming,terminal_output,hstrength,↓reduceIte]
    have hop : (terminalOut k).opposite=terminalBodyFace k := by cases k <;> decide
    rw [hop]
    have hindex : (canonicalIndex S.tileSet).lookup
        (terminalBodyFace k,some (terminalBodyPort s b k)) =
        Q6StructuralOddFamily.stationFamily.fibre (terminalBodyFace k) (some (terminalBodyPort s b k)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),Family.mem_fibre,hstock]
    rw [hindex,station_terminal_fibre]
  · intro e he
    rcases terminal_other_faces s b final k e he with ho | hn
    · exact Or.inl ho
    · right
      change indexedIncoming S _ (terminalCell s b (terminalSource k)).2 e=∅
      rw [indexedIncoming,hn]

/-- The complete six-role odd terminal subroute in its original source order. -/
theorem store_terminal_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ k,0<S.glue.strength (terminalBodyPort s b k)) :
    RouteOK S (canonicalIndex S.tileSet) (terminalBaseOccupied b final (step s b).1)
      (terminalRoles.map (terminalCell s b)) := by
  refine ⟨⟨_,store_terminal_localStep S hstock s b final .lowerTurn (hstrength .lowerTurn)⟩,?_⟩
  rw [terminal_position]
  refine ⟨⟨_,store_terminal_localStep S hstock s b final .eastZero (hstrength .eastZero)⟩,?_⟩
  rw [terminal_position]
  refine ⟨⟨_,store_terminal_localStep S hstock s b final .eastOne (hstrength .eastOne)⟩,?_⟩
  rw [terminal_position]
  refine ⟨⟨_,store_terminal_localStep S hstock s b final .eastDrop (hstrength .eastDrop)⟩,?_⟩
  rw [terminal_position]
  exact ⟨⟨_,store_terminal_localStep S hstock s b final .returnPort (hstrength .returnPort)⟩,True.intro⟩

/-- The inserted store bridge leads to the translated topDrop, preserving
the source insertion order [bridge, translated crossing]. -/
theorem store_bridge_top_localStep (S : System 3 Label)
    (hstock : S.tileSet=Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : 0<S.glue.strength (bridgePort s b true)) :
    LocalStepOK S (canonicalIndex S.tileSet) (northOccupied b final (northRunCount b (step s b).1))
      ⟨bridgeCell s b,yp,terminalCell s b .topDrop⟩ := by
  have hout : (bridgeCell s b).2 yp=some (bridgePort s b true) := by
    rw [bridgeCell_faces]
    simp [tile2,ym,yp]
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (bridgeCell s b).1 yp=(terminalCell s b .topDrop).1
    rw [terminal_position]
    change nbr (pos (storeX true) (sourceStoreY (step s b).1) 2) yp=
      terminalPos (step s b).1 .topDrop
    generalize (step s b).1=w
    cases w <;> decide
  · change (terminalCell s b .topDrop).1 ∉ northOccupied b final (northRunCount b (step s b).1)
    rw [terminal_position]
    generalize (step s b).1=w
    cases b <;> cases final <;> cases w <;> decide
  · change indexedIncoming S _ (bridgeCell s b).2 yp = _
    simp only [indexedIncoming,hout,hstrength,↓reduceIte]
    have hop : yp.opposite=ym := by decide
    rw [hop]
    have hindex : (canonicalIndex S.tileSet).lookup (ym,some (bridgePort s b true)) =
        Q6StructuralOddFamily.stationFamily.fibre ym (some (bridgePort s b true)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),Family.mem_fibre,hstock]
    rw [hindex,station_top_fibre]
  · intro e he
    by_cases hy : e=ym
    · subst e
      left
      change nbr (pos (storeX true) (sourceStoreY (step s b).1) 2) ym ∈
        northOccupied b final (northRunCount b (step s b).1)
      generalize (step s b).1=w
      cases b <;> cases final <;> cases w <;> decide
    · right
      have hn : (bridgeCell s b).2 e=none := by rw [bridgeCell_faces]; simp [tile2,hy,he]
      change indexedIncoming S _ (bridgeCell s b).2 e=∅
      rw [indexedIncoming,hn]

/-- Source order of the entire native odd store summand. The crossing inserts
bridge before topDrop, while every dependent north-run index occurs once. -/
theorem store_source_schedule (s : State) (b : Bool) :
    (shiftedStorePiece true s b).map (fun qt => (qt.1,nativeStoreTile true s b qt.1 qt.2)) =
      initialRoles.map (initialCell s b) ++
      (List.finRange (northRunCount b (step s b).1)).map (northCell s b) ++
      [bridgeCell s b] ++ terminalRoles.map (terminalCell s b) := by
  let rawRun := fun (i : Fin (northRunCount b (step s b).1)) =>
    rawStoreRoleCell ⟨(s,b),Sum.inr (Sum.inl i)⟩
  let trans := fun (qt : Position 3 × PhysicalTile 3 Label) =>
    let y := sourceStoreY (step s b).1
    let shifted := (northShift y qt.1,shiftedStoreTile true s b qt.1 qt.2)
    if qt.1=pos (storeX true) y 2 then [storeBridge true s b,shifted] else [shifted]
  let native := fun (qt : Position 3 × PhysicalTile 3 Label) =>
    (qt.1,nativeStoreTile true s b qt.1 qt.2)
  have hraw : rawStorePiece true s b = initialRoles.map (storeInitialCell (s,b)) ++
      (List.finRange (northRunCount b (step s b).1)).map rawRun ++
      terminalRoles.map (storeTerminalCell (s,b)) := by
    simp [rawStorePiece,initialRoles,terminalRoles,storeInitialCell,storeTerminalCell,
      storeTerminalIndex,oddTerminal,rawRun,rawStoreRoleCell,storeX,List.append_assoc]
  have hn (k : StoreInitialRole) : (storeInitialCell (s,b) k).1 ≠
      pos (storeX true) (sourceStoreY (step s b).1) 2 := by
    intro he
    have hy := congrArg (fun p : Position 3 => p 1) he
    have hqy : (storeInitialCell (s,b) k).1 1=sourceStartY b := by cases k <;> rfl
    change (storeInitialCell (s,b) k).1 1=sourceStoreY (step s b).1 at hy
    rw [hqy] at hy
    have hlt : ∀ x w : Bool,sourceStartY x<sourceStoreY w := by decide
    exact (ne_of_lt (hlt b (step s b).1)) hy
  have hinit : ((initialRoles.map (storeInitialCell (s,b))).flatMap trans).map native =
      initialRoles.map (initialCell s b) := by
    simp [initialRoles,trans,native,hn .start,hn .second,hn .bridgeStart,hn .northCorner,initialCell]
  have hrunCell (i : Fin (northRunCount b (step s b).1)) :
      (trans (rawRun i)).map native=[northCell s b i] := by
    have hn : (rawRun i).1 ≠ pos (storeX true) (sourceStoreY (step s b).1) 2 := by
      intro he
      have hy := congrArg (fun p : Position 3 => p 1) he
      change sourceStartY b+1+(i.val : Int)=sourceStoreY (step s b).1 at hy
      have hh := northRun_height b (step s b).1
      have hi := i.isLt
      omega
    simp [trans,hn,native,northCell,rawRun]
  have hrun : (((List.finRange (northRunCount b (step s b).1)).map rawRun).flatMap trans).map native =
      (List.finRange (northRunCount b (step s b).1)).map (northCell s b) := by
    simp only [List.flatMap_map,List.map_flatMap,hrunCell]
    generalize List.finRange (northRunCount b (step s b).1)=xs
    induction xs with
    | nil => rfl
    | cons i xs ih => simpa using congrArg (List.cons (northCell s b i)) ih
  have hterminal : ((terminalRoles.map (storeTerminalCell (s,b))).flatMap trans).map native =
      [bridgeCell s b] ++ terminalRoles.map (terminalCell s b) := by
    simp [terminalRoles,trans,native,storeTerminalCell,storeTerminalIndex,oddTerminal,
      terminalCell,bridgeCell,storeX,pos]
  change ((rawStorePiece true s b).flatMap trans).map native = _
  rw [hraw,List.flatMap_append,List.flatMap_append,List.map_append,List.map_append]
  rw [hinit,hrun,hterminal]
  simp [List.append_assoc]

end Tile.Section4.Round3.Q6StructuralStoreSchedule
#print axioms Tile.Section4.Round3.Q6StructuralStoreSchedule.store_entry_localStep

#print axioms Tile.Section4.Round3.Q6StructuralStoreSchedule.store_initial_localStep
#print axioms Tile.Section4.Round3.Q6StructuralStoreSchedule.store_initial_routeOK

#print axioms Tile.Section4.Round3.Q6StructuralStoreSchedule.store_initial_source_prefix

#print axioms Tile.Section4.Round3.Q6StructuralStoreSchedule.store_north_localStep

#print axioms Tile.Section4.Round3.Q6StructuralStoreSchedule.store_corner_localStep

#print axioms Tile.Section4.Round3.Q6StructuralStoreSchedule.store_north_routeOK

#print axioms Tile.Section4.Round3.Q6StructuralStoreSchedule.store_north_bridge_localStep

#print axioms Tile.Section4.Round3.Q6StructuralStoreSchedule.store_terminal_routeOK

#print axioms Tile.Section4.Round3.Q6StructuralStoreSchedule.store_bridge_top_localStep

#print axioms Tile.Section4.Round3.Q6StructuralStoreSchedule.store_source_schedule
