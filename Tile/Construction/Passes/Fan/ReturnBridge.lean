/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.ReturnBridgeReceivers
public import Tile.Construction.Passes.Fan.ReturnBridgeExclusion

@[expose] public section


/-! Exact canonical receiver fibres for the two native return crossing edges.
Bridge index one belongs to the return path; index zero is the store bridge. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.ReturnBridge
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StructuralReturn
open Tile.Construction.Passes.Fan.ReturnBridgeReceivers
open Tile.Construction.Passes.Fan.ReturnBridgeExclusion
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.StructuralRouteRoles

/-- The producer-side receiver is the inserted bridge; its output-side receiver
is the original successor with its incoming face patched. -/
def receiver (p : Parity) (s : State) (b v : Bool) : PhysicalTile 3 Label :=
  if v then changedReturnTile p s b
    ⟨(crossingIndex p (output s b).1).val+1,crossing_next_lt p (output s b).1⟩
  else (returnBridge p s b).2

/-- Classification in the native source path, including inserted rows. -/
theorem path_receiver (p q : Parity) (s u : State) (b c v : Bool)
    (x : PhysicalMove 3 Label) (hx : x ∈ nativeReturnPath q u c)
    (hf : x.2 yp = some (.north (.bridge (transition p s b) 1 v))) :
    x.2 = receiver p s b v := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hx
  have hrow : changedReturnTile q u c j yp = some (.north (.bridge (transition p s b) 1 v)) →
      changedReturnTile q u c j = receiver p s b v := by
    intro h
    cases v
    · exact False.elim (changed_no_false p q s u b c j h)
    · exact changed_true_receiver p q s u b c j h
  have hbridge : (returnBridge q u c).2 yp = some (.north (.bridge (transition p s b) 1 v)) →
      (returnBridge q u c).2 = receiver p s b v := by
    intro h
    cases v
    · simp only [returnBridge,tile2,ite_true] at h
      have he := (NorthPort.bridge.inj (Label.north.inj (Option.some.inj h))).1
      obtain ⟨hq,hu,hc⟩ := Tile.Construction.Passes.Fan.StoreStart.transition_key p q s u b c he
      subst q; subst u; subst c
      rfl
    · simp [returnBridge,tile2] at h
  by_cases hc : crossesDown q (output u c).1 j = true
  · simp only [hc,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · exact hrow hf
    · exact hbridge hf
  · simp [hc] at hj
    subst x
    exact hrow hf

/-- All remaining station components exclude bridge index one. -/
theorem station_receiver (p : Parity) (s : State) (b v : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t yp = some (.north (.bridge (transition p s b) 1 v))) :
    t = receiver p s b v := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hn | hfork
  · rcases List.mem_append.mp hn with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (noBridgeOne_readerPiece q u c (x,t) hreader yp p s b v hf)
          · exact False.elim (noBridgeOne_nativeStorePiece q u c (x,t) hstore yp p s b v hf)
        · exact False.elim (noBridgeOne_excursionPiece q u c (x,t) he yp p s b v hf)
      · rcases List.mem_append.mp hr with hp | hl
        · exact path_receiver p q s u b c v (x,t) hp hf
        · exact False.elim (noBridgeOne_nativeLoTail q u c (x,t) hl yp p s b v hf)
    · exact False.elim (guide_noBridgeOne q (nextState u c) (x,t) hg yp p s b v hf)
  · have he := congrArg Prod.snd (List.mem_singleton.mp hfork)
    change t = forkTile q u c at he
    rw [he] at hf
    exact False.elim (noBridgeOne_forkTile q u c yp p s b v hf)

/-- The crossing marker inserts the actual return bridge in its station. -/
theorem bridge_mem_station (p : Parity) (s : State) (b : Bool) :
    (returnBridge p s b).2 ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,(returnBridge p s b).1,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨crossingIndex p (output s b).1,by simp,?_⟩
  simp [crossesDown_iff]

/-- Both receiving faces have the actual bridge port selected by the edge. -/
theorem receiver_face (p : Parity) (s : State) (b v : Bool) :
    receiver p s b v yp = some (.north (.bridge (transition p s b) 1 v)) := by
  cases v
  · simp [receiver,returnBridge,tile2]
  · have hi : (crossingIndex p (output s b).1).val+1 ≠ 0 := by omega
    simp [receiver,changedReturnTile,hi,crossesIn_iff,yp,ym,xm,zm]

/-- Exact receiving fibre for either edge of the inserted crossing. -/
theorem canonical_fibre (p : Parity) (s : State) (b v : Bool) :
    canonicalFanFamily.fibre yp (some (.north (.bridge (transition p s b) 1 v))) =
      {receiver p s b v} := by
  have hs : stationFamily.fibre yp (some (.north (.bridge (transition p s b) 1 v))) =
      {receiver p s b v} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hf⟩
      exact Finset.mem_singleton.mpr (station_receiver p s b v t ht hf)
    · intro ht
      have he := Finset.mem_singleton.mp ht
      subst t
      refine ⟨?_,receiver_face p s b v⟩
      cases v
      · exact bridge_mem_station p s b
      · exact Tile.Construction.Passes.Fan.ReturnInternal.changed_mem_station p s b
          ⟨(crossingIndex p (output s b).1).val+1,crossing_next_lt p (output s b).1⟩
  have hr : routeRoleFamily.fibre yp (some (.north (.bridge (transition p s b) 1 v))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noBridgeOne q r yp p s b v hf
  have hb : bfLauncherFamily.fibre yp (some (.north (.bridge (transition p s b) 1 v))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    simp [bfLauncherTile,yp,zp,zm,xp] at hf
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union,hs,hr,hb,
      Finset.union_empty]

/-- Actual source occurrence immediately above the inserted bridge. -/
def currentMove (p : Parity) (s : State) (b : Bool) : PhysicalMove 3 Label :=
  Tile.Construction.Passes.Fan.ReturnInternal.move p s b (crossingIndex p (output s b).1)

/-- Actual patched source successor immediately below the inserted bridge. -/
def nextMove (p : Parity) (s : State) (b : Bool) : PhysicalMove 3 Label :=
  Tile.Construction.Passes.Fan.ReturnInternal.move p s b
    ⟨(crossingIndex p (output s b).1).val+1,crossing_next_lt p (output s b).1⟩

/-- Even/write-false reaches the crossing by its final z lift; the other
source paths reach it from the preceding downward row. -/
def crossingBack (p : Parity) (w : Bool) : Direction 3 :=
  if !p && !w then zm else yp

/-- The source crossing input is distinct from its downward output. -/
theorem crossingBack_ne (p : Parity) (w : Bool) : crossingBack p w ≠ ym := by
  cases p <;> cases w <;> decide

/-- The unique crossing leaves downward at the threshold, with its source input preserved. -/
theorem crossing_geometry (p : Parity) (w : Bool) :
    returnPoint p w (crossingIndex p w) = (if p then 5 else 3,sourceStoreY w,3) ∧
    returnPoint p w ⟨(crossingIndex p w).val+1,crossing_next_lt p w⟩ =
      (if p then 5 else 3,sourceStoreY w-1,3) ∧
    Tile.Construction.Passes.Fan.StructuralGuide.toward (returnPoint p w (crossingIndex p w))
      (predecessor p w (crossingIndex p w)) = crossingBack p w ∧
    Tile.Construction.Passes.Fan.StructuralGuide.toward (returnPoint p w (crossingIndex p w))
      (successor p w (crossingIndex p w)) = ym ∧
    (crossingIndex p w).val ≠ 0 ∧ crossesIn p w (crossingIndex p w) = false := by
  cases p <;> cases w <;> decide

/-- The source tile above the bridge keeps its input and patches its downward output. -/
theorem current_tile (p : Parity) (s : State) (b : Bool) :
    (currentMove p s b).2 =
      tile2 (crossingBack p (output s b).1) (.north (.returnPath (transition p s b)
          (crossingIndex p (output s b).1).val))
        ym (.north (.bridge (transition p s b) 1 false)) := by
  have hg := crossing_geometry p (output s b).1
  have hc := (crossesDown_iff p (output s b).1 (crossingIndex p (output s b).1)).mpr rfl
  have hne := crossingBack_ne p (output s b).1
  funext e
  simp only [currentMove,Tile.Construction.Passes.Fan.ReturnInternal.move,changedReturnTile,
    hg.2.2.2.2.1,hg.2.2.2.2.2,hc,false_and,true_and,Bool.false_eq_true,↓reduceIte,
    returnTile,hg.2.2.1,hg.2.2.2.1,crossing_next_lt,tile2]
  split_ifs <;> simp_all [yp,ym]

/-- Shifted producer coordinate is one above the inserted bridge. -/
theorem current_position (p : Parity) (s : State) (b : Bool) :
    (currentMove p s b).1 = pos (if p then 5 else 3) (sourceStoreY (output s b).1+1) 3 := by
  change northShift (sourceStoreY (output s b).1)
    (pos (returnPoint p (output s b).1 (crossingIndex p (output s b).1)).1
      (returnPoint p (output s b).1 (crossingIndex p (output s b).1)).2.1
      (returnPoint p (output s b).1 (crossingIndex p (output s b).1)).2.2) = _
  rw [(crossing_geometry p (output s b).1).1]
  simp [northShift,pos]

/-- The source successor lies below the shift threshold and is not translated. -/
theorem next_position (p : Parity) (s : State) (b : Bool) :
    (nextMove p s b).1 = pos (if p then 5 else 3) (sourceStoreY (output s b).1-1) 3 := by
  change northShift (sourceStoreY (output s b).1)
    (pos (returnPoint p (output s b).1 ⟨(crossingIndex p (output s b).1).val+1,
        crossing_next_lt p (output s b).1⟩).1
      (returnPoint p (output s b).1 ⟨(crossingIndex p (output s b).1).val+1,
          crossing_next_lt p (output s b).1⟩).2.1
      (returnPoint p (output s b).1 ⟨(crossingIndex p (output s b).1).val+1,
          crossing_next_lt p (output s b).1⟩).2.2) = _
  rw [(crossing_geometry p (output s b).1).2.1]
  have hn : ¬sourceStoreY (output s b).1 ≤ sourceStoreY (output s b).1-1 := by omega
  simp [northShift,pos,hn]

/-- First half of the crossing uses the exact inserted return bridge. -/
theorem enter_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (returnBridge p s b).1 ∉ occupied)
    (hback : nbr (currentMove p s b).1 (crossingBack p (output s b).1) ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨currentMove p s b,ym,returnBridge p s b⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · rw [current_position]
    funext a
    fin_cases a <;> simp [returnBridge,nbr,Position.translate,Direction.step,AxisSign.coefficient,
                        ym,pos] <;> omega
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ ym (.north (.bridge (transition p s b) 1 false))
    · rw [current_tile]
      simp [tile2,Ne.symm (crossingBack_ne p (output s b).1)]
    · exact canonical_fibre p s b false
  · intro e he
    by_cases hb : e = crossingBack p (output s b).1
    · subst e
      exact Or.inl hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      rw [current_tile]
      simp [tile2,hb,he]

/-- Second half leaves the bridge through its private true port. -/
theorem leave_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (nextMove p s b).1 ∉ occupied)
    (hback : nbr (returnBridge p s b).1 yp ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨returnBridge p s b,ym,nextMove p s b⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · rw [next_position]
    funext a
    fin_cases a <;> simp [returnBridge,nbr,Position.translate,Direction.step,AxisSign.coefficient,
                        ym,pos] <;> omega
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ ym (.north (.bridge (transition p s b) 1 true))
    · simp [returnBridge,tile2,ym,yp]
    · exact canonical_fibre p s b true
  · intro e he
    by_cases hb : e = yp
    · subst e
      exact Or.inl hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      simp [returnBridge,tile2,hb,he]

/-- The complete inserted crossing composes both local steps with the shared bridge. -/
theorem crossing_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hbridge : (returnBridge p s b).1 ∉ occupied)
    (hnext : (nextMove p s b).1 ∉ insert (currentMove p s b).1 occupied)
    (hback : nbr (currentMove p s b).1 (crossingBack p (output s b).1) ∈ occupied) :
    RouteOK S (canonicalIndex S.tileSet) occupied
      [currentMove p s b,returnBridge p s b,nextMove p s b] := by
  refine ⟨⟨ym,enter_localStep S hstock hpos p s b occupied hbridge hback⟩,
    ⟨⟨ym,leave_localStep S hstock hpos p s b _ hnext ?_⟩,trivial⟩⟩
  have he : nbr (returnBridge p s b).1 yp = (currentMove p s b).1 := by
    rw [current_position]
    funext a
    fin_cases a <;> simp [returnBridge,nbr,Position.translate,Direction.step,AxisSign.coefficient,
                        yp,pos] <;> omega
  rw [he]
  exact Finset.mem_insert_self _ _

#print axioms enter_localStep
#print axioms leave_localStep
#print axioms crossing_route
#print axioms canonical_fibre
end Tile.Construction.Passes.Fan.ReturnBridge
