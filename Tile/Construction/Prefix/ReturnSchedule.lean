/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.DoubleComposition
public import Tile.Construction.Prefix.ReturnRoute

@[expose] public section


/-!
# Both entrances to the actual native-return source route

The ordinary entrance is StoreExit's direct branch. The tail entrance follows
the last doublePiece role upward into that same first native-return source
cell. The occupied prefix includes the complete earlier store and double roles.
-/
set_option autoImplicit false
namespace Tile.Construction.Prefix.ReturnSchedule

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store
open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift
open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail
open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.StoreRoute
open Tile.Construction.Prefix.StoreSchedule Tile.Construction.Prefix.StoreExit
open Tile.Construction.Prefix.DoubleRoute Tile.Construction.Prefix.DoubleSchedule
open Tile.Construction.Prefix.ReturnRoute

/-- The native return starts east of the completed store, at z=0. -/
theorem return_start_position (s : State) (b : Bool) :
    (returnStartCell s b).1=pos 3 (sourceStoreY (step s b).1+1) 0 := by
  cases hw : (step s b).1 <;>
    simp [returnStartCell,returnPoint,returnPoints,oddReturnPoints,northShift,sourceStoreY,hw,pos]

private theorem preserves_insert (P : Position 3 → Prop) (o : Finset (Position 3)) (p : Position 3)
    (ho : ∀ q ∈ o,P q) (hp : P p) : ∀ q ∈ insert p o,P q := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact hp
  · exact ho q hq

private theorem preserves_fold {α : Type} (P : Position 3 → Prop)
    (xs : List α) (f : α → Position 3) (o : Finset (Position 3))
    (ho : ∀ q ∈ o,P q) (hf : ∀ a,P (f a)) :
    ∀ q ∈ xs.foldl (fun acc a => insert (f a) acc) o,P q := by
  induction xs generalizing o with
  | nil => exact ho
  | cons a xs ih => exact ih _ (preserves_insert P o (f a) ho (hf a))

def BeforeReturn (q : Position 3) : Prop := q 0≤2 ∨ q 0=31

private theorem reader_before (b final : Bool) :
    ∀ q ∈ insert (readerPos b .branchLow) (entryOccupied b final),BeforeReturn q := by
  have hr : ∀ r,BeforeReturn (readerPos b r) := by
    intro r
    cases r <;> cases b <;> simp [BeforeReturn,readerPos,pos]
  have hb : ∀ q ∈ Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final,
      BeforeReturn q := by
    cases b <;> cases final <;>
      simp [Tile.Construction.Prefix.ReaderSchedule.initialOccupied,BeforeReturn,pos]
  have hf : ∀ q ∈ Tile.Construction.Prefix.ReaderSchedule.occupied b final .back,
      BeforeReturn q := by
    unfold Tile.Construction.Prefix.ReaderSchedule.occupied
    rw [List.foldl_map]
    exact preserves_fold BeforeReturn _ (readerPos b) _ hb hr
  exact preserves_insert _ _ _ (preserves_insert _ _ _ hf (hr .branchBack)) (hr .branchLow)

private theorem north_before (b final : Bool) (n : Nat) :
    ∀ q ∈ northOccupied b final n,BeforeReturn q := by
  have hi : ∀ r,BeforeReturn (initialPos b r) := by
    intro r
    cases r <;> simp [BeforeReturn,initialPos,pos]
  have hb : ∀ q ∈ northBaseOccupied b final,BeforeReturn q :=
    preserves_fold BeforeReturn initialRoles (initialPos b) _ (reader_before b final) hi
  intro q hq
  rcases Finset.mem_union.mp hq with hq | hq
  · exact hb q hq
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    simp [BeforeReturn,northPos,storeX,pos]

theorem doubleBase_before (b final w : Bool) :
    ∀ q ∈ doubleBase b final w,BeforeReturn q := by
  have ht : ∀ r,BeforeReturn (terminalPos w r) := by
    intro r
    cases r <;> simp [BeforeReturn,terminalPos,pos]
  have hb : ∀ q ∈ terminalBaseOccupied b final w,BeforeReturn q :=
    preserves_insert _ _ _ (north_before b final _) (by simp [BeforeReturn,pos,storeX])
  have hf : ∀ q ∈ terminalOccupied b final w .returnPort,BeforeReturn q :=
    preserves_fold BeforeReturn _ (terminalPos w) _ hb ht
  exact preserves_insert _ _ _ (preserves_insert _ _ _ hf (ht .eastDrop)) (ht .returnPort)

private theorem double_exit_fresh (s : State) (b final : Bool) :
    (returnStartCell s b).1 ∉ doubleOccupied b final (step s b).1 29 := by
  rw [return_start_position]
  intro h
  rcases Finset.mem_union.mp h with h | h
  · have hb := doubleBase_before b final (step s b).1 _ h
    simp [BeforeReturn,pos] at hb
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    have hn := double_neg (step s b).1 i
    rw [he] at hn
    simp [pos] at hn

/-- The last double role reaches the actual first native-return position. -/
theorem double_exit_geometry (s : State) (b : Bool) :
    nbr (doubleCell s b 29).1 zp=(returnStartCell s b).1 := by
  rw [return_start_position]
  change nbr (doublePos (step s b).1 29) zp=_
  generalize (step s b).1=w
  cases w <;> decide

private theorem double_exit_output (s : State) (b : Bool) :
    (doubleCell s b 29).2 zp=some (.doubleOut true s b) := by
  simp [doubleCell,doubleTile,doubleIncoming,doubleOutgoing,doublePoint,doublePoints,doublePrev,
    doubleNext,toward,zp,zm]

private theorem double_exit_other_faces (s : State) (b final : Bool)
    (d : Direction 3) (hd : d≠zp) :
    nbr (doubleCell s b 29).1 d ∈ doubleOccupied b final (step s b).1 29 ∨
      (doubleCell s b 29).2 d=none := by
  by_cases hz : d=zm
  · subst d
    left
    have hg : nbr (doublePos (step s b).1 29) zm=doublePos (step s b).1 28 := by
      generalize (step s b).1=w
      cases w <;> decide
    change nbr (doublePos (step s b).1 29) zm ∈ _
    rw [hg]
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨28,by simp,rfl⟩
  · right
    simp [doubleCell,doubleTile,doubleIncoming,doubleOutgoing,doublePoint,doublePoints,doublePrev,
      doubleNext,toward,hd,hz]

/-- The tail entrance joins the checked double route to the same return
first role used by the ordinary store entrance. -/
theorem double_exit_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s=true)
    (hstrength : 0<S.glue.strength (.doubleOut true s b)) :
    LocalStepOK S (canonicalIndex S.tileSet) (doubleOccupied b final (step s b).1 29)
      ⟨doubleCell s b 29,zp,returnStartCell s b⟩ := by
  refine ⟨double_exit_geometry s b,double_exit_fresh s b final,?_,?_⟩
  · change indexedIncoming S _ (doubleCell s b 29).2 zp=_
    simp only [indexedIncoming,double_exit_output,hstrength,↓reduceIte]
    have hop : zp.opposite=zm := by decide
    rw [hop]
    have hindex : (canonicalIndex S.tileSet).lookup (zm,some (.doubleOut true s b)) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre zm (some (.doubleOut true s b)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
    rw [hindex,station_tail_return_fibre s b hs]
  · intro d hd
    rcases double_exit_other_faces s b final d hd with ho | hn
    · exact Or.inl ho
    · right
      change indexedIncoming S _ (doubleCell s b 29).2 d=∅
      rw [indexedIncoming,hn]

end Tile.Construction.Prefix.ReturnSchedule

#print axioms Tile.Construction.Prefix.ReturnSchedule.return_start_position
#print axioms Tile.Construction.Prefix.ReturnSchedule.double_exit_geometry
#print axioms Tile.Construction.Prefix.ReturnSchedule.double_exit_localStep
