/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.StoreEntryJoint

@[expose] public section


/-! The reader prefix includes its exact native-store entry sentinel. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.StoreEntryRoute
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StructuralStore
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.ReaderRoute Tile.Construction.Passes.Fan.ReaderJoint

/-- The reader's final SA output faces the native-store start. Its only
other nonblank face meets the preceding reader tile. -/
theorem entry_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : pos 0 (sourceStartY b) 0 ∉ occupied)
    (hback : readerPos b .branchBack ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(readerPos b .branchLow,readerTile p s b .branchLow),xm,
        (pos 0 (sourceStartY b) 0,startTile p s b)⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · change nbr (readerPos b .branchLow) xm = pos 0 (sourceStartY b) 0
    cases b <;> decide
  · exact Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ xm (.north (.sa p s b)) (reader_exit p s b)
      (Tile.Construction.Passes.Fan.StoreEntryJoint.canonical_fibre p s b)
  · intro e he
    by_cases hb : e = (if b then ym else yp)
    · left
      subst e
      have heq : nbr (readerPos b .branchLow) (if b then ym else yp) =
          readerPos b .branchBack := by cases b <;> decide
      exact heq.symm ▸ hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      simp [readerTile,hb,he]

/-- The eight-reader source prefix routes through its native-store start
sentinel in the canonical FAN-local union. -/
theorem reader_store_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
        (readerPiece p s b ++ [(pos 0 (sourceStartY b) 0,startTile p s b)]) := by
  simp only [readerPiece,List.map_cons,List.map_nil,List.cons_append,List.nil_append,RouteOK]
  refine ⟨⟨out b .ln0, ?_⟩, ?_⟩
  · apply localStep S hstock hpos p s b .ln0
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
  refine ⟨⟨out b .ln1, ?_⟩, ?_⟩
  · apply localStep S hstock hpos p s b .ln1
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
  refine ⟨⟨out b .bi, ?_⟩, ?_⟩
  · apply localStep S hstock hpos p s b .bi
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
  refine ⟨⟨out b .cp, ?_⟩, ?_⟩
  · apply localStep S hstock hpos p s b .cp
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
  refine ⟨⟨out b .branch, ?_⟩, ?_⟩
  · apply localStep S hstock hpos p s b .branch
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
  refine ⟨⟨out b .q, ?_⟩, ?_⟩
  · apply localStep S hstock hpos p s b .q
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
  refine ⟨⟨out b .d, ?_⟩, ?_⟩
  · apply localStep S hstock hpos p s b .d
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
  refine ⟨⟨xm, ?_⟩, trivial⟩
  apply entry_localStep S hstock hpos p s b
  · cases b <;> decide
  · cases b <;> decide

#print axioms entry_localStep
#print axioms reader_store_route
end Tile.Construction.Passes.Fan.StoreEntryRoute
