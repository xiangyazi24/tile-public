/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReaderRoute
public import Tile.Checker.FiniteSingletonRoute

@[expose] public section


/-! Actual eight-move reader prefix of the odd station schedule. The canonical
stock is the full typed odd source family; this prefix does not yet cover
store/return/marker/BACKWRITE/guide or the station exits. -/
set_option autoImplicit false
namespace Tile.Construction.Prefix.ReaderSchedule
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.StationRouteReceivers
open Tile.Construction.Prefix.ReaderRoute
open Tile.Construction.Prefix.Transition (hasTail)

set_option backward.isDefEq.respectTransparency false in
inductive Edge where
  | lu | ln | pb | bl | en | branch | back
  deriving DecidableEq, Fintype

def sourceRole : Edge → Role
  | .lu => .lu | .ln => .ln | .pb => .pb | .bl => .bl
  | .en => .en | .branch => .branch | .back => .branchBack

def targetRole : Edge → Role
  | .lu => .ln | .ln => .pb | .pb => .bl | .bl => .en
  | .en => .branch | .branch => .branchBack | .back => .branchLow

def ordinal : Edge → Nat
  | .lu => 0 | .ln => 1 | .pb => 2 | .bl => 3
  | .en => 4 | .branch => 5 | .back => 6

def out (b : Bool) : Edge → Direction 3
  | .lu | .ln | .bl => xp | .pb => zm | .branch => xm
  | .en | .back => if b then yp else ym

def port (s : State) (b : Bool) : Edge → Label
  | .lu => lnPort s | .ln => pbPort s
  | .pb => inputLabel s .bl | .bl => inputLabel s .en
  | .en => inputLabel s (.branch b)
  | .branch => inputLabel s (.back b)
  | .back => inputLabel s (.low b)

/-- Driver blockers for the selected bit and either eventual station exit. -/
def initialOccupied (b final : Bool) : Finset (Position 3) :=
  {pos (-1) 1 0, if b then pos 2 0 0 else pos 2 2 0,
    if final then pos 31 1 1 else pos 31 2 0}

def roles : List Role := [.lu,.ln,.pb,.bl,.en,.branch,.branchBack,.branchLow]

def occupied (b final : Bool) (k : Edge) : Finset (Position 3) :=
  ((roles.take (ordinal k)).map (readerPos b)).foldl
    (fun acc p => insert p acc) (initialOccupied b final)

private theorem output_face (s : State) (b : Bool) (k : Edge) :
    readerTile true s b (sourceRole k) (out b k) = some (port s b k) := by
  cases k <;> cases b <;> by_cases hs : Tile.Construction.Prefix.Transition.hasTail s=true <;>
    simp [readerTile,rawTile,sourceRole,out,port,lnPort,pbPort,inputLabel,
      rawInput,hs,xm,xp,ym,yp,zm,zp]

private theorem receiving_fibre (s : State) (b : Bool) (k : Edge) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (out b k).opposite (some (port s b k)) =
      {readerTile true s b (targetRole k)} := by
  cases k with
  | lu => exact station_ln_fibre s b
  | ln => exact station_pb_fibre s b
  | pb => exact station_reader_fibre s .bl
  | bl => exact station_reader_fibre s .en
  | en =>
    cases b with
    | false =>
      have hop : ym.opposite=yp := by decide
      simpa [out,port,targetRole,receiver,inputFace,inputBit,inputRole,hop] using
          station_reader_fibre s (.branch false)
    | true =>
      have hop : yp.opposite=ym := by decide
      simpa [out,port,targetRole,receiver,inputFace,inputBit,inputRole,hop] using
          station_reader_fibre s (.branch true)
  | branch => exact station_reader_fibre s (.back b)
  | back =>
    cases b with
    | false =>
      have hop : ym.opposite=yp := by decide
      simpa [out,port,targetRole,receiver,inputFace,inputBit,inputRole,hop] using
          station_reader_fibre s (.low false)
    | true =>
      have hop : yp.opposite=ym := by decide
      simpa [out,port,targetRole,receiver,inputFace,inputBit,inputRole,hop] using
          station_reader_fibre s (.low true)

private theorem next_position (b : Bool) (k : Edge) :
    nbr (readerPos b (sourceRole k)) (out b k) = readerPos b (targetRole k) := by
  cases k <;> cases b <;> decide

private theorem next_fresh (b final : Bool) (k : Edge) :
    readerPos b (targetRole k) ∉ occupied b final k := by
  cases k <;> cases b <;> cases final <;> decide

private theorem other_faces (s : State) (b final : Bool) (k : Edge)
    (e : Direction 3) (hne : e ≠ out b k) :
    nbr (readerPos b (sourceRole k)) e ∈ occupied b final k ∨
      readerTile true s b (sourceRole k) e = none := by
  rcases e with ⟨axis,sign⟩
  cases k <;> cases b <;> cases final <;> fin_cases axis <;> cases sign
  all_goals first
    | exact False.elim (hne rfl)
    | exact Or.inl (by decide)
    | (right; simp [sourceRole,readerTile,rawTile,xm,xp,ym,yp,zm,zp])

/-- Every edge in the reader prefix satisfies LocalStepOK, including the
read-guard-blocked alternate EN branch, in the entire typed odd station stock. -/
theorem reader_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (k : Edge)
    (hstrength : 0 < S.glue.strength (port s b k)) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied b final k)
      ⟨(readerPos b (sourceRole k),readerTile true s b (sourceRole k)),out b k,
        (readerPos b (targetRole k),readerTile true s b (targetRole k))⟩ := by
  refine ⟨next_position b k,next_fresh b final k,?_,?_⟩
  · change indexedIncoming S _ (readerTile true s b (sourceRole k)) (out b k) = _
    simp only [indexedIncoming,output_face,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup ((out b k).opposite,some (port s b k)) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre (out b k).opposite
            (some (port s b k)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
    rw [hi,receiving_fibre]
  · intro e he
    rcases other_faces s b final k e he with ho | hb
    · exact Or.inl ho
    · right
      change indexedIncoming S _ (readerTile true s b (sourceRole k)) e = ∅
      rw [indexedIncoming,hb]

/-- RouteOK for the first eight actual station moves, for both exit guards.
The continuation from branchLow into the store remains the next clause. -/
theorem reader_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ k,0 < S.glue.strength (port s b k)) :
    RouteOK S (canonicalIndex S.tileSet) (initialOccupied b final) (readerPiece true s b) := by
  refine ⟨⟨_,reader_localStep S hstock s b final .lu (hstrength .lu)⟩,?_⟩
  refine ⟨⟨_,reader_localStep S hstock s b final .ln (hstrength .ln)⟩,?_⟩
  refine ⟨⟨_,reader_localStep S hstock s b final .pb (hstrength .pb)⟩,?_⟩
  refine ⟨⟨_,reader_localStep S hstock s b final .bl (hstrength .bl)⟩,?_⟩
  refine ⟨⟨_,reader_localStep S hstock s b final .en (hstrength .en)⟩,?_⟩
  refine ⟨⟨_,reader_localStep S hstock s b final .branch (hstrength .branch)⟩,?_⟩
  exact ⟨⟨_,reader_localStep S hstock s b final .back (hstrength .back)⟩,True.intro⟩

end Tile.Construction.Prefix.ReaderSchedule
#print axioms Tile.Construction.Prefix.ReaderSchedule.reader_localStep
#print axioms Tile.Construction.Prefix.ReaderSchedule.reader_routeOK
