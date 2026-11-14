/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralSpelling
public import Tile.Section4.Round3.Q6StructuralStitch

@[expose] public section


/-!
# Even Q6SER source station

`q6ser_direct_even_stock.py` restores the native even initial LU, uses the
original 28-cell double store, and inserts the repaired 644-cell BACKWRITE
with even-private labels. The detour's 64 corners below are compressed from
its pinned source geometry (pin SHA-256
`dce47a5a0c608c83852fac4c6fcf83c8da74a025d35aa937370f8ce7d40589b1`).
They describe geometric runs, never a frozen list of six-face tile keys.
-/

set_option autoImplicit false
namespace Tile.Section4.Round3.Q6StructuralEvenStation
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.Round3.Q6StructuralState
open Tile.Section4.Round3.Q6StructuralTransition
open Tile.Section4.Round3.Q6StructuralReader
open Tile.Section4.Round3.Q6StructuralStore
open Tile.Section4.Round3.Q6StructuralStationShift
open Tile.Section4.Round3.Q6StructuralNativeReturn (Pt toward)
open Tile.Section4.Round3.Q6StructuralGuide (polyline)
open Tile.Section4.Round3.Q6StructuralTail (markerPiece)
open Tile.Section4.Round3.Q6StructuralStation
open Tile.Section4.Round3.Q6StructuralSpelling

def backwriteIn : String := "c43-r1-Q6SER[backwrite,e,in]"
def backwriteResume : String := "c43-r1-Q6SER[backwrite,e,resume]"
def backwriteEdge (i : Nat) : String := "c43-r1-edge[Q6SER,backwrite,e," ++ toString i ++ "]"

/-- Only the trigger's two private ports differ at this label boundary. -/
def evenSpell : Label → String
  | .backwriteIn => backwriteIn
  | .backwriteResume => backwriteResume
  | l => labelSpell l

def spellTile (t : PhysicalTile 3 Label) : PhysicalTile 3 String :=
  fun d => (t d).map evenSpell

def doublePoints (y : Int) : List Pt :=
  ((List.range 14).map fun k => (2,y,-((k + 1 : Nat) : Int))) ++
  ((List.range 14).map fun k => (3,y,-((14 - k : Nat) : Int)))

theorem double_length (y : Int) : (doublePoints y).length = 28 := by
  simp [doublePoints]

def doublePoint (y : Int) (i : Fin 28) : Pt :=
  (doublePoints y)[i.val]'(by simpa [double_length] using i.isLt)

def doubleTile (s : State) (b : Bool) (i : Fin 28) : PhysicalTile 3 Label :=
  let y := sourceStoreY (step s b).1 + 1
  let q := doublePoint y i
  let prev := if i.val = 0 then (2,y,0) else doublePoint y ⟨i.val - 1, by omega⟩
  let next := if h : i.val + 1 < 28 then doublePoint y ⟨i.val + 1,h⟩ else (3,y,0)
  fun d =>
    if d = toward q prev then
      some (if i.val = 0 then .doubleIn false s b else .doubleEdge false s b ⟨i.val - 1, by omega⟩)
    else if d = toward q next then
      some (if i.val + 1 < 28 then .doubleEdge false s b ⟨i.val, by omega⟩ else .doubleOut false s b)
    else none

def doublePiece (s : State) (b : Bool) : List (Position 3 × PhysicalTile 3 Label) :=
  let y := sourceStoreY (step s b).1 + 1
  (List.finRange 28).map fun i =>
    let q := doublePoint y i
    (pos q.1 q.2.1 q.2.2, doubleTile s b i)

/-- The direct even source undoes the entry-route patch on the initial LU. -/
def reader (s : State) (b : Bool) (r : Q6StructuralReader.Role) : PhysicalTile 3 Label :=
  if s = .head ∧ r = .lu then rawTile false s b r else readerTile false s b r

def native (s : State) (b : Bool) : List (Position 3 × PhysicalTile 3 Label) :=
  (([.lu,.ln,.pb,.bl,.en,.branch,.branchBack,.branchLow] : List Q6StructuralReader.Role).map
    fun r => (readerPos b r, reader s b r)) ++
  (shiftedStorePiece false s b).map (fun (q,t) => (q,nativeStoreTile false s b q t)) ++
  (if hasTail s then doublePiece s b else []) ++
  (shiftedReturnPiece false s b).map (fun (q,t) => (q,nativeReturnTile false s b q t)) ++
  (shiftedLoTail false s b).map (fun (q,t) => (q,nativeLoTile false s b q t))

def corners : List Pt :=
  [(7,1,0),
   (7,1,-15),
   (-98,1,-15),
   (-98,18,-15),
   (-96,18,-15),
   (-96,17,-15),
   (-94,17,-15),
   (-94,17,-14),
   (-64,17,-14),
   (-64,19,-14),
   (-62,19,-14),
   (-62,19,-15),
   (-35,19,-15),
   (-35,17,-15),
   (-32,17,-15),
   (-32,19,-15),
   (-30,19,-15),
   (-30,19,-14),
   (-29,19,-14),
   (-29,19,-15),
   (-3,19,-15),
   (-3,17,-15),
   (0,17,-15),
   (0,19,-15),
   (2,19,-15),
   (2,19,-14),
   (0,19,-14),
   (0,19,-13),
   (-65,19,-13),
   (-65,20,-13),
   (-64,20,-13),
   (-64,20,-15),
   (-64,19,-15),
   (-63,19,-15),
   (-63,20,-15),
   (-33,20,-15),
   (-33,20,-14),
   (-32,20,-14),
   (-32,19,-14),
   (-31,19,-14),
   (-31,20,-14),
   (-31,20,-15),
   (-1,20,-15),
   (-1,20,-14),
   (-3,20,-14),
   (-3,19,-14),
   (-5,19,-14),
   (-5,25,-14),
   (-33,25,-14),
   (-33,26,-14),
   (-35,26,-14),
   (-35,25,-14),
   (-65,25,-14),
   (-65,26,-14),
   (-67,26,-14),
   (-67,25,-14),
   (-96,25,-14),
   (-96,25,-11),
   (-97,25,-11),
   (-97,25,-10),
   (-97,2,-10),
   (8,2,-10),
   (8,1,-10),
   (8,1,-1)]

/-- Expand the pinned path by its 63 geometric runs. -/
def detour : List Pt := (polyline corners).drop 1

def detourTile (i : Fin detour.length) : PhysicalTile 3 String :=
  let q := detour[i.val]
  let prev := if i.val = 0 then (7,1,0) else detour[i.val - 1]'(by omega)
  let input := if i.val = 0 then backwriteIn else backwriteEdge (i.val - 1)
  fun d =>
    if d = toward q prev then some input
    else if h : i.val + 1 < detour.length then
      if d = toward q (detour[i.val + 1]'h) then some (backwriteEdge i.val) else none
    else if d = zp then some backwriteResume else none

def detourPiece : List (Position 3 × PhysicalTile 3 String) :=
  (List.finRange detour.length).map fun i =>
    let q := detour[i.val]
    (pos q.1 q.2.1 q.2.2, detourTile i)

/-- Actual even station order from `q_station`, including its native
initial LU and the repaired even BACKWRITE. -/
def stationPiece (s : State) (b : Bool) : List (Position 3 × PhysicalTile 3 String) :=
  ((native s b ++ (if hasTail s then markerPiece false (step s b).2 else [])).map
    fun (q,t) => (q,spellTile t)) ++
  (if isTrigger s b then detourPiece else []) ++
  ((patchedGuidePiece false s b ++ [(pos 31 1 0, forkTile false s b)]).map
    fun (q,t) => (q,spellTile t))

abbrev StationIndex := Sigma fun sb : State × Bool => Fin (stationPiece sb.1 sb.2).length
opaque stationIndexFintype : Fintype StationIndex := inferInstance

/-- Source-role family of even bit stations. It is one component of Q6E,
not the full Q6E inventory or the stitched even joint stock. -/
def recipe : Q6StructuralIndex.Recipe String where
  RawIndex := StationIndex
  finite := stationIndexFintype
  faces := fun i => ((stationPiece i.1.1 i.1.2)[i.2.val]'i.2.isLt).2

def family : Family String := recipe.family

/-- A receiver retains its semantic station and placement role after the
physical-key quotient. This is the family-local layer only. -/
theorem mem_family_fibre_iff (d : Direction 3) (l : String) (t : PhysicalTile 3 String) :
    t ∈ family.fibre d (some l) ↔
      ∃ i : StationIndex, recipe.faces i = t ∧ t d = some l := by
  rw [Family.mem_fibre]
  change (t ∈ recipe.family.stock ∧ t d = some l) ↔ _
  rw [Q6StructuralIndex.Recipe.family_stock, Q6StructuralIndex.Recipe.mem_stock_iff]
  exact ⟨fun ⟨⟨i,hi⟩,he⟩ => ⟨i,hi,he⟩, fun ⟨i,hi,he⟩ => ⟨⟨i,hi⟩,he⟩⟩

theorem initial_lu_input (b : Bool) :
    spellTile (reader .head b .lu) zm =
      some (labelSpell (.north (.lo false .head 3))) := by
  simp [spellTile, reader, rawTile, evenSpell, zm]

theorem double_source_size (s : State) (b : Bool) : (doublePiece s b).length = 28 := by
  simp [doublePiece]

end Tile.Section4.Round3.Q6StructuralEvenStation
#print axioms Tile.Section4.Round3.Q6StructuralEvenStation.initial_lu_input
#print axioms Tile.Section4.Round3.Q6StructuralEvenStation.double_source_size

#print axioms Tile.Section4.Round3.Q6StructuralEvenStation.mem_family_fibre_iff
