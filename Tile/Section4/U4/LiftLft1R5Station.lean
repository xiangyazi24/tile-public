/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.LiftLft1R5Return
public import Tile.Section4.U4.LiftLft1R5Guide

@[expose] public section


/-!
The unsheared source-occurrence image of every R5 LIFT_1 station: reader,
north17 store/return bridges, successor LO tail, fixed guide, and fork.
The R5 LIFT_1 source uses this station geometry before the whole station and
keyed-route sequence receives its +7 shear.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.LiftLft1R5Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.LiftLft1R5Control
open Tile.Section4.U4.LiftLft1R5Spelling
open Tile.Section4.U4.LiftLft1R5Reader
open Tile.Section4.U4.LiftLft1R5Store
open Tile.Section4.U4.LiftLft1R5Return
open Tile.Section4.U4.LiftLft1R5Guide

def northShift (y : Int) (q : Position 3) : Position 3 :=
  pos (q 0) (q 1 + if y ≤ q 1 then 1 else 0) (q 2)

def storeBridge (p : Parity) (s : State) (b : Bool) :
    Position 3 × PhysicalTile 3 String :=
  let tr := transitionOf p s b
  let y := sourceStoreY (written s b)
  (pos (storeX p) y 2,
   tile2 ym (northPortSpell (.bridge tr 0 false))
     yp (northPortSpell (.bridge tr 0 true)))

def changedStoreTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  let tr := transitionOf p s b
  let y := sourceStoreY (written s b)
  fun e =>
    if q = pos (storeX p) (y - 1) 2 ∧ e = yp then
      some (northPortSpell (.bridge tr 0 false))
    else if q = pos (storeX p) y 2 ∧ e = ym then
      some (northPortSpell (.bridge tr 0 true))
    else t e

def nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  let y := sourceStoreY (written s b)
  (rawStorePiece p s b).flatMap fun (q, t) =>
    let translated := (northShift y q, changedStoreTile p s b q t)
    if q = pos (storeX p) y 2 then [storeBridge p s b, translated]
    else [translated]

def returnBridge (p : Parity) (s : State) (b : Bool) :
    Position 3 × PhysicalTile 3 String :=
  let tr := transitionOf p s b
  let y := sourceStoreY (written s b)
  let x : Int := if p = .odd then 5 else 3
  (pos x y 3,
   tile2 yp (northPortSpell (.bridge tr 1 false))
     ym (northPortSpell (.bridge tr 1 true)))

def crossesDown (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Bool :=
  let here := returnPoint p w i
  let next := successor p w i
  decide (here.2.1 = sourceStoreY w ∧ next.2.1 = sourceStoreY w - 1)

def crossesIn (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Bool :=
  let here := returnPoint p w i
  let prev := predecessor p w i
  decide (here.2.1 = sourceStoreY w - 1 ∧ prev.2.1 = sourceStoreY w)

def changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) : PhysicalTile 3 String :=
  let w := written s b
  let tr := transitionOf p s b
  let original := returnTile p s b i
  fun e =>
    if crossesDown p w i ∧ e = ym then
      some (northPortSpell (.bridge tr 1 false))
    else if crossesIn p w i ∧ e = yp then
      some (northPortSpell (.bridge tr 1 true))
    else original e

def nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  let w := written s b
  let y := sourceStoreY w
  (List.finRange (returnPoints p w).length).flatMap fun i =>
    let q := returnPoint p w i
    let translated :=
      (northShift y (pos q.1 q.2.1 q.2.2), changedReturnTile p s b i)
    if crossesDown p w i then [translated, returnBridge p s b]
    else [translated]

def changedLoTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) : PhysicalTile 3 String := fun e =>
  if q = pos 7 1 0 ∧ e = zp then none
  else if q = pos 7 1 0 ∧ e = xp then
    some (guidePortSpell p (step s b) .entrance)
  else t e

def nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  nativeReturnPath p s b ++
    ((if p = .odd then oddLoTail p s b else evenLoTail p s b).map
      fun (q, t) => (q, changedLoTile p s b q t))

def nativeStationPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  readerPiece p s b ++ nativeStorePiece p s b ++ nativeReturnPiece p s b

def forkTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 String :=
  let q := step s b
  fun e =>
    if e = xm then some (guidePortSpell p q .fork)
    else if e = zp then some (northPortSpell (.lo p q 3))
    else if e = yp then some (resetStartSpell p q)
    else none

def stationPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  nativeStationPiece p s b ++ guidePiece p (step s b) ++
    [(pos 31 1 0, forkTile p s b)]

abbrev StationParam := Parity × State × Bool

abbrev StationIndex :=
  Sigma fun x : StationParam => Fin (stationPiece x.1 x.2.1 x.2.2).length

def stationTile (i : StationIndex) : PhysicalTile 3 String :=
  ((stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt).2

opaque stationIndexFintype : Fintype StationIndex := inferInstance

def stationFamily : Family String where
  Index := StationIndex
  fintype := stationIndexFintype
  gen := stationTile

theorem lo3_guide_bond (p : Parity) (s : State) (b : Bool)
    (lo3 : PhysicalTile 3 String) :
    changedLoTile p s b (pos 7 1 0) lo3 xp =
      some (guidePortSpell p (step s b) .entrance) := by
  rfl

theorem fork_guide_bond (p : Parity) (s : State) (b : Bool) :
    forkTile p s b xm = some (guidePortSpell p (step s b) .fork) := by
  rfl

theorem fork_next_launch (p : Parity) (s : State) (b : Bool) :
    forkTile p s b zp = readerTile p (step s b) false .lu zm := by
  simp [forkTile, readerTile, zp, zm, xm]

theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ stationFamily.stock ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3),
        (q, t) ∈ stationPiece p s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨p, s, b⟩, i⟩, hi⟩ := Family.mem_stock.mp ht
    change ((stationPiece p s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨p, s, b, ((stationPiece p s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece p s b)[i.val]'i.isLt ∈ stationPiece p s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece p s b)[i.val]'i.isLt =
        (((stationPiece p s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨p, s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Family.mem_stock.mpr
    refine ⟨⟨(p, s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece p s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

#print axioms lo3_guide_bond
#print axioms fork_next_launch
#print axioms mem_stationFamily_stock_iff

end Tile.Section4.U4.LiftLft1R5Station
