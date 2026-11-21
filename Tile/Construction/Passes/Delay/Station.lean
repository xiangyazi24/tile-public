/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.Return
public import Tile.Construction.Passes.Delay.Guide

@[expose] public section


/-!
The source DELAY native station: reader, north17 store and return bridges,
successor LO3-to-guide, 63 guide tiles, and decision fork. Unlike FAN, DELAY
does not replace the store-to-return contact with a station excursion; its
deposit excursion belongs to the keyed reset route after the fork.

`stationFamily` is an image of actual driver state/read-bit control and a
position in the generated path. Duplicate physical tiles collapse in the
family stock; no generated row number is part of the index or a glue.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.Reader
open Tile.Construction.Passes.Delay.Store
open Tile.Construction.Passes.Delay.Return
open Tile.Construction.Passes.Delay.Guide

def northShift (y : Int) (q : Position 3) : Position 3 :=
  pos (q 0) (q 1 + if y ≤ q 1 then 1 else 0) (q 2)

def storeBridge (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let tr := transitionOf p s b
  let y := sourceStoreY (delta s b).1
  (pos (storeX p) y 2,
   tile2 ym (.north μ (.bridge tr 0 false)) yp (.north μ (.bridge tr 0 true)))

def changedStoreTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let tr := transitionOf p s b
  let y := sourceStoreY (delta s b).1
  fun e =>
    if q = pos (storeX p) (y - 1) 2 ∧ e = yp then
      some (.north μ (.bridge tr 0 false))
    else if q = pos (storeX p) y 2 ∧ e = ym then
      some (.north μ (.bridge tr 0 true))
    else t e

def nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  let y := sourceStoreY (delta s b).1
  (rawStorePiece μ p s b).flatMap fun (q, t) =>
    let translated := (northShift y q, changedStoreTile μ p s b q t)
    if q = pos (storeX p) y 2 then [storeBridge μ p s b, translated]
    else [translated]

def returnBridge (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let tr := transitionOf p s b
  let y := sourceStoreY (delta s b).1
  let x : Int := if p == .odd then 5 else 3
  (pos x y 3,
   tile2 yp (.north μ (.bridge tr 1 false)) ym (.north μ (.bridge tr 1 true)))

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

def changedReturnTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let w := (delta s b).1
  let tr := transitionOf p s b
  let original := returnTile μ p s b i
  fun e =>
    if crossesDown p w i ∧ e = ym then
      some (.north μ (.bridge tr 1 false))
    else if crossesIn p w i ∧ e = yp then
      some (.north μ (.bridge tr 1 true))
    else original e

def nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  let w := (delta s b).1
  let y := sourceStoreY w
  (List.finRange (returnPoints p w).length).flatMap fun i =>
    let q := returnPoint p w i
    let translated :=
      (northShift y (pos q.1 q.2.1 q.2.2), changedReturnTile μ p s b i)
    if crossesDown p w i then [translated, returnBridge μ p s b]
    else [translated]

def changedLoTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label := fun e =>
  if q = pos 7 1 0 ∧ e = zp then none
  else if q = pos 7 1 0 ∧ e = xp then
    some (.guide μ p (delta s b).2 .entrance)
  else t e

def nativeReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  nativeReturnPath μ p s b ++
    ((if p == .odd then oddLoTail μ p s b else evenLoTail μ p s b).map
      fun (q, t) => (q, changedLoTile μ p s b q t))

def nativeStationPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  readerPiece μ p s b ++ nativeStorePiece μ p s b ++
    nativeReturnPiece μ p s b

def forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let q := (delta s b).2
  fun e =>
    if e = xm then some (.guide μ p q .fork)
    else if e = zp then some (.north μ (.lo p q 3))
    else if e = yp then some (.resetStart μ p (resetToken q))
    else none

def stationPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  nativeStationPiece μ p s b ++ guidePiece μ p (delta s b).2 ++
    [(pos 31 1 0, forkTile μ p s b)]

abbrev StationParam := Mode × Parity × DState × Bool

abbrev StationIndex :=
  Sigma fun x : StationParam =>
    Fin (stationPiece x.1 x.2.1 x.2.2.1 x.2.2.2).length

def stationTile (i : StationIndex) : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  ((stationPiece i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2)[i.2.val]'i.2.isLt).2

opaque stationIndexFintype : Fintype StationIndex := inferInstance

def stationFamily : Tile.Construction.Family.Family Tile.Construction.Passes.Delay.Core.Label where
  Index := StationIndex
  fintype := stationIndexFintype
  gen := stationTile

theorem lo3_guide_bond (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (lo3 : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    changedLoTile μ p s b (pos 7 1 0) lo3 xp =
      some (.guide μ p (delta s b).2 .entrance) := by
  rfl

theorem fork_guide_bond (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    forkTile μ p s b xm = some (.guide μ p (delta s b).2 .fork) := by
  rfl

theorem fork_next_launch (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    forkTile μ p s b zp =
      readerTile μ p (delta s b).2 false .lu zm := by
  simp [forkTile, readerTile, zp, zm, xm]

/-- Family stock membership is a source path member, with duplicate
physical types identified by the image construction. -/
theorem mem_stationFamily_stock_iff
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    t ∈ stationFamily.stock ↔
      ∃ (μ : Mode) (p : Parity) (s : DState) (b : Bool) (q : Position 3),
        (q, t) ∈ stationPiece μ p s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨μ, p, s, b⟩, i⟩, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change ((stationPiece μ p s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨μ, p, s, b, ((stationPiece μ p s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece μ p s b)[i.val]'i.isLt ∈ stationPiece μ p s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece μ p s b)[i.val]'i.isLt =
        (((stationPiece μ p s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨μ, p, s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Tile.Construction.Family.Family.mem_stock.mpr
    refine ⟨⟨(μ, p, s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece μ p s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

end Tile.Construction.Passes.Delay.Station

#check Tile.Construction.Passes.Delay.Station.mem_stationFamily_stock_iff
#print axioms Tile.Construction.Passes.Delay.Station.mem_stationFamily_stock_iff
