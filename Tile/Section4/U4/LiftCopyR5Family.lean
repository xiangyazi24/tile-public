/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.LiftLft1R5Shear
public import Tile.Section4.U4.TravelTrvR5Route

@[expose] public section


/-!
# R5 LFT.2/3 copy passes

The generic LIFT passes use the same `native_and_guide`, keyed R1 return,
and +7 shear geometry as LIFT_1. Their one-state drivers copy every bit.
We instantiate that shared geometry at LFT1's absorbing identity state,
replace its private state and key spellings by the source LFT.j spellings,
then apply the source `mode_tile` suffix before one whole-pass shear. The
last route `zp` is restored to the receiver's launch after suffixing.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.LiftCopyR5Family

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.LiftLft1R5Control
open Tile.Section4.U4.LiftLft1R5Spelling
open Tile.Section4.U4.LiftLft1R5Shear

abbrev Pass := Fin 2
abbrev Mode := Bool

def passNumber (j : Pass) : Nat := j.val + 2
def passName (j : Pass) : String := "LFT." ++ toString (passNumber j)
def passKey (j : Pass) : String := "LFT" ++ toString (passNumber j)
def modeName (mu : Mode) : String := if mu then "T" else "D"
def modeSpell (mu : Mode) (s : String) : String := s ++ "~" ++ modeName mu

/-- LFT1.END.LFT1D is an identity Mealy state on both input bits. Using it
as a geometry template keeps all bit-dependent station branches exact. -/
def identityState : State := ⟨0, by decide⟩

@[simp] theorem identity_written (b : Bool) :
    written identityState b = b := by cases b <;> decide

@[simp] theorem identity_step (b : Bool) :
    step identityState b = identityState := by cases b <;> decide

/-- Replace only the source driver's private state and key tokens. This
does not select a tile by ordinal or inspect the frozen stock. -/
def copyBaseSpell (j : Pass) (s : String) : String :=
  (s.replace "LFT1.END.LFT1D" (passName j)).replace "LFT1D" (passKey j)

def copySpell (j : Pass) (mu : Mode) (s : String) : String :=
  modeSpell mu (copyBaseSpell j s)

def copyTile (j : Pass) (mu : Mode) (t : PhysicalTile 3 String) :
    PhysicalTile 3 String :=
  fun d => (t d).map (copySpell j mu)

def copyStationPiece (p : Parity) (j : Pass) (mu : Mode) (b : Bool) : List Move :=
  (Tile.Section4.U4.LiftLft1R5Station.stationPiece p identityState b).map
    fun (q, t) => (q, copyTile j mu t)

/-- Source `launch_for("lft",...)` after LFT.2; LFT.3 launches TRAVEL
in the same D/T mode at opposite parity. -/
def nextLaunch (p : Parity) (j : Pass) (mu : Mode) : String :=
  if j.val = 0 then
    modeSpell mu <|
      "c43-r1-north[north17[base,lo[" ++ paritySpell p.flip ++ "," ++
      paritySpell p.flip ++ ":kLFT.3,3]]]"
  else
    Tile.Section4.U4.TravelTrvR5Route.trvLaunch p.flip
      (if mu then .T else .D)

def setLastLaunch : List Move → String → List Move
  | [], _ => []
  | [m], launch => [(m.1, setFace m.2 zp (some launch))]
  | m :: rest, launch => m :: setLastLaunch rest launch

/-- Source operation order: key, reset-start override, mode suffix, then
restore the last `zp` to the receiver-owned launch label. -/
def copyRoutePiece (p : Parity) (j : Pass) (mu : Mode) (n0 : Fin 5) : List Move :=
  let moded := (Tile.Section4.U4.LiftLft1R5Route.routePiece p .D n0).map
    fun (q, t) => (q, copyTile j mu t)
  setLastLaunch moded (nextLaunch p j mu)

def shearedStationPiece (p : Parity) (j : Pass) (mu : Mode) (b : Bool) : List Move :=
  shearMoves (copyStationPiece p j mu b)

def shearedRoutePiece (p : Parity) (j : Pass) (mu : Mode) (n0 : Fin 5) : List Move :=
  shearMoves (copyRoutePiece p j mu n0)

/-- One ordered generic copy pass, with the source applying shear after
concatenating its station sequence and keyed route. -/
def orderedPass (p : Parity) (j : Pass) (mu : Mode)
    (bits : List Bool) : List Move :=
  let stations := (bits.zipIdx).flatMap fun (b, i) =>
    (copyStationPiece p j mu b).map fun (q, t) =>
      (pos (q 0 + 32 * (i : Int)) (q 1) (q 2), t)
  let n : Nat := bits.length
  let route := (Tile.Section4.U4.LiftLft1R5Route.routePieceN p .D n).map
    fun (q, t) => (q, copyTile j mu t)
  stations ++ setLastLaunch route (nextLaunch p j mu)

def shearedPass (p : Parity) (j : Pass) (mu : Mode)
    (bits : List Bool) : List Move :=
  shearMoves (orderedPass p j mu bits)

abbrev StationIndex :=
  Sigma fun q : Parity × Pass × Mode × Bool =>
    Fin (shearedStationPiece q.1 q.2.1 q.2.2.1 q.2.2.2).length

opaque stationIndexFintype : Fintype StationIndex := inferInstance

def stationFamily : Family String where
  Index := StationIndex
  fintype := stationIndexFintype
  gen i := ((shearedStationPiece i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2)[i.2.val]'i.2.isLt).2

abbrev RouteIndex :=
  Sigma fun q : Parity × Pass × Mode × Fin 5 =>
    Fin (shearedRoutePiece q.1 q.2.1 q.2.2.1 q.2.2.2).length

opaque routeIndexFintype : Fintype RouteIndex := inferInstance

def routeFamily : Family String where
  Index := RouteIndex
  fintype := routeIndexFintype
  gen i := ((shearedRoutePiece i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2).getD
    i.2.val (pos 0 0 0, fun _ => none)).2

/-- The R4 source stock enumerates one leading `1`, then at most two free
bits, padding the rest by zero.  The duplicate Boolean parameters at short
lengths are harmless: `Family` takes the image of the resulting tiles. -/
def sourceBits (n : Fin 5) (u v : Bool) : List Bool :=
  match n.val with
  | 0 => [true]
  | 1 => [true, u]
  | 2 => [true, u, v]
  | 3 => [true, u, v, false]
  | _ => [true, u, v, false, false]

abbrev WordIndex :=
  Sigma fun q : Parity × Pass × Mode × Fin 5 × Bool × Bool =>
    Fin (shearedPass q.1 q.2.1 q.2.2.1
      (sourceBits q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)).length

opaque wordIndexFintype : Fintype WordIndex := inferInstance

def copyFamily : Family String where
  Index := WordIndex
  fintype := wordIndexFintype
  gen i := ((shearedPass i.1.1 i.1.2.1 i.1.2.2.1
    (sourceBits i.1.2.2.2.1 i.1.2.2.2.2.1 i.1.2.2.2.2.2)).getD
      i.2.val (pos 0 0 0, fun _ => none)).2

def lftFamily : Family String :=
  Family.union lift1Family copyFamily

#print axioms identity_written
#print axioms identity_step

end Tile.Section4.U4.LiftCopyR5Family
