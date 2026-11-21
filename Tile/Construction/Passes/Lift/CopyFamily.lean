/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.Lft1Shear
public import Tile.Construction.Travel.TrvRoute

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

namespace Tile.Construction.Passes.Lift.CopyFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lft1Control
open Tile.Construction.Passes.Lift.Lft1Spelling
open Tile.Construction.Passes.Lift.Lft1Shear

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
  (Tile.Construction.Passes.Lift.Lft1Station.stationPiece p identityState b).map
    fun (q, t) => (q, copyTile j mu t)

/-- Source `launch_for("lft",...)` after LFT.2; LFT.3 launches TRAVEL
in the same D/T mode at opposite parity. -/
def nextLaunch (p : Parity) (j : Pass) (mu : Mode) : String :=
  if j.val = 0 then
    modeSpell mu <|
      "c43-r1-north[north17[base,lo[" ++ paritySpell p.flip ++ "," ++
      paritySpell p.flip ++ ":kLFT.3,3]]]"
  else
    Tile.Construction.Travel.TrvRoute.trvLaunch p.flip
      (if mu then .T else .D)

def setLastLaunch : List Move → String → List Move
  | [], _ => []
  | [m], launch => [(m.1, setFace m.2 zp (some launch))]
  | m :: rest, launch => m :: setLastLaunch rest launch

def shearedStationPiece (p : Parity) (j : Pass) (mu : Mode) (b : Bool) : List Move :=
  shearMoves (copyStationPiece p j mu b)

/-- One ordered generic copy pass, with the source applying shear after
concatenating its station sequence and keyed route. -/
def orderedPass (p : Parity) (j : Pass) (mu : Mode)
    (bits : List Bool) : List Move :=
  let stations := (bits.zipIdx).flatMap fun (b, i) =>
    (copyStationPiece p j mu b).map fun (q, t) =>
      (pos (q 0 + 32 * (i : Int)) (q 1) (q 2), t)
  let n : Nat := bits.length
  let route := (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p .D n).map
    fun (q, t) => (q, copyTile j mu t)
  stations ++ setLastLaunch route (nextLaunch p j mu)

def shearedPass (p : Parity) (j : Pass) (mu : Mode)
    (bits : List Bool) : List Move :=
  shearMoves (orderedPass p j mu bits)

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

def copyFamily : Tile.Construction.Family.Family String where
  Index := WordIndex
  fintype := wordIndexFintype
  gen i := ((shearedPass i.1.1 i.1.2.1 i.1.2.2.1
    (sourceBits i.1.2.2.2.1 i.1.2.2.2.2.1 i.1.2.2.2.2.2)).getD
      i.2.val (pos 0 0 0, fun _ => none)).2

def lftFamily : Tile.Construction.Family.Family String :=
  Tile.Construction.Family.Family.union lift1Family copyFamily

#print axioms identity_written
#print axioms identity_step

end Tile.Construction.Passes.Lift.CopyFamily
