/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.Inventory
public import Tile.Checker.TreeStock

@[expose] public section


/-!
# Diagnostic DRP-launch SEED family

This is the `fixed_seed_family` of `design-round3/MISC/seedgen.py`, with the
complete launch alphabet used by the diagnostic v6 `select_elbow_union.py`.
It is not the later TDN branch-head seed template stock.  The raw generator has
192 tree nodes, 400 roots, and 63 centres.  Normalization identifies the
80 unsuffixed roots with their `@S` copies, leaving 320 distinct roots;
the other three suffixes map to frame labels.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.Seed

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)

abbrev Label := String

/-- Direction order of the Python generator: `xm xp ym yp zm zp`. -/
def direction (k : Fin 6) : Direction 3 :=
  match k.val with
  | 0 => xm | 1 => xp | 2 => ym | 3 => yp | 4 => zm | _ => zp

def oppositeCode (k : Nat) : Nat := if k % 2 = 0 then k + 1 else k - 1

def directionName (k : Nat) : String :=
  match k with
  | 0 => "xm" | 1 => "xp" | 2 => "ym" | 3 => "yp" | 4 => "zm" | _ => "zp"

def bond (k : Nat) : GluePort Label := some ("SEED:" ++ directionName k)

def launch : String := "c43-r1-DRP:north[north17[base,lo[e,e:kDRP.c,3]]]"

/-- Five raw launch spellings, including both the plain and redundant `@S`. -/
def rawLaunch (k : Fin 5) : String :=
  launch ++ (match k.val with
    | 0 => "" | 1 => "@S" | 2 => "@E" | 3 => "@N" | _ => "@W")

/-- The six face entries of a tile, in the generator's direction order. -/
def tile (f : Fin 6 → GluePort Label) : PhysicalTile 3 Label := fun q =>
  if h : q = xm then f ⟨0, by decide⟩ else
  if h : q = xp then f ⟨1, by decide⟩ else
  if h : q = ym then f ⟨2, by decide⟩ else
  if h : q = yp then f ⟨3, by decide⟩ else
  if h : q = zm then f ⟨4, by decide⟩ else f ⟨5, by decide⟩

/-- A generic tree node: one parent and any subset of its other five sides. -/
def node (parent : Fin 6) (mask : Fin 32) : PhysicalTile 3 Label :=
  tile fun side =>
    if side = parent then bond (oppositeCode parent.val)
    else if Nat.testBit mask.val (if side.val < parent.val then side.val else side.val - 1)
      then bond side.val else none

/-- A root: non-up parent, launch on `zp`, and a subset of the other four sides. -/
def root (parent : Fin 5) (mask : Fin 16) (tag : Fin 5) : PhysicalTile 3 Label :=
  tile fun side =>
    if side.val = 5 then some (rawLaunch tag)
    else if side.val = parent.val then bond (oppositeCode parent.val)
    else if Nat.testBit mask.val (if side.val < parent.val then side.val else side.val - 1)
      then bond side.val else none

/-- A centre has any nonempty subset of the six seed bonds. -/
def centre (mask : Fin 63) : PhysicalTile 3 Label :=
  tile fun side => if Nat.testBit (mask.val + 1) side.val then bond side.val else none

/-- The 655 raw indices of `fixed_seed_family(LAUNCHES)`. -/
def rawFamily : Family Label where
  Index := (Fin 6 × Fin 32) ⊕ (Fin 5 × Fin 16 × Fin 5) ⊕ Fin 63
  gen
    | .inl (p, m) => node p m
    | .inr (.inl (p, m, t)) => root p m t
    | .inr (.inr m) => centre m

/-- Source normalization of the whole SEED_ROOT launch alphabet.  Other
seed-private labels are fixed. -/
def normalize (s : String) : String :=
  if s = launch ++ "@S" then launch else
  if s = launch ++ "@E" then launch ++ "@F3" else
  if s = launch ++ "@N" then launch ++ "@F2" else
  if s = launch ++ "@W" then launch ++ "@F1" else s

/-- Diagnostic DRP-launch SEED stock as a label map on the source family. -/
@[irreducible] def seedFamily : Family Label :=
  rawFamily.map (Tile.ATAM.GlueLift.liftTile normalize)

/-- The diagnostic family is the normalized image of the original raw family. -/
theorem seedFamily_eq :
    seedFamily = rawFamily.map (Tile.ATAM.GlueLift.liftTile normalize) := by
  unfold seedFamily
  rfl

end Tile.Construction.Family.Seed
