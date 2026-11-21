/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.Seed

@[expose] public section


/-!
The SEED family extends the diagnostic DRP stock with the two frozen v7g
TDN12 roots and the two source-derived odd-frame roots.  The root constructor
follows `design-round3/MISC/seedgen.py:47-70`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.SeedFrozenRoots

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Construction.Family.Seed

abbrev Label := String

def tdnLaunch : String :=
  "c43-r1-north[north17[base,lo[e,e:kTDN.12,3]]]"

/-- A source root with an arbitrary launch label.  The four selectable
non-parent, non-up faces use the same bit order as `Tile.Construction.Family.Seed.root`. -/
def rootAtLaunch (parent : Fin 5) (mask : Fin 16) (launch : String) :
    PhysicalTile 3 Label :=
  tile fun side =>
    if side.val = 5 then some launch
    else if side.val = parent.val then bond (oppositeCode parent.val)
    else if Nat.testBit mask.val (if side.val < parent.val then side.val else side.val - 1)
      then bond side.val else none

/-- The two extra keys in `U4-R5-v7g/manifest.json`, in its six-face order. -/
def tdnRoot (i : Fin 2) : PhysicalTile 3 Label :=
  if i.val = 0 then
    rootAtLaunch ⟨0, by decide⟩ ⟨8, by decide⟩ tdnLaunch
  else
    rootAtLaunch ⟨1, by decide⟩ ⟨8, by decide⟩ (tdnLaunch ++ "@F2")

/-- Source-derived odd roots (seed odd-branch repair, option a1): branch 1 (parent ym)
serves side `sideIdx 1 = 3` and launches `@F3`; branch 3 (parent yp) serves side 1 and
launches `@F1`. -/
def oddRoot (i : Fin 2) : PhysicalTile 3 Label :=
  if i.val = 0 then
    rootAtLaunch ⟨2, by decide⟩ ⟨8, by decide⟩ (tdnLaunch ++ "@F3")
  else
    rootAtLaunch ⟨3, by decide⟩ ⟨8, by decide⟩ (tdnLaunch ++ "@F1")

def tdnRoots : Family Label :=
  Tile.Construction.Family.Family.ofList [tdnRoot ⟨0, by decide⟩, tdnRoot ⟨1, by decide⟩,
    oddRoot ⟨0, by decide⟩, oddRoot ⟨1, by decide⟩]

/-- The committed DRP seed stock plus all four source-native TDN12 roots. -/
def seedFamily : Family Label := Tile.Construction.Family.Seed.seedFamily.union tdnRoots

end Tile.Construction.Family.SeedFrozenRoots
