/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.ReleaseTailFork

@[expose] public section


/-! The station pass supplies both physical blockers for the release cut.
Vacancy of later release cells is an explicit source condition: PassCut alone
only states vacancy of the first tail cell. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseCut

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.Driver
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.ReleaseTailPrefix
open Tile.Construction.Passes.Fan.ReleaseHandoff
open Tile.Construction.Passes.Fan.ReleaseTailFork
open Tile.Construction.Passes.Fan.ReleaseForkBranch
open Tile.Construction.Passes.Fan.ReleaseGuideBlocker
open Tile.Construction.Passes.Driver

def releasePrefix (p : Parity) : List (Position 3 × PhysicalTile 3 Label) :=
  tailPiece p 31 ++
    [(pos 31 8 5,tailForkTile p),
     (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex))]

/-- A strengthened release cut records the later-cell vacancy missing from
the generic station PassCut and the source schedule separation needed to
transport it through the already forced station pass. -/
structure InitialReleaseVacancy (S : System 3 Label)
    (p : Parity) (s : State) (b : Bool) (w : List Bool)
    (st : S.State) : Prop where
  vacant : ∀ move ∈ releasePrefix p,
    Configuration.Vacant st.1 move.1
  separate : ∀ move ∈ releasePrefix p,
    ∀ placed ∈ (fanDriver p).passSchedule S s (b :: w),
      move.1 ≠ placed.position

end Tile.Construction.Passes.Fan.ReleaseCut
