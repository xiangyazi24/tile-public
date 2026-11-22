/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.FrameZero.Lo3Core
public import Tile.Construction.Prefix.EvenStation

@[expose] public section


/-!
Source-primary Q6E. The source union has the direct-even station, the retained
seal path, and the two repaired PROBE components. The fifteen old cap roles
belong to the separate Q6ESTITCH splice; the old head exit belongs to the
seven deleted keys. The source constructors are `inventory` and
`even_frame_namespace` in `q6ser_direct_even_stock.py`, with the splice in
`gen_round5_q6ser_even_lean.py:165-172` and the removals in
`the transport plan`. This module does not read a numeric stock or codebook.
-/
set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
namespace Tile.Construction.Prefix.Lo3PrefixEven
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Spelling

/-- Even seal namespace, preserving the two external source seams. -/
def sealSpell : Tile.Construction.Prefix.SealLN.Port → String
  | .edge p i => "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
      Tile.Construction.Prefix.SealLN.phaseName p ++ "," ++ toString i ++ "]]"
  | .forkIn => "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[fork-in]]"
  | .continuePort => "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[continue]]"
  | .stopPort => "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[stop]]"
  | .originalReset => Tile.Construction.Prefix.Stitch.resetEntry
  | .directReturn => Tile.Construction.Prefix.Stitch.returnExit
  | .launch => Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.lo true .head 3))

/-- Retained source seal roles: cap suffix, west path, head prefix and fork.
The replaced cap entry at14 is owned by Q6ESTITCH, so this suffix starts at15. -/
inductive SealRole where
  | cap (i : Fin ((Tile.Construction.Prefix.SealLN.points .cap).length - 15))
  | west (i : Fin (Tile.Construction.Prefix.SealLN.points .west).length)
  | head (i : Fin ((Tile.Construction.Prefix.SealLN.points .head).length - 1))
  | fork
  deriving DecidableEq, Fintype

/-- The unmodified source serial constructor at each retained role. -/
def sealTypedFaces : SealRole → PhysicalTile 3 Tile.Construction.Prefix.SealLN.Port
  | .cap i => Tile.Construction.Prefix.SealLN.serialTile .cap
      ⟨i.val + 15, by have := i.isLt; omega⟩
  | .west i => Tile.Construction.Prefix.SealLN.serialTile .west i
  | .head i => Tile.Construction.Prefix.SealLN.serialTile .head
      ⟨i.val, by have := i.isLt; omega⟩
  | .fork => Tile.Construction.Prefix.SealLN.forkTile

/-- Physical rendering of the retained seal source grammar. -/
def sealFamily : Tile.Construction.Family.Family String where
  Index := SealRole
  gen := fun r d => (sealTypedFaces r d).map sealSpell

/-- Complete source-role union before framing. Shared PROBE roles retain their
side-zero fork repair and exclude the obsolete terminal bridge. -/
def sourceBase : Tile.Construction.Family.Family String :=
  Tile.Construction.Prefix.EvenStation.family.union (sealFamily.union
    (Tile.Construction.FrameZero.Probe.stationFamily.union
        Tile.Construction.FrameZero.Probe.resetFamily))

/-- Source-primary Q6E under the ordinary frame action. -/
def sourceFamily (j : Fin 4) : Tile.Construction.Family.Family String :=
    Tile.Construction.Frames.Frozen.family j sourceBase

open Tile.Construction.Prefix.Transition Tile.Construction.Prefix.Store
open Tile.Construction.Prefix.NativeReturn
open Tile.Construction.Prefix.StationShift Tile.Construction.Prefix.Station
open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

end Tile.Construction.Prefix.Lo3PrefixEven
