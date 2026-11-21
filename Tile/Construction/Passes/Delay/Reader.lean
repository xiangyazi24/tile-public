/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.Core

@[expose] public section


/-!
The eight physical reader roles of a DELAY station.  The unchanged R1
reader geometry comes from `c3_row_repair.reader`; `north.pitch17_path`
moves destination-side cells, so these initial eight positions retain the
source coordinates.  This module states only the reader part of the native
station generator.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Reader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core

set_option backward.isDefEq.respectTransparency false in
inductive Role where
  | lu | ln | pb | bl | en | branch | branchBack | branchLow
  deriving DecidableEq, Fintype

def branchY (b : Bool) : Int := if b then 2 else 0

def readerPos (b : Bool) : Role → Position 3
  | .lu => pos (-1) 1 1
  | .ln => pos 0 1 1
  | .pb => pos 1 1 1
  | .bl => pos 1 1 0
  | .en => pos 2 1 0
  | .branch => pos 2 (branchY b) 0
  | .branchBack => pos 1 (branchY b) 0
  | .branchLow => pos 1 (if b then 3 else -1) 0

def readerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    Role → PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label
  | .lu => fun e =>
      if e = zm then some (.north μ (.lo p s 3))
      else if e = xp then some (.north μ (.ln p s 0)) else none
  | .ln => fun e =>
      if e = xm then some (.north μ (.ln p s 0))
      else if e = xp then some (.north μ (.ln p s 1)) else none
  | .pb => fun e =>
      if e = xm then some (.north μ (.ln p s 1))
      else if e = zm then some (.north μ (.bi p s)) else none
  | .bl => fun e =>
      if e = zp then some (.north μ (.bi p s))
      else if e = xp then some (.north μ (.cp p s)) else none
  | .en => fun e =>
      if e = xm then some (.north μ (.cp p s))
      else if e = ym then some (.north μ (.branch p s false))
      else if e = yp then some (.north μ (.branch p s true)) else none
  | .branch => fun e =>
      if e = (if b then ym else yp) then some (.north μ (.branch p s b))
      else if e = xm then some (.north μ (.q p s b)) else none
  | .branchBack => fun e =>
      if e = xp then some (.north μ (.q p s b))
      else if e = (if b then yp else ym) then some (.north μ (.d p s b)) else none
  | .branchLow => fun e =>
      if e = (if b then ym else yp) then some (.north μ (.d p s b))
      else if e = xm then some (.north μ (.sa p s b)) else none

def readerPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] : List Role).map
    fun role => (readerPos b role, readerTile μ p s b role)

end Tile.Construction.Passes.Delay.Reader
