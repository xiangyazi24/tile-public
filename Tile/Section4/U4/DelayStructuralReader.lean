/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralCore

@[expose] public section


/-!
The eight physical reader roles of a DELAY station.  The unchanged R1
reader geometry comes from `c3_row_repair.reader`; `north.pitch17_path`
moves destination-side cells, so these initial eight positions retain the
source coordinates.  This module states only the reader part of the native
station generator.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore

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
    Role → PhysicalTile 3 DelayStructuralCore.Label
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

def readerFamily (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    Family DelayStructuralCore.Label where
  Index := Role
  gen := readerTile μ p s b

def readerPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 DelayStructuralCore.Label) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] : List Role).map
    fun role => (readerPos b role, readerTile μ p s b role)

theorem lu_to_ln (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    readerTile μ p s b .lu xp = readerTile μ p s b .ln xm := by
  simp [readerTile, xp, xm, zm]

theorem en_to_branch (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    readerTile μ p s b .en (if b then yp else ym) =
      readerTile μ p s b .branch (if b then ym else yp) := by
  cases b <;> simp [readerTile, xp, xm, ym, yp]

theorem branch_to_back (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    readerTile μ p s b .branch xm = readerTile μ p s b .branchBack xp := by
  cases b <;> simp [readerTile, xp, xm, ym, yp]

theorem reader_exit (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    readerTile μ p s b .branchLow xm = some (.north μ (.sa p s b)) := by
  cases b <;> simp [readerTile, xp, xm, ym, yp]

/-- The station's input launch port has one reader receiver. This is only
the eight-role reader family; the whole DELAY stock exclusion is separate. -/
theorem reader_launch_fibre (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (readerFamily μ p s b).fibre zm (some (.north μ (.lo p s 3))) =
      {readerTile μ p s b .lu} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht, hface⟩
    obtain ⟨role, htile⟩ := Family.mem_stock.mp ht
    change readerTile μ p s b role = t at htile
    rw [← htile] at hface ⊢
    cases b <;> cases role <;>
      simp [readerTile, zm, xp, xm, ym, yp, zp] at hface ⊢
  · intro ht
    have ht' : t = readerTile μ p s b .lu := by simpa using ht
    subst t
    exact ⟨Family.gen_mem_stock (readerFamily μ p s b) .lu,
      by simp [readerTile, zm, xp]⟩

end Tile.Section4.U4.DelayStructuralReader
