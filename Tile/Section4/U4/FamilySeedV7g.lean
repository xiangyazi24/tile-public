/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FamilySeed

@[expose] public section


/-!
The SEED family extends the diagnostic DRP stock with the two frozen v7g
TDN12 roots and the two source-derived odd-frame roots.  The root constructor
follows `design-round3/MISC/seedgen.py:47-70`.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FamilySeedV7g

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Section4.U4.FamilySeed

abbrev Label := String

def tdnLaunch : String :=
  "c43-r1-north[north17[base,lo[e,e:kTDN.12,3]]]"

/-- A source root with an arbitrary launch label.  The four selectable
non-parent, non-up faces use the same bit order as `FamilySeed.root`. -/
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
  Family.ofList [tdnRoot ⟨0, by decide⟩, tdnRoot ⟨1, by decide⟩,
    oddRoot ⟨0, by decide⟩, oddRoot ⟨1, by decide⟩]

/-- The committed DRP seed stock plus all four source-native TDN12 roots. -/
def seedFamily : Family Label := FamilySeed.seedFamily.union tdnRoots

theorem tdnRoot0_faces :
    tdnRoot ⟨0, by decide⟩ xm = some "SEED:xp" ∧
    tdnRoot ⟨0, by decide⟩ xp = none ∧
    tdnRoot ⟨0, by decide⟩ ym = none ∧
    tdnRoot ⟨0, by decide⟩ yp = none ∧
    tdnRoot ⟨0, by decide⟩ zm = some "SEED:zm" ∧
    tdnRoot ⟨0, by decide⟩ zp = some tdnLaunch := by
  decide +kernel

theorem tdnRoot1_faces :
    tdnRoot ⟨1, by decide⟩ xm = none ∧
    tdnRoot ⟨1, by decide⟩ xp = some "SEED:xm" ∧
    tdnRoot ⟨1, by decide⟩ ym = none ∧
    tdnRoot ⟨1, by decide⟩ yp = none ∧
    tdnRoot ⟨1, by decide⟩ zm = some "SEED:zm" ∧
    tdnRoot ⟨1, by decide⟩ zp = some (tdnLaunch ++ "@F2") := by
  decide +kernel

theorem roots_distinct :
    tdnRoot ⟨0, by decide⟩ ≠ tdnRoot ⟨1, by decide⟩ := by
  decide +kernel

private theorem drp_base_zp_ne_tdn (i : FamilySeed.seedFamily.Index) :
    (FamilySeed.seedFamily.gen i) zp ≠ some tdnLaunch ∧
    (FamilySeed.seedFamily.gen i) zp ≠ some (tdnLaunch ++ "@F2") := by
  unfold FamilySeed.seedFamily at i ⊢
  rcases i with i | i
  · rcases i with ⟨p, m⟩
    fin_cases p <;>
      simp [FamilySeed.seedFamily, FamilySeed.rawFamily, Family.map,
        FamilySeed.node, FamilySeed.tile, FamilySeed.bond, FamilySeed.oppositeCode,
        FamilySeed.normalize,
        Tile.ATAM.GlueLift.liftTile, FamilySeed.directionName,
        Tile.Checker.TreeStock.xm, Tile.Checker.TreeStock.xp,
        Tile.Checker.TreeStock.ym, Tile.Checker.TreeStock.yp,
        Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.zp,
        tdnLaunch, FamilySeed.launch] <;> split_ifs <;> try simp_all
  · rcases i with i | m
    · rcases i with ⟨p, mask, tag⟩
      fin_cases tag <;>
        simp [FamilySeed.seedFamily, FamilySeed.rawFamily, Family.map,
          FamilySeed.root, FamilySeed.tile, FamilySeed.rawLaunch,
          FamilySeed.normalize, Tile.ATAM.GlueLift.liftTile,
          FamilySeed.directionName,
          Tile.Checker.TreeStock.xm, Tile.Checker.TreeStock.xp,
          Tile.Checker.TreeStock.ym, Tile.Checker.TreeStock.yp,
          Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.zp,
          tdnLaunch, FamilySeed.launch] <;> split_ifs <;> decide
    · simp [FamilySeed.seedFamily, FamilySeed.rawFamily, Family.map,
        FamilySeed.centre, FamilySeed.tile, FamilySeed.bond,
        FamilySeed.normalize, Tile.ATAM.GlueLift.liftTile,
        FamilySeed.directionName,
        Tile.Checker.TreeStock.xm, Tile.Checker.TreeStock.xp,
        Tile.Checker.TreeStock.ym, Tile.Checker.TreeStock.yp,
        Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.zp,
        tdnLaunch, FamilySeed.launch] <;> split_ifs <;> decide

private theorem drp_base_zp_ne_odd_tdn (i : FamilySeed.seedFamily.Index) :
    (FamilySeed.seedFamily.gen i) zp ≠ some (tdnLaunch ++ "@F1") ∧
    (FamilySeed.seedFamily.gen i) zp ≠ some (tdnLaunch ++ "@F3") := by
  unfold FamilySeed.seedFamily at i ⊢
  rcases i with i | i
  · rcases i with ⟨p, m⟩
    fin_cases p <;>
      simp [FamilySeed.seedFamily, FamilySeed.rawFamily, Family.map,
        FamilySeed.node, FamilySeed.tile, FamilySeed.bond, FamilySeed.oppositeCode,
        FamilySeed.normalize,
        Tile.ATAM.GlueLift.liftTile, FamilySeed.directionName,
        Tile.Checker.TreeStock.xm, Tile.Checker.TreeStock.xp,
        Tile.Checker.TreeStock.ym, Tile.Checker.TreeStock.yp,
        Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.zp,
        tdnLaunch, FamilySeed.launch] <;> split_ifs <;> try simp_all
  · rcases i with i | m
    · rcases i with ⟨p, mask, tag⟩
      fin_cases tag <;>
        simp [FamilySeed.seedFamily, FamilySeed.rawFamily, Family.map,
          FamilySeed.root, FamilySeed.tile, FamilySeed.rawLaunch,
          FamilySeed.normalize, Tile.ATAM.GlueLift.liftTile,
          FamilySeed.directionName,
          Tile.Checker.TreeStock.xm, Tile.Checker.TreeStock.xp,
          Tile.Checker.TreeStock.ym, Tile.Checker.TreeStock.yp,
          Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.zp,
          tdnLaunch, FamilySeed.launch] <;> split_ifs <;> decide
    · simp [FamilySeed.seedFamily, FamilySeed.rawFamily, Family.map,
        FamilySeed.centre, FamilySeed.tile, FamilySeed.bond,
        FamilySeed.normalize, Tile.ATAM.GlueLift.liftTile,
        FamilySeed.directionName,
        Tile.Checker.TreeStock.xm, Tile.Checker.TreeStock.xp,
        Tile.Checker.TreeStock.ym, Tile.Checker.TreeStock.yp,
        Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.zp,
        tdnLaunch, FamilySeed.launch] <;> split_ifs <;> decide

theorem root0_not_base :
    tdnRoot ⟨0, by decide⟩ ∉ FamilySeed.seedFamily.stock := by
  intro h
  obtain ⟨i, hi⟩ := Family.mem_stock.mp h
  have hz := congrArg (fun t : PhysicalTile 3 Label => t zp) hi
  exact (drp_base_zp_ne_tdn i).1 (hz.trans tdnRoot0_faces.2.2.2.2.2)

theorem root1_not_base :
    tdnRoot ⟨1, by decide⟩ ∉ FamilySeed.seedFamily.stock := by
  intro h
  obtain ⟨i, hi⟩ := Family.mem_stock.mp h
  have hz := congrArg (fun t : PhysicalTile 3 Label => t zp) hi
  exact (drp_base_zp_ne_tdn i).2 (hz.trans tdnRoot1_faces.2.2.2.2.2)

/-- Both new roots are absent from the diagnostic DRP source stock. -/
theorem oddRoot_not_base (i : Fin 2) : oddRoot i ∉ FamilySeed.seedFamily.stock := by
  intro h
  obtain ⟨j, hj⟩ := Family.mem_stock.mp h
  have hz := congrArg (fun t : PhysicalTile 3 Label => t zp) hj
  fin_cases i
  · exact (drp_base_zp_ne_odd_tdn j).2 hz
  · exact (drp_base_zp_ne_odd_tdn j).1 hz

#print axioms tdnRoot0_faces
#print axioms tdnRoot1_faces
#print axioms roots_distinct
#print axioms root0_not_base
#print axioms root1_not_base
#print axioms oddRoot_not_base

end Tile.Section4.U4.FamilySeedV7g
