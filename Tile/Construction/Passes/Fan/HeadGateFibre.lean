/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.HeadSteps
public import Tile.Construction.Passes.Fan.ReleaseExclusion
public import Tile.Construction.Passes.Fan.NoGateWire

@[expose] public section


/-! The continuation forks have exactly their same-bay gate as the upward
receiver in the canonical source family. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadGateFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralSerialReceivers
open Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.NoGateWire
open Tile.Construction.Passes.Fan.HeadBays
open Tile.Construction.Passes.Fan.HeadSegments
open Tile.Construction.Passes.Fan.HeadFibre

private theorem role_gateWire_zm (q p : Parity) (r : Role) (k : Bay)
    (h : roleTile q r zm = some (.gateWire p k)) :
    q = p ∧ r = .gate k := by
  cases r with
  | tail i =>
    have hn := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun n => .route q (.tailEdge n))
      (some (xm,.route q .tailFork)) i (.gateWire p k)
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp) zm
    exact False.elim (hn h)
  | lowerFirst i =>
    have hn := serialTile_ne_label (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun n => .route q (.lowerEdge true n))
      (some (xm,.west q .entrance)) i (.gateWire p k)
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp) zm
    exact False.elim (hn h)
  | lowerMiddle i =>
    have hn := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun n => .route q (.lowerEdge false n))
      (some (xm,.west q .entrance)) i (.gateWire p k)
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp) zm
    exact False.elim (hn h)
  | head i =>
    have hs : serialTile (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun n => .route q (.headEdge n)) none i zm =
      some (.gateWire p k) := by
      simpa [roleTile,headTile,zm,zp] using h
    have hn := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun n => .route q (.headEdge n)) none i
      (.gateWire p k) (by simp) (by intro n; simp)
      (by intro d g hf; cases hf) zm
    exact False.elim (hn hs)
  | tailFork => simp [roleTile,tailForkTile] at h; split_ifs at h <;> simp_all
  | middleFork => simp [roleTile,middleForkTile] at h; split_ifs at h <;> simp_all
  | west i => simp [roleTile,westTile] at h; split_ifs at h <;> simp_all
  | gate bay =>
    have hb : some (Label.gateWire q bay) = some (Label.gateWire p k) := by
      simpa [roleTile,gateTile,zm,zp] using h
    obtain ⟨rfl,rfl⟩ := Label.gateWire.inj (Option.some.inj hb)
    exact ⟨rfl,rfl⟩

theorem canonical_gateWire_fibre (p : Parity) (k : Bay) :
    canonicalFanFamily.fibre zm (some (.gateWire p k)) = {gateTile p k} := by
  have hr : routeRoleFamily.fibre zm (some (.gateWire p k)) = {gateTile p k} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,hrole⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at hrole
      rw [← hrole] at hface ⊢
      obtain ⟨rfl,rfl⟩ := role_gateWire_zm q p r k hface
      simp [roleTile]
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨by simpa [routeRoleFamily,roleTile] using Tile.Construction.Family.Family.gen_mem_stock
                  routeRoleFamily (p,.gate k),
        by simp [roleTile,gateTile,zm,zp]⟩
  have hs : stationFamily.fibre zm (some (.gateWire p k)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    exact stationFamily_noGateWire zm p k t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre zm (some (.gateWire p k)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q zm = _ at hface
    simp [bfLauncherTile,zm] at hface
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  rw [hs,hb,hr]
  simp

#print axioms canonical_gateWire_fibre

end Tile.Construction.Passes.Fan.HeadGateFibre
