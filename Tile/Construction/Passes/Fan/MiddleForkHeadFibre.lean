/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.SpatialBlock
public import Tile.Construction.Passes.Declared
public import Tile.Construction.Probe.Probe
public import Tile.Construction.Passes.Fan.HeadFibre
public import Tile.Construction.Passes.Fan.LowerWestRoute
public import Tile.Construction.Passes.Fan.ReleaseForkJoint
public import Tile.Construction.Passes.Fan.LowerWestConsumer

@[expose] public section


/-! The middle fork's upperStart port has the unique source head receiver. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleForkHeadFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralSerialReceivers
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.ReleaseExclusion
open Tile.Construction.Passes.Fan.ReleaseForkBranch

private theorem head_later_ne_start (p : Parity)
    (j : Fin (headPoints (-1)).length) (hj : j.val ≠ 0) :
    roleTile p (.head j) zm ≠ some (.route p .upperStart) := by
  intro hface
  simp only [roleTile,headTile] at hface
  have hz : zm ≠ zp := by decide
  simp only [hz,↓reduceIte] at hface
  simp only [serialTile] at hface
  split_ifs at hface <;> simp_all

theorem routeRole_upperStart_receiver (q p : Parity) (r : Role)
    (hface : roleTile q r zm = some (.route p .upperStart)) :
    q = p ∧ r = .head headFirstIndex := by
  cases r with
  | head j =>
    by_cases hqp : q = p
    · subst q
      by_cases hj : j.val = 0
      · have he : j = headFirstIndex := Fin.ext hj
        exact ⟨rfl,congrArg Role.head he⟩
      · exact False.elim (head_later_ne_start p j hj hface)
    · have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
        (.route q .upperStart) (fun k => .route q (.headEdge k)) none
        j (.route p .upperStart)
        (by simp [hqp]) (by intro k; simp)
        (by intro d g hf; cases hf) zm
      have hs : serialTile (headPoints (-1)) (-1,8,5)
          (.route q .upperStart) (fun k => .route q (.headEdge k)) none j zm =
            some (.route p .upperStart) := by
        simpa [roleTile,headTile,zm,zp] using hface
      exact False.elim (h hs)
  | lowerFirst j =>
    have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun k => .route q (.lowerEdge true k))
      (some (xm,.west q .entrance)) j (.route p .upperStart)
      (by simp) (by intro k; simp)
      (by intro d g hf; cases hf; simp) zm
    exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun k => .route q (.lowerEdge false k))
      (some (xm,.west q .entrance)) j (.route p .upperStart)
      (by simp) (by intro k; simp)
      (by intro d g hf; cases hf; simp) zm
    exact False.elim (h hface)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun k => .route q (.tailEdge k))
      (some (xm,.route q .tailFork)) j (.route p .upperStart)
      (by simp) (by intro k; simp)
      (by intro d g hf; cases hf; simp) zm
    exact False.elim (h hface)
  | tailFork => simp [roleTile,tailForkTile,zm,zp,xp] at hface
  | middleFork => simp [roleTile,middleForkTile,zm,zp,xp] at hface
  | west j => simp [roleTile,westTile,zm,xp,xm] at hface
  | gate bay => simp [roleTile,gateTile,zm,zp] at hface

theorem canonical_upperStart_fibre (p : Parity) :
    canonicalFanFamily.fibre zm (some (.route p .upperStart)) =
      {roleTile p (.head headFirstIndex)} := by
  have hr : routeRoleFamily.fibre zm (some (.route p .upperStart)) =
      {roleTile p (.head headFirstIndex)} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at he
      rw [← he] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_upperStart_receiver q p r hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p (.head headFirstIndex),
        headFirst_receiver p⟩
  have hs : stationFamily.fibre zm (some (.route p .upperStart)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    exact stationFamily_noRoute zm p .upperStart t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre zm (some (.route p .upperStart)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q zm = _ at hface
    simpa [bfLauncherTile,zp,zm,xp] using hface
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  rw [hs,hb,hr]
  simp

theorem mem_middle_head_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (middleForkTile p) zp ↔
      t = roleTile p (.head headFirstIndex) := by
  have hface : middleForkTile p zp = some (.route p .upperStart) := by
    cases p <;> decide
  rw [mem_incomingTiles,hface]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t zm)
    (some (.route p .upperStart))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hrecv : t zm = some (.route p .upperStart) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre zm (some (.route p .upperStart)) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hrecv⟩
    rw [canonical_upperStart_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre zm (some (.route p .upperStart)) := by
      rw [canonical_upperStart_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hrecv⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p .upperStart,hrecv,rfl,hpos _⟩

#print axioms canonical_upperStart_fibre
#print axioms mem_middle_head_receivers_iff

end Tile.Construction.Passes.Fan.MiddleForkHeadFibre
