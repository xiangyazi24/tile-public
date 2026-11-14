/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralHeadSteps
public import Tile.Section4.U4.FanStructuralReleaseExclusion
public import Tile.Section4.U4.FanStructuralNoGateWire

@[expose] public section


/-! The continuation forks have exactly their same-bay gate as the upward
receiver in the canonical source family. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralHeadGateFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralSerialReceivers
open Tile.Section4.U4.FanStructuralStation
open Tile.Section4.U4.FanStructuralCanonicalInventory
open Tile.Section4.U4.FanStructuralNoGateWire
open Tile.Section4.U4.FanStructuralHeadBays
open Tile.Section4.U4.FanStructuralHeadSegments
open Tile.Section4.U4.FanStructuralHeadFibre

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
    rw [Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,hrole⟩ := Family.mem_stock.mp ht
      change roleTile q r = t at hrole
      rw [← hrole] at hface ⊢
      obtain ⟨rfl,rfl⟩ := role_gateWire_zm q p r k hface
      simp [roleTile]
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨by simpa [routeRoleFamily,roleTile] using Family.gen_mem_stock routeRoleFamily (p,.gate k),
        by simp [roleTile,gateTile,zm,zp]⟩
  have hs : stationFamily.fibre zm (some (.gateWire p k)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    exact stationFamily_noGateWire zm p k t
      (Family.mem_fibre.mp ht).1 (Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre zm (some (.gateWire p k)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Family.mem_stock.mp (Family.mem_fibre.mp ht).1
    have hface := (Family.mem_fibre.mp ht).2
    change bfLauncherTile q zm = _ at hface
    simp [bfLauncherTile,zm] at hface
  simp only [canonicalFanFamily,Family.fibre_union]
  rw [hs,hb,hr]
  simp

theorem gate_incoming_eq (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (k : Bay) :
    incomingTiles S (roleTile p (.head (bayForkIndex k))) zp =
      {roleTile p (.gate k)} := by
  ext t
  rw [mem_incomingTiles, bay_gate_face]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t zm) (some (.gateWire p k))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t zm = some (.gateWire p k) := by rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre zm (some (.gateWire p k)) :=
      Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [canonical_gateWire_fibre] at hm
    simpa only [roleTile,Finset.mem_singleton] using hm
  · intro ht
    simp only [Finset.mem_singleton] at ht
    subst t
    refine ⟨by simpa only [hstock] using bay_gate_mem_stock p k, ?_⟩
    rw [bay_gate_receiver]
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.gateWire p k,rfl,rfl,hpos _⟩

theorem continuing_direction (k : Fin 2) :
    headDirection (bayForkIndex (continuingBay k)) (continuing_next_lt k) = zm := by
  fin_cases k <;> decide

theorem continuing_incoming_eq (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (k : Fin 2) :
    incomingTiles S (roleTile p (.head (bayForkIndex (continuingBay k)))) zm =
      {roleTile p (.head (bayNextIndex k))} := by
  ext t
  rw [mem_incomingTiles,(continuing_faces p k).1]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t zp)
    (some (.route p (.headEdge (bayForkNat (continuingBay k)))))) ↔ _
  have hfibre : canonicalFanFamily.fibre zp
      (some (.route p (.headEdge (bayForkNat (continuingBay k))))) =
      {roleTile p (.head (bayNextIndex k))} := by
    have hr := canonical_headEdge_fibre p
      (bayForkIndex (continuingBay k)) (continuing_next_lt k)
    rw [continuing_direction k] at hr
    simpa only [show zm.opposite = zp by decide,
      headNext,bayNextIndex,bayForkIndex,Fin.val_mk] using hr
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t zp = some (.route p (.headEdge (bayForkNat (continuingBay k)))) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre zp
        (some (.route p (.headEdge (bayForkNat (continuingBay k))))) :=
      Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [hfibre] at hm
    exact hm
  · intro ht
    simp only [Finset.mem_singleton] at ht
    subst t
    refine ⟨by simpa only [hstock] using continuing_mem_stock p k, ?_⟩
    rw [(continuing_faces p k).2]
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.headEdge (bayForkNat (continuingBay k))),rfl,rfl,hpos _⟩

#print axioms canonical_gateWire_fibre
#print axioms gate_incoming_eq
#print axioms continuing_incoming_eq

end Tile.Section4.U4.FanStructuralHeadGateFibre
