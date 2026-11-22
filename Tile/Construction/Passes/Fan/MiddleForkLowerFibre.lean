/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.MiddleWestFullRoute

@[expose] public section


/-! The lower child of the first release fork is the unique physical
receiver of its selected route port in the canonical FAN stock. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleForkLowerFibre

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
open Tile.Construction.Passes.Fan.MiddlePolyline

def middleFirstIndex : Fin (lowerPoints false 31).length := ⟨0,by decide +kernel⟩

theorem middleFirst_receiver (p : Parity) :
    roleTile p (.lowerMiddle middleFirstIndex) zp =
      some (.route p (.lowerStart false)) := by
  cases p <;> decide +kernel

private theorem middleFirst_later_ne_start (p : Parity)
    (j : Fin (lowerPoints false 31).length) (hj : j.val ≠ 0) :
    roleTile p (.lowerMiddle j) zp ≠
      some (.route p (.lowerStart false)) := by
  intro hface
  simp only [roleTile,serialTile] at hface
  split_ifs at hface <;> simp_all

/-- In the route role grammar, only the first lower row receives the
tail-fork's selected lowerStart port on `zp`. -/
theorem routeRole_middleStart_receiver (q p : Parity) (r : Role)
    (hface : roleTile q r zp = some (.route p (.lowerStart false))) :
    q = p ∧ r = .lowerMiddle middleFirstIndex := by
  cases r with
  | lowerMiddle j =>
    by_cases hqp : q = p
    · subst q
      by_cases hj : j.val = 0
      · have he : j = middleFirstIndex := Fin.ext hj
        exact ⟨rfl, congrArg Role.lowerMiddle he⟩
      · exact False.elim (middleFirst_later_ne_start p j hj hface)
    · have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
        (.route q (.lowerStart false)) (fun k => .route q (.lowerEdge false k))
        (some (xm,.west q .entrance)) j (.route p (.lowerStart false))
        (by simp [hqp]) (by intro k; simp)
        (by intro d g hf; cases hf; simp) zp
      exact False.elim (h hface)
  | lowerFirst j =>
    have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun k => .route q (.lowerEdge true k))
      (some (xm,.west q .entrance)) j (.route p (.lowerStart false))
      (by simp) (by intro k; simp)
      (by intro d g hf; cases hf; simp) zp
    exact False.elim (h hface)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun k => .route q (.tailEdge k))
      (some (xm,.route q .tailFork)) j (.route p (.lowerStart false))
      (by simp) (by intro k; simp)
      (by intro d g hf; cases hf; simp) zp
    exact False.elim (h hface)
  | head j =>
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun k => .route q (.headEdge k)) none j
      (.route p (.lowerStart false)) (by simp) (by intro k; simp)
      (by intro d g hf; cases hf) zp
    simp only [roleTile,headTile,if_pos rfl] at hface
    cases hb : forkBay (-1) (point (headPoints (-1)) j) with
    | none => exact False.elim (h (by simpa only [hb] using hface))
    | some bay => simp only [hb] at hface; cases hface
  | tailFork => simp [roleTile,tailForkTile,zp,xp,zm] at hface
  | middleFork => simp [roleTile,middleForkTile,zp,xp,zm] at hface
  | west j => simp [roleTile,westTile,zp,xp,xm] at hface
  | gate bay => simp [roleTile,gateTile,zp,zm] at hface

/-- The selected lower port has exactly one physical receiver in the
canonical FAN-local stock. -/
theorem canonical_middleStart_fibre (p : Parity) :
    canonicalFanFamily.fibre zp (some (.route p (.lowerStart false))) =
      {roleTile p (.lowerMiddle middleFirstIndex)} := by
  have hr : routeRoleFamily.fibre zp (some (.route p (.lowerStart false))) =
      {roleTile p (.lowerMiddle middleFirstIndex)} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at he
      rw [← he] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_middleStart_receiver q p r hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p
        (.lowerMiddle middleFirstIndex),middleFirst_receiver p⟩
  have hs : stationFamily.fibre zp (some (.route p (.lowerStart false))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    exact stationFamily_noRoute zp p (.lowerStart false) t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre zp (some (.route p (.lowerStart false))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q zp = _ at hface
    simpa [bfLauncherTile,zp,zm,xp] using hface
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  rw [hs,hb,hr]
  simp


#print axioms canonical_middleStart_fibre
end Tile.Construction.Passes.Fan.MiddleForkLowerFibre
