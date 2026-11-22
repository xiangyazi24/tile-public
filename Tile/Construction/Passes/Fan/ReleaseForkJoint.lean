/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.DeclaredPass
public import Tile.Construction.Passes.Fan.ReleaseForkBranch
public import Tile.Construction.Passes.Fan.ReleaseGuideBlocker

@[expose] public section


/-! The lower child of the first release fork is the unique physical
receiver of its selected route port in the canonical FAN stock. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseForkJoint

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
open Tile.Construction.Passes.Fan.ReleaseTailPrefix

private theorem lowerFirst_later_ne_start (p : Parity)
    (j : Fin (lowerPoints true 31).length) (hj : j.val ≠ 0) :
    roleTile p (.lowerFirst j) zp ≠
      some (.route p (.lowerStart true)) := by
  intro hface
  simp only [roleTile,serialTile] at hface
  split_ifs at hface <;> simp_all

/-- In the route role grammar, only the first lower row receives the
tail-fork's selected lowerStart port on `zp`. -/
theorem routeRole_lowerStart_receiver (q p : Parity) (r : Role)
    (hface : roleTile q r zp = some (.route p (.lowerStart true))) :
    q = p ∧ r = .lowerFirst lowerFirstIndex := by
  cases r with
  | lowerFirst j =>
    by_cases hqp : q = p
    · subst q
      by_cases hj : j.val = 0
      · have he : j = lowerFirstIndex := Fin.ext hj
        exact ⟨rfl, congrArg Role.lowerFirst he⟩
      · exact False.elim (lowerFirst_later_ne_start p j hj hface)
    · have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
        (.route q (.lowerStart true)) (fun k => .route q (.lowerEdge true k))
        (some (xm,.west q .entrance)) j (.route p (.lowerStart true))
        (by simp [hqp]) (by intro k; simp)
        (by intro d g hf; cases hf; simp) zp
      exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun k => .route q (.lowerEdge false k))
      (some (xm,.west q .entrance)) j (.route p (.lowerStart true))
      (by simp) (by intro k; simp)
      (by intro d g hf; cases hf; simp) zp
    exact False.elim (h hface)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun k => .route q (.tailEdge k))
      (some (xm,.route q .tailFork)) j (.route p (.lowerStart true))
      (by simp) (by intro k; simp)
      (by intro d g hf; cases hf; simp) zp
    exact False.elim (h hface)
  | head j =>
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun k => .route q (.headEdge k)) none j
      (.route p (.lowerStart true)) (by simp) (by intro k; simp)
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
theorem canonical_lowerStart_fibre (p : Parity) :
    canonicalFanFamily.fibre zp (some (.route p (.lowerStart true))) =
      {roleTile p (.lowerFirst lowerFirstIndex)} := by
  have hr : routeRoleFamily.fibre zp (some (.route p (.lowerStart true))) =
      {roleTile p (.lowerFirst lowerFirstIndex)} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at he
      rw [← he] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_lowerStart_receiver q p r hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p
        (.lowerFirst lowerFirstIndex),lowerFirst_receiver p⟩
  have hs : stationFamily.fibre zp (some (.route p (.lowerStart true))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    exact stationFamily_noRoute zp p (.lowerStart true) t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre zp (some (.route p (.lowerStart true))) = ∅ := by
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

/-- The selected lower receiver relation remains a singleton after actual
glue-strength and stock transport. -/
theorem mem_fork_lower_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (tailForkTile p) zm ↔
      t = roleTile p (.lowerFirst lowerFirstIndex) := by
  rw [mem_incomingTiles,fork_lower_face]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t zp)
    (some (.route p (.lowerStart true)))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t zp = some (.route p (.lowerStart true)) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre zp
        (some (.route p (.lowerStart true))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [canonical_lowerStart_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre zp
        (some (.route p (.lowerStart true))) := by
      rw [canonical_lowerStart_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.lowerStart true),hface,rfl,hpos _⟩

def tailLastIndex : Fin (tailPoints 31).length :=
  ⟨(tailPoints 31).length - 1,by decide⟩

/-- The actual tail prefix and the station's upper guide cell are the two
nonforward occupied neighbors of the first release fork. -/
def forkOccupied : Finset (Position 3) :=
  insert (pos 31 8 6) (insert (tailPosition tailLastIndex)
    (tailOccupied tailLastIndex))

theorem fork_lower_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) forkOccupied
      ⟨(pos 31 8 5,tailForkTile p),zm,
        (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex))⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (pos 31 8 5) zm = pos 31 8 4
    decide
  · change pos 31 8 4 ∉ forkOccupied
    decide
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_fork_lower_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    by_cases hxp : d = xp
    · subst d
      left
      change nbr (pos 31 8 5) xp ∈ forkOccupied
      decide
    by_cases hzp : d = zp
    · subst d
      left
      change nbr (pos 31 8 5) zp ∈ forkOccupied
      decide
    right
    rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    apply incomingTiles_of_blank
    change d ≠ zm at hd
    fin_cases d <;>
      first
      | exact False.elim (hd (by decide))
      | exact False.elim (hxp (by decide))
      | exact False.elim (hzp (by decide))
      | (cases p <;> decide)

#print axioms routeRole_lowerStart_receiver
#print axioms canonical_lowerStart_fibre
#print axioms mem_fork_lower_receivers_iff
#print axioms fork_lower_localStep

end Tile.Construction.Passes.Fan.ReleaseForkJoint
