/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.SpatialBlock
public import Tile.Checker.FiniteSingletonRouteEffect
public import Tile.Construction.Passes.Declared
public import Tile.Construction.Probe.Probe
public import Tile.Construction.Passes.Fan.ReleaseCut
public import Tile.Construction.Passes.Fan.HeadFibre
public import Tile.Checker.FiniteSingletonRouteHandoff
public import Tile.Construction.Probe.WindowRunAppend

@[expose] public section


/-! The release route's first lower tile hands its private edge to the
second lower cell in the source-native FAN stock. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseLowerHandoff

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.Driver
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StructuralSerialReceivers
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.ReleaseExclusion
open Tile.Construction.Passes.Fan.ReleaseForkBranch
open Tile.Construction.Passes.Fan.ReleaseCut
open Tile.Construction.Passes.Fan.ReleaseTailPrefix
open Tile.Construction.Passes.Fan.ReleaseHandoff
open Tile.Construction.Probe.CrossBlock
open Tile.Construction.Passes.Driver

def lowerIndex0 : Fin (lowerPoints true 31).length :=
  ⟨0, by decide +kernel⟩
def lowerIndex1 : Fin (lowerPoints true 31).length :=
  ⟨1, by decide +kernel⟩

def lowerSecond (p : Parity) : PhysicalMove 3 Label :=
  (pos 31 9 4,roleTile p (.lowerFirst lowerIndex1))

private theorem lowerEdge_injective (p : Parity) :
    Function.Injective (fun k : Nat => Label.route p (.lowerEdge true k)) := by
  intro a b h
  exact (RoutePort.lowerEdge.inj ((Label.route.inj h).2)).2

private theorem lowerSecond_receiver (p : Parity) :
    roleTile p (.lowerFirst lowerIndex1) ym =
      some (.route p (.lowerEdge true 0)) := by
  cases p <;> decide +kernel

private theorem lower_role_receiver (q p : Parity) (r : Role)
    (hface : roleTile q r ym = some (.route p (.lowerEdge true 0))) :
    q = p ∧ r = .lowerFirst lowerIndex1 := by
  cases r with
  | lowerFirst j =>
    by_cases hqp : q = p
    · subst q
      have hj := serialTile_edge_index (lowerPoints true 31) (31,8,5)
        (.route p (.lowerStart true)) (fun n => .route p (.lowerEdge true n))
        (some (xm,.west p .entrance)) j 0 ym
        (by simp) (lowerEdge_injective p)
        (by intro d g hf; cases hf; simp) hface
      rcases hj with hnext | hself
      · exact ⟨rfl, congrArg Role.lowerFirst (Fin.ext hnext)⟩
      · have hj0 : j = lowerIndex0 := Fin.ext hself
        subst j
        have hbad : roleTile p (.lowerFirst lowerIndex0) ym =
            (some (.route p (.lowerEdge true 0))) := hface
        have hno : roleTile p (.lowerFirst lowerIndex0) ym ≠
            (some (.route p (.lowerEdge true 0))) := by
          cases p <;> decide +kernel
        exact False.elim (hno hbad)
    · have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
        (.route q (.lowerStart true)) (fun n => .route q (.lowerEdge true n))
        (some (xm,.west q .entrance)) j (.route p (.lowerEdge true 0))
        (by simp) (by intro n; simp [hqp])
        (by intro d g hf; cases hf; simp) ym
      exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun n => .route q (.lowerEdge false n))
      (some (xm,.west q .entrance)) j (.route p (.lowerEdge true 0))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp) ym
    exact False.elim (h hface)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun n => .route q (.tailEdge n))
      (some (xm,.route q .tailFork)) j (.route p (.lowerEdge true 0))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp) ym
    exact False.elim (h hface)
  | head j =>
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun n => .route q (.headEdge n)) none j
      (.route p (.lowerEdge true 0)) (by simp) (by intro n; simp)
      (by intro d g hf; cases hf) ym
    simpa [roleTile,headTile,ym,zp] using h hface
  | tailFork => simp [roleTile,tailForkTile] at hface; split_ifs at hface <;> simp_all
  | middleFork => simp [roleTile,middleForkTile] at hface; split_ifs at hface <;> simp_all
  | west j => simp [roleTile,westTile] at hface; split_ifs at hface <;> simp_all
  | gate bay => simp [roleTile,gateTile] at hface; split_ifs at hface <;> simp_all

private theorem lowerEdge0_fibre (p : Parity) :
    canonicalFanFamily.fibre ym (some (.route p (.lowerEdge true 0))) =
      {roleTile p (.lowerFirst lowerIndex1)} := by
  have hr : routeRoleFamily.fibre ym (some (.route p (.lowerEdge true 0))) =
      {roleTile p (.lowerFirst lowerIndex1)} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at he
      rw [← he] at hface ⊢
      obtain ⟨rfl,rfl⟩ := lower_role_receiver q p r hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p
          (.lowerFirst lowerIndex1),
        lowerSecond_receiver p⟩
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  have hs : stationFamily.fibre ym (some (.route p (.lowerEdge true 0))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    exact stationFamily_noRoute ym p (.lowerEdge true 0) t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre ym (some (.route p (.lowerEdge true 0))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q ym = _ at hface
    simp only [bfLauncherTile] at hface
    split_ifs at hface <;> simp_all
  rw [hs,hb,hr]
  simp


private theorem lowerFirst_outgoing (p : Parity) :
    roleTile p (.lowerFirst lowerIndex0) yp =
      some (.route p (.lowerEdge true 0)) := by
  cases p <;> decide +kernel

private theorem lowerFirst_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.lowerFirst lowerIndex0)) yp ↔
      t = roleTile p (.lowerFirst lowerIndex1) := by
  rw [mem_incomingTiles,lowerFirst_outgoing]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t ym)
    (some (.route p (.lowerEdge true 0)))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t ym = some (.route p (.lowerEdge true 0)) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre ym
        (some (.route p (.lowerEdge true 0))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [lowerEdge0_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre ym
        (some (.route p (.lowerEdge true 0))) := by
      rw [lowerEdge0_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.lowerEdge true 0),hface,rfl,hpos _⟩

def lowerStartOccupied : Finset (Position 3) :=
  insert (pos 31 8 5) Tile.Construction.Passes.Fan.ReleaseForkJoint.forkOccupied

/-- The first lower source tile has exactly the second lower tile as its new
forward receiver; its return face points to the already placed release fork. -/
theorem lowerFirst_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) lowerStartOccupied
      ⟨(pos 31 8 4,roleTile p (.lowerFirst lowerIndex0)),yp,lowerSecond p⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (pos 31 8 4) yp = pos 31 9 4
    decide +kernel
  · change pos 31 9 4 ∉ lowerStartOccupied
    decide +kernel
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (lowerFirst_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    by_cases hzp : d = zp
    · subst d
      left
      change nbr (pos 31 8 4) zp ∈ lowerStartOccupied
      decide +kernel
    right
    rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    apply incomingTiles_of_blank
    change d ≠ yp at hd
    fin_cases d <;>
      first
      | exact False.elim (hd (by decide +kernel))
      | exact False.elim (hzp (by decide +kernel))
      | (cases p <;> decide +kernel)


#print axioms lowerFirst_localStep

#print axioms lowerEdge0_fibre

end Tile.Construction.Passes.Fan.ReleaseLowerHandoff
