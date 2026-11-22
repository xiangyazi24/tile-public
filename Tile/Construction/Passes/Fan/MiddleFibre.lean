/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.MiddlePolyline

@[expose] public section


/-! Every private edge of the middle lower source route has one receiver in
the complete canonical FAN family. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StructuralSerialReceivers
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.ReleaseExclusion
open Tile.Construction.Passes.Fan.MiddlePolyline

private theorem middleEdge_injective (p : Parity) :
    Function.Injective (fun k : Nat => Label.route p (.lowerEdge false k)) := by
  intro a b h
  exact (RoutePort.lowerEdge.inj ((Label.route.inj h).2)).2

/-- A lower private edge cannot be a head gate override. -/
private theorem head_edge_from_serial (q p : Parity)
    (j : Fin (headPoints (-1)).length) (k : Nat) (e : Direction 3)
    (hface : roleTile q (.head j) e = some (.route p (.lowerEdge false k))) :
    serialTile (headPoints (-1)) (-1,8,5) (.route q .upperStart)
      (fun n => .route q (.headEdge n)) none j e =
      some (.route p (.lowerEdge false k)) := by
  change headTile q (-1) j e = _ at hface
  simp only [headTile] at hface
  by_cases he : e = zp
  · simp only [he, ↓reduceIte] at hface
    cases hb : forkBay (-1) (point (headPoints (-1)) j) with
    | none => simpa only [he, hb] using hface
    | some bay =>
      simp only [hb] at hface
      have hbad := Option.some.inj hface
      cases hbad
  · simpa only [he, ↓reduceIte] using hface

/-- The serial lower route reverses every next-row edge. -/
theorem middle_receiver (p : Parity)
    (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    roleTile p (.lowerMiddle (middleNext i hi)) (middleDirection i hi).opposite =
      some (.route p (.lowerEdge false i.val)) :=
  -- The role tile is the serial tile by definition; the term is checked against the
  -- statement directly, so no `change` makes the unifier unfold the polyline.
  serial_next_receiver (lowerPoints false 31) (31,8,5)
    (.route p (.lowerStart false)) (fun n => .route p (.lowerEdge false n))
    (some (xm,.west p .entrance)) i hi (middle_reverse i hi)

/-- Only the successor lower role receives a private lower edge. -/
theorem routeRole_lowerEdge_receiver (q p : Parity) (r : Role)
    (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length)
    (hface : roleTile q r (middleDirection i hi).opposite =
      some (.route p (.lowerEdge false i.val))) :
    q = p ∧ r = .lowerMiddle (middleNext i hi) := by
  cases r with
  | head j =>
    have hs := head_edge_from_serial q p j i.val (middleDirection i hi).opposite hface
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun n => .route q (.headEdge n)) none
      j (.route p (.lowerEdge false i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf)
      (middleDirection i hi).opposite
    exact False.elim (h hs)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun n => .route q (.tailEdge n))
      (some (xm,.route q .tailFork)) j (.route p (.lowerEdge false i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp)
      (middleDirection i hi).opposite
    exact False.elim (h hface)
  | lowerMiddle j =>
    by_cases hqp : q = p
    · subst q
      have hj := serialTile_edge_index (lowerPoints false 31) (31,8,5)
        (.route p (.lowerStart false)) (fun n => .route p (.lowerEdge false n))
        (some (xm,.west p .entrance))
        j i.val (middleDirection i hi).opposite
        (by simp) (middleEdge_injective p)
        (by intro d g hf; cases hf; simp) hface
      rcases hj with hnext | hself
      · exact ⟨rfl, congrArg Role.lowerMiddle (Fin.ext hnext)⟩
      · have hj0 : j = i := Fin.ext hself
        subst j
        exact False.elim (serialTile_no_own_edge (lowerPoints false 31) (31,8,5)
          (.route p (.lowerStart false)) (fun n => .route p (.lowerEdge false n))
          (some (xm,.west p .entrance)) i hi (by simp) (middleEdge_injective p) hface)
    · have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
        (.route q (.lowerStart false)) (fun n => .route q (.lowerEdge false n))
        (some (xm,.west q .entrance))
        j (.route p (.lowerEdge false i.val)) (by simp)
        (by intro n; simp [hqp]) (by intro d g hf; cases hf; simp)
        (middleDirection i hi).opposite
      exact False.elim (h hface)
  | lowerFirst j =>
    have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun n => .route q (.lowerEdge true n))
      (some (xm,.west q .entrance)) j (.route p (.lowerEdge false i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp)
      (middleDirection i hi).opposite
    exact False.elim (h hface)
  | tailFork => simp [roleTile,tailForkTile] at hface; split_ifs at hface <;> simp_all
  | middleFork => simp [roleTile,middleForkTile] at hface; split_ifs at hface <;> simp_all
  | west j => simp [roleTile,westTile] at hface; split_ifs at hface <;> simp_all
  | gate bay => simp [roleTile,gateTile] at hface; split_ifs at hface <;> simp_all

/-- Every private lower edge has exactly the next source lower tile as receiver
in the full canonical FAN stock. The station and BF launcher families carry
no route-edge labels. -/
theorem canonical_middleEdge_fibre (p : Parity)
    (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    canonicalFanFamily.fibre (middleDirection i hi).opposite
      (some (.route p (.lowerEdge false i.val))) =
      {roleTile p (.lowerMiddle (middleNext i hi))} := by
  have hr : routeRoleFamily.fibre (middleDirection i hi).opposite
      (some (.route p (.lowerEdge false i.val))) =
      {roleTile p (.lowerMiddle (middleNext i hi))} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,hrole⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at hrole
      rw [← hrole] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_lowerEdge_receiver q p r i hi hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p
          (.lowerMiddle (middleNext i hi)),
        middle_receiver p i hi⟩
  simp only [canonicalFanFamily, Tile.Construction.Family.Family.fibre_union]
  have hs : stationFamily.fibre (middleDirection i hi).opposite
      (some (.route p (.lowerEdge false i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    exact stationFamily_noRoute _ p (.lowerEdge false i.val) t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre (middleDirection i hi).opposite
      (some (.route p (.lowerEdge false i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q (middleDirection i hi).opposite = _ at hface
    simp only [bfLauncherTile] at hface
    split_ifs at hface <;> simp_all
  rw [hs,hb,hr]
  simp

#print axioms middle_receiver
#print axioms routeRole_lowerEdge_receiver
#print axioms canonical_middleEdge_fibre

end Tile.Construction.Passes.Fan.MiddleFibre
