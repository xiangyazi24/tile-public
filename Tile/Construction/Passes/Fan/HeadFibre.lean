/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.HeadSegments

@[expose] public section


/-! The private source edge of each FAN head row has one receiver in the
canonical FAN family. The three gate labels remain separate pending ports. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StructuralSerialReceivers
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.ReleaseExclusion
open Tile.Construction.Passes.Fan.HeadSegments

private theorem headEdge_injective (p : Parity) :
    Function.Injective (fun k : Nat => Label.route p (.headEdge k)) := by
  intro a b h
  exact RoutePort.headEdge.inj ((Label.route.inj h).2)

/-- A head private edge can never arise from a gate override; on any face
carrying it the head role equals its underlying serial source tile. -/
private theorem head_edge_from_serial (q p : Parity)
    (j : Fin (headPoints (-1)).length) (k : Nat) (e : Direction 3)
    (hface : roleTile q (.head j) e = some (.route p (.headEdge k))) :
    serialTile (headPoints (-1)) (-1,8,5) (.route q .upperStart)
      (fun n => .route q (.headEdge n)) none j e =
      some (.route p (.headEdge k)) := by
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

/-- A head cell carries a gate exactly at the three fork points. -/
theorem forkBay_point_of_some (q : Pt) (k : Bay)
    (h : forkBay (-1) q = some k) :
    q = (-1,18,-1) ∨ q = (-1,18,-22) ∨ q = (-1,18,-43) := by
  unfold forkBay at h
  split_ifs at h with h0 h1 h2
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)

/-- The head edge entering a fork cell (source indices 49, 92, 135) does not run along `z`:
three closed one-cell facts, checked by the kernel. -/
private theorem fork_entry_ne_zp (n : Nat) (hn : n = 48 ∨ n = 91 ∨ n = 134)
    (h1 : n < (headPoints (-1)).length) (h2 : n + 1 < (headPoints (-1)).length) :
    (headDirection ⟨n, h1⟩ h2).opposite ≠ zp := by
  rcases hn with rfl | rfl | rfl <;> decide +kernel +revert

/-- The serial head source reverses every next-row edge: the serial receiver lemma, and the
gate override of `headTile` (on `+z` at the three forks) never meets an incoming head edge. -/
theorem head_receiver (p : Parity)
    (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length) :
    roleTile p (.head (headNext i hi)) (headDirection i hi).opposite =
      some (.route p (.headEdge i.val)) := by
  have hbase : serialTile (headPoints (-1)) (-1,8,5) (.route p .upperStart)
      (fun n => .route p (.headEdge n)) none (headNext i hi) (headDirection i hi).opposite =
      some (.route p (.headEdge i.val)) :=
    serial_next_receiver (headPoints (-1)) (-1,8,5) (.route p .upperStart)
      (fun n => .route p (.headEdge n)) none i hi (head_reverse i hi)
  simp only [roleTile, headTile]
  by_cases hz : (headDirection i hi).opposite = zp
  · rw [if_pos hz]
    cases hb : forkBay (-1) (point (headPoints (-1)) (headNext i hi)) with
    | none => exact hbase
    | some k =>
      exfalso
      have hidx : i.val + 1 = 49 ∨ i.val + 1 = 92 ∨ i.val + 1 = 135 := by
        rcases forkBay_point_of_some _ k hb with hpoint | hpoint | hpoint
        · have heq : headNext i hi = Tile.Construction.Passes.Fan.HeadBays.bayForkIndex 0 := by
            apply headPosition_injective
            simp [headPosition, hpoint, (Tile.Construction.Passes.Fan.HeadBays.bay_source_point
                0).1]
          have hv := congrArg Fin.val heq
          simp [headNext, Tile.Construction.Passes.Fan.HeadBays.bayForkIndex,
            Tile.Construction.Passes.Fan.HeadBays.bayForkNat] at hv
          omega
        · have heq : headNext i hi = Tile.Construction.Passes.Fan.HeadBays.bayForkIndex 1 := by
            apply headPosition_injective
            simp [headPosition, hpoint, (Tile.Construction.Passes.Fan.HeadBays.bay_source_point
                1).1]
          have hv := congrArg Fin.val heq
          simp [headNext, Tile.Construction.Passes.Fan.HeadBays.bayForkIndex,
            Tile.Construction.Passes.Fan.HeadBays.bayForkNat] at hv
          omega
        · have heq : headNext i hi = Tile.Construction.Passes.Fan.HeadBays.bayForkIndex 2 := by
            apply headPosition_injective
            simp [headPosition, hpoint, (Tile.Construction.Passes.Fan.HeadBays.bay_source_point
                2).1]
          have hv := congrArg Fin.val heq
          simp [headNext, Tile.Construction.Passes.Fan.HeadBays.bayForkIndex,
            Tile.Construction.Passes.Fan.HeadBays.bayForkNat] at hv
          omega
      exact fork_entry_ne_zp i.val (by omega) i.isLt hi hz
  · rw [if_neg hz]
    exact hbase

/-- The head route role is the only role type that can expose the private
head edge on a receiver face. Its source index is the successor index. -/
theorem routeRole_headEdge_receiver (q p : Parity) (r : Role)
    (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length)
    (hface : roleTile q r (headDirection i hi).opposite =
      some (.route p (.headEdge i.val))) :
    q = p ∧ r = .head (headNext i hi) := by
  cases r with
  | head j =>
    have hs := head_edge_from_serial q p j i.val (headDirection i hi).opposite hface
    by_cases hqp : q = p
    · subst q
      have hj := serialTile_edge_index (headPoints (-1)) (-1,8,5)
        (.route p .upperStart) (fun n => .route p (.headEdge n)) none
        j i.val (headDirection i hi).opposite
        (by simp) (headEdge_injective p)
        (by intro d g hf; cases hf) hs
      rcases hj with hnext | hself
      · exact ⟨rfl, congrArg Role.head (Fin.ext hnext)⟩
      · have hj0 : j = i := Fin.ext hself
        subst j
        exact False.elim (serialTile_no_own_edge (headPoints (-1)) (-1,8,5)
          (.route p .upperStart) (fun n => .route p (.headEdge n)) none
          i hi (by simp) (headEdge_injective p) hs)
    · have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
        (.route q .upperStart) (fun n => .route q (.headEdge n)) none
        j (.route p (.headEdge i.val)) (by simp)
        (by intro n; simp [hqp]) (by intro d g hf; cases hf)
        (headDirection i hi).opposite
      exact False.elim (h hs)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun n => .route q (.tailEdge n))
      (some (xm,.route q .tailFork)) j (.route p (.headEdge i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp)
      (headDirection i hi).opposite
    exact False.elim (h hface)
  | lowerFirst j =>
    have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun n => .route q (.lowerEdge true n))
      (some (xm,.west q .entrance)) j (.route p (.headEdge i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp)
      (headDirection i hi).opposite
    exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun n => .route q (.lowerEdge false n))
      (some (xm,.west q .entrance)) j (.route p (.headEdge i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp)
      (headDirection i hi).opposite
    exact False.elim (h hface)
  | tailFork => simp [roleTile,tailForkTile] at hface; split_ifs at hface <;> simp_all
  | middleFork => simp [roleTile,middleForkTile] at hface; split_ifs at hface <;> simp_all
  | west j => simp [roleTile,westTile] at hface; split_ifs at hface <;> simp_all
  | gate bay => simp [roleTile,gateTile] at hface; split_ifs at hface <;> simp_all

/-- Every private head edge has exactly the next source head tile as receiver
in the full canonical FAN stock. The station and BF launcher families carry
no route-edge labels. -/
theorem canonical_headEdge_fibre (p : Parity)
    (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length) :
    canonicalFanFamily.fibre (headDirection i hi).opposite
      (some (.route p (.headEdge i.val))) =
      {roleTile p (.head (headNext i hi))} := by
  have hr : routeRoleFamily.fibre (headDirection i hi).opposite
      (some (.route p (.headEdge i.val))) =
      {roleTile p (.head (headNext i hi))} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,hrole⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at hrole
      rw [← hrole] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_headEdge_receiver q p r i hi hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Family.Family.gen_mem_stock routeRoleFamily
          (p,.head (headNext i hi)),
        head_receiver p i hi⟩
  simp only [canonicalFanFamily, Tile.Construction.Family.Family.fibre_union]
  have hs : stationFamily.fibre (headDirection i hi).opposite
      (some (.route p (.headEdge i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    exact stationFamily_noRoute _ p (.headEdge i.val) t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre (headDirection i hi).opposite
      (some (.route p (.headEdge i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q (headDirection i hi).opposite = _ at hface
    simp only [bfLauncherTile] at hface
    split_ifs at hface <;> simp_all
  rw [hs,hb,hr]
  simp

#print axioms head_receiver
#print axioms routeRole_headEdge_receiver
#print axioms canonical_headEdge_fibre

end Tile.Construction.Passes.Fan.HeadFibre
