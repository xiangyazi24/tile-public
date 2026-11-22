/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.SegmentReceivers
public import Tile.Construction.Passes.Delay.SegmentStarts

@[expose] public section


/-! The reset tail's fork receiver is classified locally by source role and
face. Its outgoing copy is on xm, opposite the receiver's xp input. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.TailForkReceivers
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.StructuralRouteRoles
open Tile.Construction.Passes.Delay.SerialClassifier
open Tile.Construction.Passes.Delay.StructuralSerialReceivers
open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentReceivers
open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.StructuralWestExclusion

theorem role_tailFork_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (r : Role k') (hf : roleTile μ' p' k' r xp = some (.route μ p k .tailFork)) :
    roleTile μ' p' k' r = tailForkTile μ p k := by
  cases r with
  | tailFork h =>
    have he : μ' = μ ∧ p' = p ∧ k' = k := by simpa [roleTile,tailForkTile] using hf
    obtain ⟨rfl,rfl,rfl⟩ := he
    rfl
  | «prefix» j =>
    obtain hin | hout | hfinal := serialTile_face_cases
      (prefixPoints 31 0 k') (31,1,0) (.resetStart μ' p' (.live k'))
      (prefixEdge μ' p' k') (prefixFinal μ' p' k') j xp (.route μ p k .tailFork) hf
    · obtain ⟨he,hg⟩ := hin
      split_ifs at hg <;> cases k' <;> simp_all [prefixEdge]
    · obtain ⟨hn,he,hg⟩ := hout
      cases k' <;> simp [prefixEdge] at hg
    · cases k' with
      | idle ph => simp [prefixFinal,xm,xp] at hfinal
      | dormant => simp [prefixFinal] at hfinal
      | deposit ph bit first final => cases final <;> simp [prefixFinal,xm,xp,zp] at hfinal
  | lowerFirst h j =>
    apply False.elim
    apply serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ' p' k' (.lowerStart true)) (fun n => .route μ' p' k' (.lowerEdge true n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
      (.route μ p k .tailFork) xp (by simp) (by intro n; simp) ?_ hf
    intro d l hfinal hd; cases hfinal; simp
  | lowerMiddle h j =>
    apply False.elim
    apply serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ' p' k' (.lowerStart false)) (fun n => .route μ' p' k' (.lowerEdge false n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
      (.route μ p k .tailFork) xp (by simp) (by intro n; simp) ?_ hf
    intro d l hfinal hd; cases hfinal; simp
  | head h j =>
    apply False.elim
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ' p' k' .upperStart) (fun n => .route μ' p' k' (.headEdge n))
      (some (zp,nextLaunch μ' p' k')) j (.route μ p k .tailFork) xp
      (by simp) (by intro n; simp) ?_ hf
    intro d l hfinal hd; cases hfinal; simp [nextLaunch]
  | middleFork h => simp [roleTile,middleForkTile,xp] at hf
  | west h j => simp [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile,xp,xm] at hf

/-- Exactly the continuing reset fork receives its tail label on xp. -/
theorem delayFamily_tailFork_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    delayFamily.fibre xp (some (.route μ p (keyOf s) .tailFork)) =
      {tailForkTile μ p (keyOf s)} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noRoute xp μ p (keyOf s) .tailFork t ht
  · intro μ' p' k' r hf
    exact role_tailFork_receiver_eq μ μ' p p' (keyOf s) k' r hf
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    exact Tile.Construction.Family.Family.gen_mem_stock routeFamily ⟨(μ,p,⟨s,hlive⟩),.tailFork hs⟩
  · simp [tailForkTile]

#print axioms delayFamily_tailFork_fibre
end Tile.Construction.Passes.Delay.TailForkReceivers
