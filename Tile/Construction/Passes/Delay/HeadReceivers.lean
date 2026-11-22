/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.HeadGeometry
public import Tile.Construction.Passes.Delay.SegmentReceivers

@[expose] public section


/-! Full operational-family receivers of an indexed source head edge.
The shared serial classifier identifies the source index and keyed path;
its emitting face is excluded by direction opposition. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.HeadReceivers
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.StructuralRouteRoles
open Tile.Construction.Passes.Delay.SerialClassifier
open Tile.Construction.Passes.Delay.StructuralSerialReceivers
open Tile.Construction.Passes.Delay.HeadGeometry Tile.Construction.Passes.Delay.SegmentReceivers
open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.Station
open Tile.Construction.Passes.Delay.StructuralWestExclusion

/-- A head edge can occur only as the preceding input or current output
of the same mode/parity/key and source index. -/
theorem headEdge_face_source (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (i : Nat) (j : Fin (headPoints (-1) 0).length) (e : Direction 3)
    (hf : headTile μ' p' k' (nextLaunch μ' p' k') (-1) 0 j e =
      some (.route μ p k (.headEdge i))) :
    μ' = μ ∧ p' = p ∧ k' = k ∧
      ((0 < j.val ∧ j.val-1 = i ∧ e = headIncoming j) ∨
       (j.val+1 < (headPoints (-1) 0).length ∧ j.val = i ∧ e = headOutgoing j)) := by
  obtain hin | hout | hfinal := serialTile_face_cases
    (headPoints (-1) 0) (-1,8,5) (.route μ' p' k' .upperStart)
    (fun n => .route μ' p' k' (.headEdge n))
    (some (zp,nextLaunch μ' p' k')) j e (.route μ p k (.headEdge i)) hf
  · obtain ⟨he,hg⟩ := hin
    by_cases hz : j.val = 0
    · simp [hz] at hg
    · simp only [hz,↓reduceIte,Label.route.injEq,RoutePort.headEdge.injEq] at hg
      obtain ⟨hμ,hp,hk,hi⟩ := hg
      exact ⟨hμ,hp,hk,Or.inl ⟨by omega,hi,he⟩⟩
  · obtain ⟨hn,he,hg⟩ := hout
    simp only [Label.route.injEq,RoutePort.headEdge.injEq] at hg
    obtain ⟨hμ,hp,hk,hi⟩ := hg
    exact ⟨hμ,hp,hk,Or.inr ⟨hn,hi,by simpa [headOutgoing,hn] using he⟩⟩
  · simp [nextLaunch] at hfinal

/-- The opposite receiving face excludes the source sender itself. -/
theorem headEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (i : Fin (headPoints (-1) 0).length) (hi : i.val+1 < (headPoints (-1) 0).length)
    (j : Fin (headPoints (-1) 0).length)
    (hf : headTile μ' p' k' (nextLaunch μ' p' k') (-1) 0 j (headOutgoing i).opposite =
      some (.route μ p k (.headEdge i.val))) :
    headTile μ' p' k' (nextLaunch μ' p' k') (-1) 0 j =
      headTile μ p k (nextLaunch μ p k) (-1) 0 ⟨i.val+1,hi⟩ := by
  obtain ⟨hμ,hp,hk,hin | hout⟩ := headEdge_face_source μ μ' p p' k k' i.val j _ hf
  · subst μ'; subst p'; subst k'
    have hj : j = ⟨i.val+1,hi⟩ := by apply Fin.ext; change j.val = i.val+1; omega
    subst j
    rfl
  · subst μ'; subst p'; subst k'
    have hj : j = i := Fin.ext hout.2.1
    subst j
    exact False.elim (Direction.opposite_ne_self _ hout.2.2)

/-- All other source route roles have disjoint keyed port tags. -/
theorem role_headEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (i : Fin (headPoints (-1) 0).length) (hi : i.val+1 < (headPoints (-1) 0).length)
    (r : Role k')
    (hf : roleTile μ' p' k' r (headOutgoing i).opposite =
      some (.route μ p k (.headEdge i.val))) :
    roleTile μ' p' k' r = headTile μ p k (nextLaunch μ p k) (-1) 0 ⟨i.val+1,hi⟩ := by
  cases r with
  | head h j => exact headEdge_receiver_eq μ μ' p p' k k' i hi j hf
  | «prefix» j =>
    apply False.elim
    apply serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
      (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k')
      (prefixFinal μ' p' k') j (.route μ p k (.headEdge i.val))
      (headOutgoing i).opposite (by simp)
      (by intro n; cases k' <;> simp [prefixEdge]) ?_ hf
    intro d l hfinal hd
    cases k' with
    | idle ph => simp [prefixFinal] at hfinal; cases hfinal; subst l; simp
    | deposit ph bit first final =>
      cases final <;> simp [prefixFinal] at hfinal <;> cases hfinal <;> subst l <;> simp
    | dormant => simp [prefixFinal] at hfinal
  | lowerFirst h j =>
    apply False.elim
    apply serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ' p' k' (.lowerStart true)) (fun n => .route μ' p' k' (.lowerEdge true n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
      (.route μ p k (.headEdge i.val)) (headOutgoing i).opposite
      (by simp) (by intro n; simp) ?_ hf
    intro d l hf hd; cases hf; simp
  | lowerMiddle h j =>
    apply False.elim
    apply serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ' p' k' (.lowerStart false)) (fun n => .route μ' p' k' (.lowerEdge false n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
      (.route μ p k (.headEdge i.val)) (headOutgoing i).opposite
      (by simp) (by intro n; simp) ?_ hf
    intro d l hf hd; cases hf; simp
  | tailFork h =>
    simp only [roleTile,tailForkTile] at hf
    split_ifs at hf <;> simp_all
  | middleFork h =>
    simp only [roleTile,middleForkTile] at hf
    split_ifs at hf <;> simp_all
  | west h j =>
    simp only [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile] at hf
    split_ifs at hf <;> simp_all

/-- Every actual continuing key has exactly the next head tile in the full
DELAY operational fibre. This consumes station and all-role exclusions. -/
theorem delayFamily_headEdge_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (i : Fin (headPoints (-1) 0).length) (hi : i.val+1 < (headPoints (-1) 0).length) :
    delayFamily.fibre (headOutgoing i).opposite (some (.route μ p (keyOf s) (.headEdge i.val))) =
      {headTile μ p (keyOf s) (nextLaunch μ p (keyOf s)) (-1) 0 ⟨i.val+1,hi⟩} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noRoute _ μ p (keyOf s) (.headEdge i.val) t ht
  · intro μ' p' k' r hf
    exact role_headEdge_receiver_eq μ μ' p p' (keyOf s) k' i hi r hf
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.head hs ⟨i.val+1,hi⟩⟩
  · rw [← (head_internal_geometry i hi).2]
    simpa [headTile,headIncoming] using serialTile_incoming_face (headPoints (-1) 0)
      (-1,8,5) (.route μ p (keyOf s) .upperStart)
      (fun n => .route μ p (keyOf s) (.headEdge n))
      (some (zp,nextLaunch μ p (keyOf s))) ⟨i.val+1,hi⟩

#print axioms role_headEdge_receiver_eq
#print axioms delayFamily_headEdge_fibre
end Tile.Construction.Passes.Delay.HeadReceivers
