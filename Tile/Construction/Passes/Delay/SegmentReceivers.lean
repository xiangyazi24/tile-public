/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.SerialClassifier
public import Tile.Construction.Passes.Delay.SegmentGeometry
public import Tile.Construction.Passes.Delay.Receivers

@[expose] public section


/-! Source-indexed receiver classification for the reset segment.
The internal lower edge identifies an adjacent source index; geometry then
excludes its emitting face from the incoming fibre. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.SegmentReceivers
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.SerialClassifier
open Tile.Construction.Passes.Delay.SegmentGeometry

/-- An indexed lower label occurs only as the preceding input or current
output of the same keyed lower path. The statement covers both lower shapes. -/
theorem lowerEdge_face_source (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first first' : Bool) (i : Nat)
    (j : Fin (lowerPoints 31 0 first').length) (e : Direction 3)
    (hf : lowerTile μ' p' k' first' 31 0 j e =
      some (.route μ p k (.lowerEdge first i))) :
    μ' = μ ∧ p' = p ∧ k' = k ∧ first' = first ∧
      ((0 < j.val ∧ j.val-1 = i ∧ e = lowerIncoming first' j) ∨
       (j.val+1 < (lowerPoints 31 0 first').length ∧ j.val = i ∧
        e = lowerOutgoing first' j)) := by
  obtain hin | hout | hfinal := serialTile_face_cases
    (lowerPoints 31 0 first') (31,8,5)
    (.route μ' p' k' (.lowerStart first'))
    (fun n => .route μ' p' k' (.lowerEdge first' n))
    (some (xm, .west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j e
    (.route μ p k (.lowerEdge first i)) hf
  · obtain ⟨he,hg⟩ := hin
    by_cases hz : j.val = 0
    · simp [hz] at hg
    · simp only [hz,↓reduceIte,Label.route.injEq,RoutePort.lowerEdge.injEq] at hg
      obtain ⟨hμ,hp,hk,hfirst,hi⟩ := hg
      exact ⟨hμ,hp,hk,hfirst,Or.inl ⟨by omega,hi,he⟩⟩
  · obtain ⟨hn,he,hg⟩ := hout
    simp only [Label.route.injEq,RoutePort.lowerEdge.injEq] at hg
    obtain ⟨hμ,hp,hk,hfirst,hi⟩ := hg
    exact ⟨hμ,hp,hk,hfirst,Or.inr ⟨hn,hi,by simpa [lowerOutgoing,hn] using he⟩⟩
  · simp at hfinal

/-- At the receiving face of an internal edge, the emitting source index
is impossible; the source tile must be the next cell of this exact path. -/
theorem lowerEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first first' : Bool) (i : Fin (lowerPoints 31 0 first).length)
    (hi : i.val+1 < (lowerPoints 31 0 first).length)
    (j : Fin (lowerPoints 31 0 first').length)
    (hf : lowerTile μ' p' k' first' 31 0 j (lowerOutgoing first i).opposite =
      some (.route μ p k (.lowerEdge first i.val))) :
    lowerTile μ' p' k' first' 31 0 j =
      lowerTile μ p k first 31 0 ⟨i.val+1,hi⟩ := by
  obtain ⟨hμ,hp,hk,hfirst,hin | hout⟩ :=
    lowerEdge_face_source μ μ' p p' k k' first first' i.val j _ hf
  · subst μ'; subst p'; subst k'; subst first'
    have hj : j = ⟨i.val+1,hi⟩ := by
      apply Fin.ext
      change j.val = i.val+1
      omega
    subst j
    rfl
  · subst μ'; subst p'; subst k'; subst first'
    have hj : j = i := Fin.ext hout.2.1
    subst j
    exact False.elim (Direction.opposite_ne_self _ hout.2.2)

open Tile.Construction.Passes.Delay.StructuralRouteRoles
open Tile.Construction.Passes.Delay.StructuralSerialReceivers
open Tile.Construction.Passes.Delay.Inventory
open Tile.Construction.Passes.Delay.Station
open Tile.Construction.Passes.Delay.StructuralWestExclusion

/-- All other route roles are excluded by source label constructors. -/
theorem role_lowerEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first : Bool) (i : Fin (lowerPoints 31 0 first).length)
    (hi : i.val+1 < (lowerPoints 31 0 first).length) (r : Role k')
    (hf : roleTile μ' p' k' r (lowerOutgoing first i).opposite =
      some (.route μ p k (.lowerEdge first i.val))) :
    roleTile μ' p' k' r = lowerTile μ p k first 31 0 ⟨i.val+1,hi⟩ := by
  cases r with
  | lowerFirst h j => exact lowerEdge_receiver_eq μ μ' p p' k k' first true i hi j hf
  | lowerMiddle h j => exact lowerEdge_receiver_eq μ μ' p p' k k' first false i hi j hf
  | «prefix» j =>
    apply False.elim
    apply serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
      (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k')
      (prefixFinal μ' p' k') j (.route μ p k (.lowerEdge first i.val))
      (lowerOutgoing first i).opposite (by simp)
      (by intro n; cases k' <;> simp [prefixEdge]) ?_ hf
    intro d l hfinal hd
    cases k' with
    | idle phase => simp [prefixFinal] at hfinal; cases hfinal; subst l; simp
    | deposit phase bit initial final =>
      cases final <;> simp [prefixFinal] at hfinal <;> cases hfinal <;> subst l <;> simp
    | dormant => simp [prefixFinal] at hfinal
  | tailFork h =>
    simp only [roleTile,tailForkTile] at hf
    split_ifs at hf <;> simp_all
  | middleFork h =>
    simp only [roleTile,middleForkTile] at hf
    split_ifs at hf <;> simp_all
  | west h j =>
    simp only [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile] at hf
    split_ifs at hf <;> simp_all
  | head h j =>
    apply False.elim
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ' p' k' .upperStart) (fun n => .route μ' p' k' (.headEdge n))
      (some (zp,nextLaunch μ' p' k')) j (.route μ p k (.lowerEdge first i.val))
      (lowerOutgoing first i).opposite (by simp) (by intro n; simp) ?_ hf
    intro d l hfinal hd
    cases hfinal
    simp [nextLaunch]

/-- Lift source-role uniqueness and station exclusion to the joint family.
The positive member must be an actual route-family tile, not an arbitrary key. -/
theorem delayFamily_fibre_singleton (e : Direction 3) (g : Label)
    (target : PhysicalTile 3 Label)
    (hstation : ∀ t ∈ stationFamily.stock, t e ≠ some g)
    (hrole : ∀ (μ : Mode) (p : Parity) (k : DKey) (r : Role k),
      roleTile μ p k r e = some g → roleTile μ p k r = target)
    (hmem : target ∈ routeFamily.stock) (hface : target e = some g) :
    delayFamily.fibre e (some g) = {target} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    rw [mem_delayFamily_stock_iff] at ht
    rcases ht with ht | ht
    · exact False.elim (hstation t ht hf)
    · obtain ⟨⟨⟨μ,p,s⟩,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile μ p (keyOf s.val) r = t at hr
      rw [← hr] at hf ⊢
      simpa only [Finset.mem_singleton] using hrole μ p (keyOf s.val) r hf
  · intro ht
    have heq : t = target := by simpa using ht
    subst t
    exact ⟨(mem_delayFamily_stock_iff _).mpr (Or.inr hmem),hface⟩

/-- The entire operational family has exactly the next source lower tile
at an internal receiving face; station exclusion is consumed here. -/
theorem delayFamily_lowerEdge_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (first : Bool) (i : Fin (lowerPoints 31 0 first).length)
    (hi : i.val+1 < (lowerPoints 31 0 first).length) :
    delayFamily.fibre (lowerOutgoing first i).opposite
      (some (.route μ p (keyOf s) (.lowerEdge first i.val))) =
      {lowerTile μ p (keyOf s) first 31 0 ⟨i.val+1,hi⟩} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noRoute _ μ p (keyOf s) (.lowerEdge first i.val) t ht
  · intro μ' p' k' r hf
    exact role_lowerEdge_receiver_eq μ μ' p p' (keyOf s) k' first i hi r hf
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    cases first
    · exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.lowerMiddle hs ⟨i.val+1,hi⟩⟩
    · exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.lowerFirst hs ⟨i.val+1,hi⟩⟩
  · rw [← (lower_internal_geometry first i hi).2]
    simpa [lowerTile,lowerIncoming,Tile.Construction.Passes.Delay.West.label] using
        serialTile_incoming_face
      (lowerPoints 31 0 first) (31,8,5)
      (.route μ p (keyOf s) (.lowerStart first))
      (fun n => .route μ p (keyOf s) (.lowerEdge first n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .entrance)))
          ⟨i.val+1,hi⟩

/-- The last west tile is received by the keyed middle fork. The generic
west classifier simultaneously excludes every serial source role. -/
theorem delayFamily_west_arrive_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    delayFamily.fibre xp
      (some (.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .arrive))) =
      {middleForkTile μ p (keyOf s)} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noWest xp _ t ht
  · intro μ' p' k' r hf
    obtain ⟨h,j,hr⟩ | ⟨h,hr⟩ :=
      Tile.Construction.Passes.Delay.StructuralWestJoint.role_receiver_west_or_middle μ μ' p p'
          (keyOf s) k' .arrive r hf
    · subst r
      have hw : Tile.Construction.Passes.Delay.West.label μ' p' k'
          (Tile.Construction.Passes.Delay.West.incoming j) =
          Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .arrive := by
        simpa only [roleTile,westTile,(Tile.Construction.Passes.Delay.West.west_faces μ' p' k' j).1,
          Option.map_some,Option.some.injEq,Label.west.injEq] using hf
      exact False.elim (Tile.Construction.Passes.Delay.StructuralWestJoint.incoming_ne_arrive j
        (congrArg Tile.Construction.Passes.Delay.West.WestLabel.port hw))
    · subst r
      have hw : Tile.Construction.Passes.Delay.West.label μ' p' k' .arrive =
          Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .arrive := by
        simpa [roleTile,middleForkTile,xp,xm,zm,zp,Tile.Construction.Passes.Delay.West.label] using
            hf
      have hμ : μ' = μ := congrArg Tile.Construction.Passes.Delay.West.WestLabel.mode hw
      have hp : p' = p := congrArg Tile.Construction.Passes.Delay.West.WestLabel.parity hw
      have hk : k' = keyOf s := congrArg Tile.Construction.Passes.Delay.West.WestLabel.key hw
      subst μ'; subst p'
      simpa only [roleTile,hk]
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    exact Tile.Construction.Family.Family.gen_mem_stock routeFamily ⟨(μ,p,⟨s,hlive⟩),.middleFork hs⟩
  · simp [middleForkTile,xp,xm,zm,zp,Tile.Construction.Passes.Delay.West.label]

#print axioms lowerEdge_face_source
#print axioms delayFamily_lowerEdge_fibre
#print axioms delayFamily_west_arrive_fibre
end Tile.Construction.Passes.Delay.SegmentReceivers
