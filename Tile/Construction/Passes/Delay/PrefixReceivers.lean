/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.HeadGeometry
public import Tile.Construction.Passes.Delay.SegmentReceivers
public import Tile.Construction.Passes.Delay.HeadReceivers

@[expose] public section


/-! Receiver classification for either serial source prefix. The source
key selects tail versus excursion edge tags; one index argument identifies
the adjacent receiving tile without enumerating control states. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.PrefixReceivers
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.StructuralRouteRoles
open Tile.Construction.Passes.Delay.SerialClassifier
open Tile.Construction.Passes.Delay.StructuralSerialReceivers

def prefixIncoming (k : DKey) (i : Fin (prefixPoints 31 0 k).length) : Direction 3 :=
  Tile.Construction.Passes.Fan.StructuralGuide.toward (point (prefixPoints 31 0 k) i)
    (prior (prefixPoints 31 0 k) (31,1,0) i)

def prefixOutgoing (k : DKey) (i : Fin (prefixPoints 31 0 k).length) : Direction 3 :=
  if h : i.val+1 < (prefixPoints 31 0 k).length then
    Tile.Construction.Passes.Fan.StructuralGuide.toward (point (prefixPoints 31 0 k) i)
      (point (prefixPoints 31 0 k) ⟨i.val+1,h⟩)
  else if k.final then zp else xm

/-- An internal source label retains mode, parity, complete key and index. -/
theorem prefixEdge_injective (μ μ' : Mode) (p p' : Parity) (k k' : DKey) (i j : Nat)
    (h : prefixEdge μ' p' k' j = prefixEdge μ p k i) :
    μ' = μ ∧ p' = p ∧ k' = k ∧ j = i := by
  cases k <;> cases k' <;> simp_all [prefixEdge]

/-- The source serial classifier gives the preceding input or current
output index. Reset and final output labels cannot be internal edges. -/
theorem prefixEdge_face_source (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (i : Nat) (j : Fin (prefixPoints 31 0 k').length) (e : Direction 3)
    (hf : prefixTile μ' p' k' 31 0 j e = some (prefixEdge μ p k i)) :
    μ' = μ ∧ p' = p ∧ k' = k ∧
      ((0 < j.val ∧ j.val-1 = i ∧ e = prefixIncoming k' j) ∨
       (j.val+1 < (prefixPoints 31 0 k').length ∧ j.val = i ∧ e = prefixOutgoing k' j)) := by
  obtain hin | hout | hfinal := serialTile_face_cases
    (prefixPoints 31 0 k') (31,1,0) (.resetStart μ' p' (.live k'))
    (prefixEdge μ' p' k') (prefixFinal μ' p' k') j e (prefixEdge μ p k i) hf
  · obtain ⟨he,hg⟩ := hin
    by_cases hz : j.val = 0
    · cases k <;> simp [hz,prefixEdge] at hg
    · simp only [hz,↓reduceIte] at hg
      obtain ⟨hμ,hp,hk,hi⟩ := prefixEdge_injective μ μ' p p' k k' i _ hg
      exact ⟨hμ,hp,hk,Or.inl ⟨by omega,hi,he⟩⟩
  · obtain ⟨hn,he,hg⟩ := hout
    obtain ⟨hμ,hp,hk,hi⟩ := prefixEdge_injective μ μ' p p' k k' i _ hg
    exact ⟨hμ,hp,hk,Or.inr ⟨hn,hi,by simpa [prefixOutgoing,hn] using he⟩⟩
  · cases k' with
    | idle ph => cases k <;> simp [prefixFinal,prefixEdge] at hfinal
    | deposit ph bit first final =>
      cases final <;> cases k <;> simp [prefixFinal,prefixEdge] at hfinal
    | dormant => simp [prefixFinal] at hfinal

/-- At the opposite face the emitting tile cannot be the receiver. -/
theorem prefixEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (i : Fin (prefixPoints 31 0 k).length)
    (hi : i.val+1 < (prefixPoints 31 0 k).length)
    (j : Fin (prefixPoints 31 0 k').length)
    (hf : prefixTile μ' p' k' 31 0 j (prefixOutgoing k i).opposite =
      some (prefixEdge μ p k i.val)) :
    prefixTile μ' p' k' 31 0 j = prefixTile μ p k 31 0 ⟨i.val+1,hi⟩ := by
  obtain ⟨hμ,hp,hk,hin | hout⟩ := prefixEdge_face_source μ μ' p p' k k' i.val j _ hf
  · subst μ'; subst p'; subst k'
    have hj : j = ⟨i.val+1,hi⟩ := by apply Fin.ext; change j.val = i.val+1; omega
    subst j; rfl
  · subst μ'; subst p'; subst k'
    have hj : j = i := Fin.ext hout.2.1
    subst j
    exact False.elim (Direction.opposite_ne_self _ hout.2.2)

/-- No other source role carries either serial-prefix edge tag. -/
theorem role_prefixEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (i : Fin (prefixPoints 31 0 k).length)
    (hi : i.val+1 < (prefixPoints 31 0 k).length) (r : Role k')
    (hf : roleTile μ' p' k' r (prefixOutgoing k i).opposite = some (prefixEdge μ p k i.val)) :
    roleTile μ' p' k' r = prefixTile μ p k 31 0 ⟨i.val+1,hi⟩ := by
  cases r with
  | «prefix» j => exact prefixEdge_receiver_eq μ μ' p p' k k' i hi j hf
  | head h j =>
    apply False.elim
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ' p' k' .upperStart) (fun n => .route μ' p' k' (.headEdge n))
      (some (zp,nextLaunch μ' p' k')) j (prefixEdge μ p k i.val)
      (prefixOutgoing k i).opposite (by cases k <;> simp [prefixEdge])
      (by intro n; cases k <;> simp [prefixEdge]) ?_ hf
    intro d l hfinal hd; cases hfinal
    cases k <;> simp [prefixEdge,nextLaunch]
  | lowerFirst h j =>
    apply False.elim
    apply serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ' p' k' (.lowerStart true)) (fun n => .route μ' p' k' (.lowerEdge true n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
      (prefixEdge μ p k i.val) (prefixOutgoing k i).opposite
      (by cases k <;> simp [prefixEdge]) (by intro n; cases k <;> simp [prefixEdge]) ?_ hf
    intro d l hf hd; cases hf; cases k <;> simp [prefixEdge]
  | lowerMiddle h j =>
    apply False.elim
    apply serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ' p' k' (.lowerStart false)) (fun n => .route μ' p' k' (.lowerEdge false n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
      (prefixEdge μ p k i.val) (prefixOutgoing k i).opposite
      (by cases k <;> simp [prefixEdge]) (by intro n; cases k <;> simp [prefixEdge]) ?_ hf
    intro d l hf hd; cases hf; cases k <;> simp [prefixEdge]
  | tailFork h =>
    simp only [roleTile,tailForkTile] at hf
    split_ifs at hf <;> cases k <;> simp_all [prefixEdge]
  | middleFork h =>
    simp only [roleTile,middleForkTile] at hf
    split_ifs at hf <;> cases k <;> simp_all [prefixEdge]
  | west h j =>
    simp only [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile] at hf
    split_ifs at hf <;> cases k <;> simp_all [prefixEdge]

/-- The complete DELAY fibre of an internal prefix edge. The supplied
face match is purely source geometry, independent of the inventory. -/
theorem delayFamily_prefixEdge_fibre (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true) (i : Fin (prefixPoints 31 0 (keyOf s)).length)
    (hi : i.val+1 < (prefixPoints 31 0 (keyOf s)).length)
    (hmatch : prefixIncoming (keyOf s) ⟨i.val+1,hi⟩ = (prefixOutgoing (keyOf s) i).opposite) :
    Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre (prefixOutgoing (keyOf s) i).opposite
      (some (prefixEdge μ p (keyOf s) i.val)) =
      {prefixTile μ p (keyOf s) 31 0 ⟨i.val+1,hi⟩} := by
  apply Tile.Construction.Passes.Delay.SegmentReceivers.delayFamily_fibre_singleton
  · have hn (k : DKey) (n : Nat) (e : Direction 3) (t : PhysicalTile 3 Label)
        (ht : t ∈ Tile.Construction.Passes.Delay.Station.stationFamily.stock) : t e ≠
            some (prefixEdge μ p k n) := by
      cases k <;> simp only [prefixEdge] <;>
        exact Tile.Construction.Passes.Delay.StructuralWestExclusion.stationFamily_noRoute _ _ _ _ _
            t ht
    exact hn (keyOf s) i.val (prefixOutgoing (keyOf s) i).opposite
  · intro μ' p' k' r hf
    exact role_prefixEdge_receiver_eq μ μ' p p' (keyOf s) k' i hi r hf
  · exact Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Passes.Delay.StructuralRouteRoles.routeFamily
      ⟨(μ,p,⟨s,hlive⟩),.prefix ⟨i.val+1,hi⟩⟩
  · rw [← hmatch]
    simpa [prefixTile,prefixIncoming] using serialTile_incoming_face
      (prefixPoints 31 0 (keyOf s)) (31,1,0) (.resetStart μ p (.live (keyOf s)))
      (prefixEdge μ p (keyOf s)) (prefixFinal μ p (keyOf s)) ⟨i.val+1,hi⟩

#print axioms role_prefixEdge_receiver_eq
#print axioms delayFamily_prefixEdge_fibre
#print axioms prefixEdge_face_source
#print axioms prefixEdge_receiver_eq
end Tile.Construction.Passes.Delay.PrefixReceivers
