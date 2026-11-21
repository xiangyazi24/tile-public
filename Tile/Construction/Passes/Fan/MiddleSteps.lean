/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.MiddlePolyline
public import Tile.Construction.Passes.Fan.MiddleFibre

@[expose] public section


/-! Uniform source-local steps along the first lower FAN corridor. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleSteps

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.MiddlePolyline
open Tile.Construction.Passes.Fan.MiddleFibre

def middleLowerMove (p : Parity) (i : Fin (lowerPoints false 31).length) :
    PhysicalMove 3 Label := (middlePosition i,roleTile p (.lowerMiddle i))

theorem middle_outgoing (p : Parity)
    (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    roleTile p (.lowerMiddle i) (middleDirection i hi) =
      some (.route p (.lowerEdge false i.val)) := by
  have hne : toward (point (lowerPoints false 31) i)
      (point (lowerPoints false 31) ⟨i.val + 1,hi⟩) ≠
      toward (point (lowerPoints false 31) i)
        (prior (lowerPoints false 31) (31,8,5) i) := by
    simpa only [middleDirection,middleNext] using middle_forward_ne_prior i hi
  simp [roleTile,serialTile,middleDirection,middleNext,hne,hi]

theorem middle_other_guard (p : Parity)
    (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length)
    (d : Direction 3) (hd : d ≠ middleDirection i hi) :
    nbr (middlePosition i) d ∈ middleOccupied i ∨
      roleTile p (.lowerMiddle i) d = none := by
  by_cases hprior : d = toward (point (lowerPoints false 31) i)
      (prior (lowerPoints false 31) (31,8,5) i)
  · left
    simpa only [hprior] using middle_prior_occupied i
  · right
    have hforward : d ≠ toward (point (lowerPoints false 31) i)
        (point (lowerPoints false 31) (middleNext i hi)) := by
      simpa only [middleDirection] using hd
    simp only [middleNext] at hforward
    simp [roleTile,serialTile,hprior,hi,hforward,middleNext]

theorem mem_lower_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.lowerMiddle i)) (middleDirection i hi) ↔
      t = roleTile p (.lowerMiddle (middleNext i hi)) := by
  rw [mem_incomingTiles,middle_outgoing p i hi]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t (middleDirection i hi).opposite)
    (some (.route p (.lowerEdge false i.val)))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t (middleDirection i hi).opposite =
        some (.route p (.lowerEdge false i.val)) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre (middleDirection i hi).opposite
        (some (.route p (.lowerEdge false i.val))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [canonical_middleEdge_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre (middleDirection i hi).opposite
        (some (.route p (.lowerEdge false i.val))) := by
      rw [canonical_middleEdge_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.lowerEdge false i.val),hface,rfl,hpos _⟩

theorem middle_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    LocalStepOK S (canonicalIndex S.tileSet) (middleOccupied i)
      ⟨middleLowerMove p i,middleDirection i hi,middleLowerMove p (middleNext i hi)⟩ := by
  refine ⟨middle_neighbor i hi,middle_next_vacant i hi,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_lower_receivers_iff S hstock hpos p i hi t).trans
      Finset.mem_singleton.symm
  · intro d hd
    rcases middle_other_guard p i hi d hd with hoccupied | hblank
    · exact Or.inl hoccupied
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank hblank

theorem middleOccupied_succ (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    middleOccupied (middleNext i hi) =
      insert (middlePosition i) (middleOccupied i) := by
  simp only [middleOccupied,middleNext,Fin.val_mk,Finset.range_add_one,
    Finset.image_insert]
  have he : middlePositionNat i.val = middlePosition i := by
    simp only [middlePositionNat,dif_pos i.isLt]
  rw [he]
  simp only [Finset.insert_comm]

def middleLowerMoveNat (p : Parity) (k : Nat) : PhysicalMove 3 Label :=
  if h : k < (lowerPoints false 31).length then middleLowerMove p ⟨k,h⟩
  else middleLowerMove p ⟨0,by decide +kernel⟩

theorem middleLowerMoveNat_eq (p : Parity) (k : Nat)
    (hk : k < (lowerPoints false 31).length) :
    middleLowerMoveNat p k = middleLowerMove p ⟨k,hk⟩ := by
  simp [middleLowerMoveNat,hk]

#print axioms middle_localStep

end Tile.Construction.Passes.Fan.MiddleSteps
