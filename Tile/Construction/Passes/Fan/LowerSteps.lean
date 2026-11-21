/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.LowerPolyline
public import Tile.Construction.Passes.Fan.LowerFibre

@[expose] public section


/-! Uniform source-local steps along the first lower FAN corridor. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.LowerSteps

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.LowerPolyline
open Tile.Construction.Passes.Fan.LowerFibre

def lowerMove (p : Parity) (i : Fin (lowerPoints true 31).length) :
    PhysicalMove 3 Label := (lowerPosition i,roleTile p (.lowerFirst i))

theorem lower_outgoing (p : Parity)
    (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    roleTile p (.lowerFirst i) (lowerDirection i hi) =
      some (.route p (.lowerEdge true i.val)) := by
  have hne : toward (point (lowerPoints true 31) i)
      (point (lowerPoints true 31) ⟨i.val + 1,hi⟩) ≠
      toward (point (lowerPoints true 31) i)
        (prior (lowerPoints true 31) (31,8,5) i) := by
    simpa only [lowerDirection,lowerNext] using lower_forward_ne_prior i hi
  simp [roleTile,serialTile,lowerDirection,lowerNext,hne,hi]

theorem lower_other_guard (p : Parity)
    (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length)
    (d : Direction 3) (hd : d ≠ lowerDirection i hi) :
    nbr (lowerPosition i) d ∈ lowerOccupied i ∨
      roleTile p (.lowerFirst i) d = none := by
  by_cases hprior : d = toward (point (lowerPoints true 31) i)
      (prior (lowerPoints true 31) (31,8,5) i)
  · left
    simpa only [hprior] using lower_prior_occupied i
  · right
    have hforward : d ≠ toward (point (lowerPoints true 31) i)
        (point (lowerPoints true 31) (lowerNext i hi)) := by
      simpa only [lowerDirection] using hd
    simp only [lowerNext] at hforward
    simp [roleTile,serialTile,hprior,hi,hforward,lowerNext]

theorem mem_lower_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.lowerFirst i)) (lowerDirection i hi) ↔
      t = roleTile p (.lowerFirst (lowerNext i hi)) := by
  rw [mem_incomingTiles,lower_outgoing p i hi]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t (lowerDirection i hi).opposite)
    (some (.route p (.lowerEdge true i.val)))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t (lowerDirection i hi).opposite =
        some (.route p (.lowerEdge true i.val)) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre (lowerDirection i hi).opposite
        (some (.route p (.lowerEdge true i.val))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [canonical_lowerEdge_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre (lowerDirection i hi).opposite
        (some (.route p (.lowerEdge true i.val))) := by
      rw [canonical_lowerEdge_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.lowerEdge true i.val),hface,rfl,hpos _⟩

theorem lower_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    LocalStepOK S (canonicalIndex S.tileSet) (lowerOccupied i)
      ⟨lowerMove p i,lowerDirection i hi,lowerMove p (lowerNext i hi)⟩ := by
  refine ⟨lower_neighbor i hi,lower_next_vacant i hi,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_lower_receivers_iff S hstock hpos p i hi t).trans
      Finset.mem_singleton.symm
  · intro d hd
    rcases lower_other_guard p i hi d hd with hoccupied | hblank
    · exact Or.inl hoccupied
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank hblank

theorem lowerOccupied_succ (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    lowerOccupied (lowerNext i hi) =
      insert (lowerPosition i) (lowerOccupied i) := by
  simp only [lowerOccupied,lowerNext,Fin.val_mk,Finset.range_add_one,
    Finset.image_insert]
  have he : lowerPositionNat i.val = lowerPosition i := by
    simp only [lowerPositionNat,dif_pos i.isLt]
  rw [he]
  simp only [Finset.insert_comm]

def lowerMoveNat (p : Parity) (k : Nat) : PhysicalMove 3 Label :=
  if h : k < (lowerPoints true 31).length then lowerMove p ⟨k,h⟩
  else lowerMove p ⟨0,by decide +kernel⟩

theorem lowerMoveNat_eq (p : Parity) (k : Nat)
    (hk : k < (lowerPoints true 31).length) :
    lowerMoveNat p k = lowerMove p ⟨k,hk⟩ := by
  simp [lowerMoveNat,hk]

#print axioms lower_localStep

end Tile.Construction.Passes.Fan.LowerSteps
