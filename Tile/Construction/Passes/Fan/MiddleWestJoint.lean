/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.MiddleSteps
public import Tile.Construction.Passes.Fan.LowerWestJoint
public import Tile.Construction.Passes.Fan.Receivers

@[expose] public section


/-! The first lower route's final private tile enters the west corridor. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleWestJoint

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.MiddlePolyline
open Tile.Construction.Passes.Fan.MiddleSteps
open Tile.Construction.Passes.Fan.StructuralWestJoint
open Tile.Construction.Passes.Fan.LowerWestJoint

def middleLast : Fin (lowerPoints false 31).length :=
  ⟨(lowerPoints false 31).length - 1,by decide +kernel⟩


theorem middleLast_position : middlePosition middleLast = pos 30 8 5 := by decide +kernel

theorem middleLast_outgoing (p : Parity) :
    roleTile p (.lowerMiddle middleLast) xm = some (.west p .entrance) := by
  cases p <;> decide +kernel

theorem middleLast_next (p : Parity) :
    nbr (middlePosition middleLast) xm = (westMove p 0).1 := by
  rw [middleLast_position]
  change nbr (pos 30 8 5) xm = pos 29 8 5
  decide +kernel

theorem middleLast_next_fresh (p : Parity) :
    (westMove p 0).1 ∉ middleOccupied middleLast := by
  intro hm
  rcases Finset.mem_insert.mp hm with hparent | hpast
  · have hbad : pos 29 8 5 = pos 31 8 5 := by
      simpa [westMove] using hparent
    exact (by decide +kernel : pos 29 8 5 ≠ pos 31 8 5) hbad
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hpast
    have hjlen : j < (lowerPoints false 31).length := by
      have hlt : j < middleLast.val := Finset.mem_range.mp hj
      have hl := middleLast.isLt
      omega
    have hpt : (point (lowerPoints false 31) ⟨j,hjlen⟩).1 ≥ 30 :=
      middle_point_x_ge _ (List.getElem_mem hjlen)
    have hx := congrFun he 0
    simp [westMove,middlePositionNat,hjlen,middlePosition,pos] at hx
    omega

theorem middleLast_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.lowerMiddle middleLast)) xm ↔
      t = westTile p 0 := by
  rw [mem_incomingTiles,middleLast_outgoing]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t xp)
    (some (.west p .entrance))) ↔ _
  have hf : canonicalFanFamily.fibre xp (some (.west p .entrance)) =
      {westTile p 0} := by
    simpa [westIncoming] using canonical_west_fibre p 0
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t xp = some (.west p .entrance) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p .entrance)) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p .entrance)) := by
      rw [hf]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.west p .entrance,hface,rfl,hpos _⟩

theorem middleLast_other_guard (p : Parity) (d : Direction 3)
    (hd : d ≠ xm) :
    nbr (middlePosition middleLast) d ∈ middleOccupied middleLast ∨
      roleTile p (.lowerMiddle middleLast) d = none := by
  by_cases hz : d = zm
  · left
    subst d
    have hprior : toward (point (lowerPoints false 31) middleLast)
        (prior (lowerPoints false 31) (31,8,5) middleLast) = zm := by decide +kernel
    simpa only [hprior] using middle_prior_occupied middleLast
  · right
    fin_cases d <;>
      first
      | exact False.elim (hd rfl)
      | exact False.elim (hz rfl)
      | (cases p <;> decide +kernel)

theorem middleLast_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) (middleOccupied middleLast)
      ⟨middleLowerMove p middleLast,xm,westMove p 0⟩ := by
  refine ⟨middleLast_next p,middleLast_next_fresh p,?_,?_⟩
  -- Expose the role tile syntactically: left as `(⟨middleLowerMove p middleLast, ..⟩ :
  -- SingletonRow).current.2`
  -- the unifier unfolds `roleTile` instead, and with it the whole polyline.
  all_goals dsimp only [middleLowerMove, westMove]
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (middleLast_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    rcases middleLast_other_guard p d hd with hocc | hblank
    · exact Or.inl hocc
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank hblank

#print axioms middleLast_localStep

end Tile.Construction.Passes.Fan.MiddleWestJoint
