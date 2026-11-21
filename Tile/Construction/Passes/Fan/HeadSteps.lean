/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.HeadLocal

@[expose] public section


/-! The nonbranching internal edges of all three FAN head bays satisfy the
canonical singleton local-step contract. The branch-producing fork cells at
49 and 92 are advanced by pending steps in the consumer. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadSteps

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.HeadSegments
open Tile.Construction.Passes.Fan.HeadFibre
open Tile.Construction.Passes.Fan.HeadLocal

private theorem headTile_nonfork (p : Parity)
    (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length)
    (hfork : i.val ≠ 49 ∧ i.val ≠ 92) :
    roleTile p (.head i) =
      serialTile (headPoints (-1)) (-1,8,5) (.route p .upperStart)
        (fun k => .route p (.headEdge k)) none i := by
  funext d
  change headTile p (-1) i d = _
  simp only [headTile]
  by_cases hd : d = zp
  · simp [hd, head_fork_none i hi hfork]
  · simp [hd]

/-- A nonfork source head tile exposes its next private edge on the forward
face; the incoming face cannot overwrite it because the polyline has no
revisited cell. -/
theorem head_outgoing (p : Parity)
    (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length)
    (hfork : i.val ≠ 49 ∧ i.val ≠ 92) :
    roleTile p (.head i) (headDirection i hi) =
      some (.route p (.headEdge i.val)) := by
  rw [headTile_nonfork p i hi hfork]
  have hne : toward (point (headPoints (-1)) i)
      (point (headPoints (-1)) ⟨i.val + 1,hi⟩) ≠
      toward (point (headPoints (-1)) i)
        (prior (headPoints (-1)) (-1,8,5) i) := by
    simpa only [headDirection,headNext] using head_forward_ne_prior i hi
  simp [serialTile, headDirection, headNext, hne, hi]

/-- On a nonfork head tile, any nonforward face is blank or its neighbour
has already been placed in the source head prefix. -/
theorem head_other_guard (p : Parity)
    (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length)
    (hfork : i.val ≠ 49 ∧ i.val ≠ 92)
    (d : Direction 3) (hd : d ≠ headDirection i hi) :
    nbr (headPosition i) d ∈ headOccupied i ∨
      roleTile p (.head i) d = none := by
  by_cases hprior : d = toward (point (headPoints (-1)) i)
      (prior (headPoints (-1)) (-1,8,5) i)
  · left
    simpa only [hprior] using head_prior_occupied i
  · right
    rw [headTile_nonfork p i hi hfork]
    have hforward : d ≠ toward (point (headPoints (-1)) i)
        (point (headPoints (-1)) (headNext i hi)) := by
      simpa only [headDirection] using hd
    simp only [headNext] at hforward
    simp [serialTile, hprior, hi, hforward, headNext]

/-- Physical receiver membership for the private head edge transports the
canonical singleton fibre through the actual glue and stock equations. -/
theorem mem_head_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length)
    (hfork : i.val ≠ 49 ∧ i.val ≠ 92)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.head i)) (headDirection i hi) ↔
      t = roleTile p (.head (headNext i hi)) := by
  rw [mem_incomingTiles, head_outgoing p i hi hfork]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t (headDirection i hi).opposite)
    (some (.route p (.headEdge i.val)))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t (headDirection i hi).opposite =
        some (.route p (.headEdge i.val)) := by
      rw [hg, Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre (headDirection i hi).opposite
        (some (.route p (.headEdge i.val))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [canonical_headEdge_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre (headDirection i hi).opposite
        (some (.route p (.headEdge i.val))) := by
      rw [canonical_headEdge_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs, ?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.headEdge i.val),hface,rfl,hpos _⟩

/-- Every internal edge before a fork satisfies the exact indexed
single-receiver contract over the source prefix. -/
theorem head_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length)
    (hfork : i.val ≠ 49 ∧ i.val ≠ 92) :
    LocalStepOK S (canonicalIndex S.tileSet) (headOccupied i)
      ⟨headMove p i, headDirection i hi, headMove p (headNext i hi)⟩ := by
  refine ⟨head_neighbor i hi, head_next_vacant i hi, ?_, ?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_head_receivers_iff S hstock hpos p i hi hfork t).trans
      Finset.mem_singleton.symm
  · intro d hd
    rcases head_other_guard p i hi hfork d hd with hoccupied | hblank
    · exact Or.inl hoccupied
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank hblank

#print axioms head_outgoing
#print axioms head_other_guard
#print axioms head_localStep

end Tile.Construction.Passes.Fan.HeadSteps
