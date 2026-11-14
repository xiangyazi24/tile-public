/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainCrossSiteKinds
public import Tile.Section4.Round3.P7RegionShallow

@[expose] public section


/-!
# Height separation of the two TRAVEL crossing sites from P7 chain cells

The stage-4 and stage-5 crossing legs start at z=21; their standard template
box only extends eight cells downward. The fixed shallow chain pieces stay
at z<=11. The other three crossing sites are TDN and need separate checks.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainCrossStageDepth

open Tile.Section4.Round3
open Tile.Section4.Round3.P7RegionShallow (allK chain_cell mem_allK)
open Tile.Section4.Round3.ProbeScheduleIdx (chainIdx IdxEntry)
open Tile.Section4.Round3.Q6serGen (chainTmpl)
open Tile.Section4.Round3.RetentionR5Home (Site leg place)
open Tile.Section4.Round3.R5ServiceInstallLayout (slice)
open Tile.Section4.Round3.R5LaneR5 (laneCell)
open Tile.Section4.Round3.R5LaneExtra (keyPos)

/-- The finite generated chain pieces never rise above local z=11. -/
def chainZOK : Bool :=
  allK.all fun K => (chainTmpl K).all fun t => decide (t.2.2.1 ≤ (11 : ℤ))

theorem chainZOK_true : chainZOK = true := by decide +kernel

/-- Every chain-index cell is at local z at most 11, for arbitrary C and M. -/
theorem chainIdx_z_le (C M : ℕ) {x : IdxEntry} (hx : x ∈ chainIdx C M) :
    x.1.2.2 ≤ (11 : ℤ) := by
  obtain ⟨part, t, ht, he, -, -, -, -⟩ := chain_cell C M hx
  have h := chainZOK_true
  simp only [chainZOK, List.all_eq_true] at h
  have hK := h part.1 (mem_allK part.1)
  have ht' := hK t ht
  simp only [decide_eq_true_eq] at ht'
  rw [he]
  exact ht'

/-- A stage-4/5 generator cell is at least 13 above its block centre; this
uses the real pass-template box only in the sound exclusion direction. -/
theorem stage_place_z_ge (n : ℕ) (b : Tile.ATAM.R5Service.Macro)
    (side : Fin 4) (s : Site) (i : ℤ) (u : ScaleR5.Pt)
    (hs : s = .c3stage4 ∨ s = .c3stage5)
    (hu : u ∈ (R5ChainCrossSplit.passTemplates n).cells s i) :
    ReprR5.halfScale n + 13 ≤
      (place n (slice.embed b) side ((leg n s).place i u)) 2 := by
  have hbox := (R5ChainCrossSplit.passTemplates n).box s i u hu
  have hz : -8 ≤ u.2.2 := hbox.2.2.2.2.1
  have hslic : (slice.embed b) 2 = 0 := rfl
  rw [RetentionR5Home.place_z, hslic, mul_zero, zero_add,
    RetentionR5Home.leg_place_z]
  rcases hs with rfl | rfl <;> simp only [leg] <;> omega

/-- Every side of an intake preserves the chain cell's z-coordinate. -/
theorem laneCell_z (n : ℕ) (e : Tile.ATAM.R5Service.Edge)
    (q : Tile.Geometry.Position 3) :
    laneCell n e q 2 = ReprR5.halfScale n + q 2 := by
  obtain ⟨b, s⟩ := e
  fin_cases s <;>
    simp [laneCell, R5LaneR5.lanePt, RetentionR5Commit.at_,
      R5ServiceInstallLayout.rotSide, slice,
      Tile.Section4.Paper.GridLayout.slice,
      Tile.Blocks.SliceEmbedding.plane2In3, RetentionR5Home.vec]

/-- A source stage-4/5 crossing candidate cannot be a chain-index cell of
any intake side; the two have disjoint absolute z ranges. -/
theorem stage_place_ne_chain (n C M : ℕ) (b : Tile.ATAM.R5Service.Macro)
    (e : Tile.ATAM.R5Service.Edge) {x : IdxEntry} (hx : x ∈ chainIdx C M)
    (side : Fin 4) (s : Site) (i : ℤ) (u : ScaleR5.Pt)
    (hs : s = .c3stage4 ∨ s = .c3stage5)
    (hu : u ∈ (R5ChainCrossSplit.passTemplates n).cells s i) :
    laneCell n e (keyPos x.1) ≠
      place n (slice.embed b) side ((leg n s).place i u) := by
  intro heq
  have hc := chainIdx_z_le C M hx
  have hp := stage_place_z_ge n b side s i u hs hu
  have hz := congrFun heq 2
  rw [laneCell_z, R5LaneExtra.keyPos_2] at hz
  omega

end Tile.Section4.Round3.R5ChainCrossStageDepth

#print axioms Tile.Section4.Round3.R5ChainCrossStageDepth.chainIdx_z_le
#print axioms Tile.Section4.Round3.R5ChainCrossStageDepth.stage_place_ne_chain
