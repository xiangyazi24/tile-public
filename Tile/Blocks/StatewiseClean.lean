/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Blocks.Clean
public import Tile.ATAM.PointwiseInvariant

@[expose] public section


/-! Generic statewise cleanliness interfaces, retaining their original names. -/

set_option autoImplicit false

namespace Tile
namespace Section4
namespace Rebuild
namespace DynamicalObligations

open Tile.ATAM

section Clean

open Tile.Blocks

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {Label TargetLabel : Type*} [DecidableEq Label]

/-- The per-cell form of the clean condition: whatever block this occupied
cell belongs to is near-represented. -/
def BlockNearRepresented
    (R : Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort Label)) (TileType targetDim (GluePort TargetLabel)))
    (slice : SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim Label)
    (state : S.State) (q : Geometry.Position simulatorDim)
    (_tile : TileType simulatorDim (GluePort Label)) : Prop :=
  ∀ p, q ∈ cells scale p → NearRepresented slice (R.represented slice state.1) p

/-- Being near a represented block survives growth of the decoded target. -/
theorem nearRepresented_mono
    (slice : SliceEmbedding targetDim simulatorDim)
    {small large : Configuration (Geometry.Position targetDim)
      (TileType targetDim (GluePort TargetLabel))}
    (hsub : Configuration.IsSubconfiguration small large)
    {p : Geometry.Position simulatorDim}
    (h : NearRepresented slice small p) : NearRepresented slice large p := by
  obtain ⟨q, hq, hnear⟩ := h
  exact ⟨q, hsub.support_mono hq, hnear⟩

/-- Hence the per-cell clean condition is a monotone occurrence property, the
hypothesis `statewise_of_producible` asks for. -/
theorem blockNearRepresented_mono
    (R : Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort Label)) (TileType targetDim (GluePort TargetLabel)))
    (slice : SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim Label) :
    System.StatewiseMonotone S (BlockNearRepresented R slice S) := by
  intro small large hsub q tile h p hp
  exact nearRepresented_mono slice (R.represented_mono slice hsub) (h p hp)

/-- The per-cell invariant delivers `MapsCleanly`. -/
theorem mapsCleanly_of_statewise
    (R : Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort Label)) (TileType targetDim (GluePort TargetLabel)))
    (slice : SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim Label) {assembly : S.State}
    (h : System.StatewiseHolds S (BlockNearRepresented R slice S) assembly) :
    R.MapsCleanly slice assembly.1 := by
  refine Or.inr ?_
  intro p hp
  rcases (occupiedBlock_iff_exists_physical assembly.1 p).mp hp with ⟨cell, hcell, hsup⟩
  rw [Configuration.mem_support] at hsup
  rcases Option.ne_none_iff_exists'.mp hsup with ⟨tile, htile⟩
  exact h cell tile htile p hcell

end Clean

end DynamicalObligations
end Rebuild
end Section4
end Tile
