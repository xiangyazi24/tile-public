/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Clean

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.Blocks.WithinOneFace
section

def mw17Signature_refl {d : ℕ} (p : Geometry.Position d) : Prop := WithinOneFace p p
end
end Tile.Blocks.WithinOneFace

namespace Tile.Blocks.WithinOneFace
section

def mw17Signature_symm {d : ℕ} {p q : Geometry.Position d}
    (h : WithinOneFace p q) : Prop := WithinOneFace q p
end
end Tile.Blocks.WithinOneFace

namespace Tile.Blocks.WithinOneFace
section

def mw17Signature_translate {d : ℕ} (v : Geometry.Position d)
    {p q : Geometry.Position d} (h : WithinOneFace p q) : Prop :=
    WithinOneFace (Geometry.Position.translate v p)
      (Geometry.Position.translate v q)
end
end Tile.Blocks.WithinOneFace

namespace Tile.Blocks.WithinOneFace
section

def mw17Signature_translate_iff {d : ℕ} (v p q : Geometry.Position d) : Prop :=
    WithinOneFace (Geometry.Position.translate v p)
        (Geometry.Position.translate v q) ↔ WithinOneFace p q
end
end Tile.Blocks.WithinOneFace

namespace Tile.Blocks.WithinOneFace
section

def mw17Signature_manhattanDist_le_one {d : ℕ} {p q : Geometry.Position d}
    (h : WithinOneFace p q) : Prop := Geometry.manhattanDist p q ≤ 1
end
end Tile.Blocks.WithinOneFace

namespace Tile.Blocks.WithinOneFace
section

def mw17Signature_not_forall_trans : Prop :=
    ¬ ∀ (p q r : Geometry.Position 1),
        WithinOneFace p q → WithinOneFace q r → WithinOneFace p r
end
end Tile.Blocks.WithinOneFace

namespace Tile.Blocks
section

def mw17Signature_mem_faceNeighborhood_iff {d : ℕ}
    (p q : Geometry.Position d) : Prop :=
    p ∈ faceNeighborhood q ↔ WithinOneFace p q
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_mem_nearBlocks_iff {simulatorDim targetDim : ℕ}
    (slice : SliceEmbedding targetDim simulatorDim)
    (targetCells : Finset (Geometry.Position targetDim))
    (p : Geometry.Position simulatorDim) : Prop :=
    p ∈ nearBlocks slice targetCells ↔
      ∃ q ∈ targetCells, WithinOneFace p (slice.embed q)
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_mem_physicalCells_iff {d : ℕ} (scale : ℕ+)
    (macroblocks : Finset (Geometry.Position d))
    (cell : Geometry.Position d) : Prop :=
    cell ∈ physicalCells scale macroblocks ↔
      ∃ q ∈ macroblocks, cell ∈ cells scale q
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_occupiedBlock_iff_exists_physical
    {simulatorDim : ℕ} {scale : ℕ+} {simulatorTile : Type*}
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (p : Geometry.Position simulatorDim) : Prop :=
    OccupiedBlock scale simulator p ↔
      ∃ cell, cell ∈ cells scale p ∧ cell ∈ simulator.support
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_blockIndex_ne_of_not_occupiedBlock {simulatorDim : ℕ}
    {simulatorTile : Type*} (scale : ℕ+)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    {fresh q : Geometry.Position simulatorDim}
    (hfresh : ¬ OccupiedBlock scale simulator (blockIndex scale fresh))
    {u : simulatorTile} (hq : simulator q = some u) : Prop :=
    blockIndex scale q ≠ blockIndex scale fresh
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_blockIndex_adjacent_of_occupied_neighbour_of_fresh {simulatorDim : ℕ}
    {simulatorTile : Type*} (scale : ℕ+)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    {fresh : Geometry.Position simulatorDim}
    (e : Geometry.Direction simulatorDim)
    (hfresh : ¬ OccupiedBlock scale simulator (blockIndex scale fresh))
    {u : simulatorTile}
    (hq : simulator (Geometry.Position.translate e.step fresh) = some u) : Prop :=
    Geometry.Adjacent (blockIndex scale (Geometry.Position.translate e.step fresh))
      (blockIndex scale fresh)
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_offsetInt_of_occupied_neighbour_of_fresh {simulatorDim : ℕ}
    {simulatorTile : Type*} (scale : ℕ+)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    {fresh : Geometry.Position simulatorDim}
    (e : Geometry.Direction simulatorDim)
    (hfresh : ¬ OccupiedBlock scale simulator (blockIndex scale fresh))
    {u : simulatorTile}
    (hq : simulator (Geometry.Position.translate e.step fresh) = some u) : Prop :=
    offsetInt scale (Geometry.Position.translate e.step fresh) e.axis =
      match e.sign with
      | Geometry.AxisSign.positive => 0
      | Geometry.AxisSign.negative => scaleInt scale - 1
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_exists_blockIndex_axis_upperBound
    {simulatorDim : ℕ} {simulatorTile : Type*}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (hsupport : simulator.support.Finite) (scale : ℕ+)
    (axis : Fin simulatorDim) : Prop :=
    ∃ bound : ℤ, ∀ cell ∈ simulator.support,
      blockIndex scale cell axis ≤ bound
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_not_occupiedBlock_of_axis_gt_upperBound
    {simulatorDim : ℕ} {simulatorTile : Type*}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {scale : ℕ+} {axis : Fin simulatorDim} {bound : ℤ}
    (hbound : ∀ cell ∈ simulator.support,
      blockIndex scale cell axis ≤ bound)
    {block : Geometry.Position simulatorDim} (hfar : bound < block axis) : Prop :=
    ¬OccupiedBlock scale simulator block
end
end Tile.Blocks

namespace Tile.Blocks
section

def OccupiedBlock.mw17Signature_mono
    {simulatorDim : ℕ} {scale : ℕ+} {simulatorTile : Type*}
    {small large : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (hsub : Configuration.IsSubconfiguration small large)
    {p : Geometry.Position simulatorDim}
    (hoccupied : OccupiedBlock scale small p) : Prop :=
    OccupiedBlock scale large p
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_extract_eq_empty_of_not_occupiedBlock
    {simulatorDim : ℕ} {scale : ℕ+} {simulatorTile : Type*}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {p : Geometry.Position simulatorDim}
    (hempty : ¬OccupiedBlock scale simulator p) : Prop :=
    extract scale simulator p = Configuration.empty
end
end Tile.Blocks

namespace Tile.Blocks
section

def Representation.mw17Signature_emptyUndefined_of_finite_supports
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    [Infinite (Geometry.Position targetDim)]
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (hsimulator : simulator.support.Finite)
    (hrepresented : (R.represented slice simulator).support.Finite) : Prop :=
    R.EmptyUndefined
end
end Tile.Blocks

namespace Tile.Blocks
section

def Representation.mw17Signature_occupiedBlock_of_mem_represented_support
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (hempty : R.EmptyUndefined) {q : Geometry.Position targetDim}
    (hq : q ∈ (R.represented slice simulator).support) : Prop :=
    OccupiedBlock scale simulator (slice.embed q)
end
end Tile.Blocks

namespace Tile.Blocks
section

def Representation.mw17Signature_finite_represented_support_of_finite_support
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (hempty : R.EmptyUndefined) (hsimulator : simulator.support.Finite) : Prop :=
    (R.represented slice simulator).support.Finite
end
end Tile.Blocks

namespace Tile.Blocks
section

def OccupiedBlock.mw17Signature_blockIndex_of_place_of_not_occupied
    {d : ℕ} {scale : ℕ+} {simulatorTile : Type*}
    {assembly : Configuration (Geometry.Position d) simulatorTile}
    {cell : Geometry.Position d} {tile : simulatorTile}
    {block : Geometry.Position d}
    (hafter : OccupiedBlock scale (assembly.place cell tile) block)
    (hbefore : ¬OccupiedBlock scale assembly block) : Prop :=
    blockIndex scale cell = block
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_vacant_of_not_occupiedBlock
    {d : ℕ} {scale : ℕ+} {simulatorTile : Type*}
    {assembly : Configuration (Geometry.Position d) simulatorTile}
    {cell : Geometry.Position d}
    (hempty : ¬OccupiedBlock scale assembly (blockIndex scale cell)) : Prop :=
    Configuration.Vacant assembly cell
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_occupiedBlock_limit_iff
    {simulatorDim : ℕ} {scale : ℕ+} {simulatorTile : Type*}
    (chain : Configuration.OmegaChain
      (Geometry.Position simulatorDim) simulatorTile)
    (p : Geometry.Position simulatorDim) : Prop :=
    OccupiedBlock scale chain.limit p ↔
      ∃ n, OccupiedBlock scale (chain.state n) p
end
end Tile.Blocks

namespace Tile.Blocks
section

def MapsCleanlyTo.mw17Signature_nearRepresented_of_occupiedBlock
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    {slice : SliceEmbedding targetDim simulatorDim}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {target : Configuration (Geometry.Position targetDim) targetTile}
    (hclean : MapsCleanlyTo scale slice simulator target)
    {p : Geometry.Position simulatorDim}
    (hnonorigin : p ≠ Geometry.Position.origin)
    (hoccupied : OccupiedBlock scale simulator p) : Prop :=
    NearRepresented slice target p
end
end Tile.Blocks

namespace Tile.Blocks
section

def MapsCleanlyTo.mw17Signature_not_occupiedBlock_of_not_nearRepresented
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    {slice : SliceEmbedding targetDim simulatorDim}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {target : Configuration (Geometry.Position targetDim) targetTile}
    (hclean : MapsCleanlyTo scale slice simulator target)
    {p : Geometry.Position simulatorDim}
    (hnonorigin : p ≠ Geometry.Position.origin)
    (hfar : ¬NearRepresented slice target p) : Prop :=
    ¬OccupiedBlock scale simulator p
end
end Tile.Blocks

namespace Tile.Blocks
section

def MapsCleanlyTo.mw17Signature_not_occupiedBlock_of_forall_not_withinOneFace
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    {slice : SliceEmbedding targetDim simulatorDim}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {target : Configuration (Geometry.Position targetDim) targetTile}
    (hclean : MapsCleanlyTo scale slice simulator target)
    {p : Geometry.Position simulatorDim}
    (hnonorigin : p ≠ Geometry.Position.origin)
    (hfar : ∀ q, q ∈ target.support →
      ¬WithinOneFace p (slice.embed q)) : Prop :=
    ¬OccupiedBlock scale simulator p
end
end Tile.Blocks

namespace Tile.Blocks
section

def Representation.mw17Signature_mapsCleanly_limit
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (chain : Configuration.OmegaChain
      (Geometry.Position simulatorDim) simulatorTile)
    (hclean : ∀ n, R.MapsCleanly slice (chain.state n)) : Prop :=
    R.MapsCleanly slice chain.limit
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_mapsCleanlyTo_of_originPinned
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    {slice : SliceEmbedding targetDim simulatorDim}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {target : Configuration (Geometry.Position targetDim) targetTile}
    (horigin : OriginPinned scale simulator) : Prop :=
    MapsCleanlyTo scale slice simulator target
end
end Tile.Blocks

namespace Tile.Blocks
section

def NearRepresented.mw17Signature_mono
    {simulatorDim targetDim : ℕ} {targetTile : Type*}
    {slice : SliceEmbedding targetDim simulatorDim}
    {small large : Configuration (Geometry.Position targetDim) targetTile}
    (hsub : Configuration.IsSubconfiguration small large)
    {p : Geometry.Position simulatorDim}
    (hnear : NearRepresented slice small p) : Prop :=
    NearRepresented slice large p
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_finite_support_of_mapsCleanlyTo
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    {slice : SliceEmbedding targetDim simulatorDim}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {target : Configuration (Geometry.Position targetDim) targetTile}
    (hclean : MapsCleanlyTo scale slice simulator target)
    (htarget : target.support.Finite) : Prop := simulator.support.Finite
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_plane2In3_withinOneFace_offSlice
    (p : Geometry.Position 3) (q : Geometry.Position 2)
    (hnear : WithinOneFace p (SliceEmbedding.plane2In3.embed q))
    (hoff : ¬SliceEmbedding.plane2In3.OnSlice p) : Prop :=
    p 0 = q 0 ∧ p 1 = q 1 ∧ (p 2 = -1 ∨ p 2 = 1)
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_plane2In3_not_withinOneFace_of_offSlice_horizontal_mismatch
    (p : Geometry.Position 3) (q : Geometry.Position 2)
    (hoff : ¬SliceEmbedding.plane2In3.OnSlice p)
    (hhorizontal : p 0 ≠ q 0 ∨ p 1 ≠ q 1) : Prop :=
    ¬WithinOneFace p (SliceEmbedding.plane2In3.embed q)
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_plane2In3_not_withinOneFace_of_remote_height
    (p : Geometry.Position 3) (q : Geometry.Position 2)
    (hremote : p 2 ≠ -1 ∧ p 2 ≠ 0 ∧ p 2 ≠ 1) : Prop :=
    ¬WithinOneFace p (SliceEmbedding.plane2In3.embed q)
end
end Tile.Blocks

