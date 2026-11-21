/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Representation

/-!
# Shifting an assembly by a whole number of macroblocks

The endgame certifies every canonical code whose seed list has one entry.  The
compiler certifies every code whose one seed entry sits at the origin.  Nothing
bridges them, and nothing can, because the coverage theorem builds its code from
the target's own seed, which may sit anywhere.

The bridge is not a normalization of codes but a translation of assemblies.
Moving a simulator assembly by a whole number of macroblocks moves its decoded
image by the corresponding number of target cells, and this file proves exactly
that.  Nothing here is about the paper, the compiler, or the dynamics: it is the
block-index arithmetic on which the transport rests.
-/

set_option autoImplicit false

namespace Tile
namespace Blocks

variable {d : ℕ} {scale : ℕ+} {payload : Type*}

/-- The physical displacement corresponding to a whole-macroblock shift. -/
def blockShift (scale : ℕ+) (u : Geometry.Position d) : Geometry.Position d :=
  fun i => scaleInt scale * u i

@[simp] theorem blockShift_apply (scale : ℕ+) (u : Geometry.Position d)
    (i : Fin d) : blockShift scale u i = scaleInt scale * u i := rfl

/-- A cell of block `q`, moved back by a whole-macroblock shift, is the
corresponding cell of block `q - u`. -/
theorem cellOf_sub_blockShift (scale : ℕ+) (q u : Geometry.Position d)
    (r : Offset d scale) :
    cellOf scale q r - blockShift scale u = cellOf scale (q - u) r := by
  funext i
  show cellOf scale q r i - blockShift scale u i = cellOf scale (q - u) r i
  simp only [cellOf, blockShift_apply, Pi.sub_apply]
  ring

/-- **Shifting the assembly shifts the window.**  Reading block `q` of a shifted
assembly is reading block `q - u` of the original. -/
theorem extract_translate_blockShift (scale : ℕ+)
    (c : Configuration (Geometry.Position d) payload)
    (u q : Geometry.Position d) :
    extract scale (Configuration.translate (blockShift scale u) c) q =
      extract scale c (q - u) := by
  funext r
  show c (cellOf scale q r - blockShift scale u) = c (cellOf scale (q - u) r)
  rw [cellOf_sub_blockShift]

end Blocks

namespace Blocks

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

/-- **Shifting the assembly shifts the decoded image.**  A simulator assembly
moved by the macroblocks of `w` decodes at target cell `y` exactly as the
original decodes at `y - w`. -/
theorem represented_translate_blockShift
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (c : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (w : Geometry.Position targetDim) :
    R.represented slice
        (Configuration.translate (blockShift scale (slice.embed w)) c) =
      Configuration.translate w (R.represented slice c) := by
  funext y
  show R.decode (extract scale _ (slice.embed y)) =
    R.decode (extract scale c (slice.embed (y - w)))
  rw [extract_translate_blockShift, map_sub slice.embed]

end Blocks
end Tile

namespace Tile.Blocks
#check blockShift
#check cellOf_sub_blockShift
#check extract_translate_blockShift
#check represented_translate_blockShift

#print axioms cellOf_sub_blockShift
#print axioms extract_translate_blockShift
#print axioms represented_translate_blockShift
end Tile.Blocks
