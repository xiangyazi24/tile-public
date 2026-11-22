/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Seed.CompilerC7DecodeEmpty
import Tile.Simulation.AnchorMacrostep

/-!
# The compiled seed is a normal form

`Simulation.macrostepAtAnchor` needs the seed to satisfy
`Blocks.Representation.AnchorDecoded`: every macroblock whose centre cell is
occupied decodes.  The compiled seed satisfies it, and the reason is already in
the tree.

`Tile.Construction.Seed.CompilerC7.seedPos_ne_other_centre` says no seed cell is the centre of a
block other than the origin, so every other block's anchor is vacant and the
obligation is empty there.  `Tile.Construction.Seed.CompilerC7.seed_decodes` says the origin block
decodes to the target's seed tile, which discharges the one block that is left.

This is the field the earlier normal form could not have: the compiled seed's
four written superside bands lie in the four neighbouring macroblocks, so those
blocks are occupied and do not decode, and `FullyDecoded` fails for the seed.
Their centres are vacant, which is all `AnchorDecoded` asks.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.CompilerC7

open Tile.ATAM
open Tile.Geometry
open Tile.Simulation
open Tile.Construction.Encoding.GridLayout

variable (P : Tile.Construction.Platform.Spec) (code : CanonicalTargetCode 2)

/-- The block-local offset of the supertile centre: the anchor of the paper's
decoder. -/
def c7Anchor : Blocks.Offset 3 (compile P code).scale :=
  Blocks.offset (compile P code).scale (centerCell (nT code))

/-- The centre cell of block `q`, as the decoder reads it. -/
theorem seed_anchor_cell (raw : RawAssembly 3 (GluePort P.Label)) (q : Position 2) :
    raw (Blocks.cellOf (compile P code).scale (Tile.Construction.Encoding.GridLayout.slice.embed q)
        (c7Anchor P code))
      = raw (absCell (nT code) q (centerCell (nT code))) :=
  extract_centre P code raw q

/-- Every macroblock other than the origin has a vacant centre in the seed. -/
theorem seed_anchor_vacant {q : Position 2} (hq : q ≠ 0) :
    (compile P code).decodeSeed P.index
        (Blocks.cellOf (compile P code).scale (Tile.Construction.Encoding.GridLayout.slice.embed q)
          (c7Anchor P code)) = none := by
  rw [seed_anchor_cell P code ((compile P code).decodeSeed P.index) q, compile_decodeSeed]
  exact Tile.Construction.Seed.Supertile.rawSeed_eq_none (nT code) P (markOf code) (writesSide code)
    (fun c _ => seedPos_ne_other_centre (nT code) q hq c)

/-- **The compiled seed is a normal form.**  The `seed_quiescent` field of the
certificate, at the final tuple. -/
theorem seed_anchorDecoded (hadm : Admissible code) (hcode : code.Valid) :
    ((compile P code).representation P.index code
        (decoderValid P code)).AnchorDecoded Tile.Construction.Encoding.GridLayout.slice
            (c7Anchor P code)
      ((compile P code).decodeSeed P.index) := by
  refine Blocks.Representation.anchorDecoded_of_single_anchor _ _ _ _
    (0 : Position 2) (fun q hq => seed_anchor_vacant P code hq) ?_
  rw [seed_decodes P code hadm hcode, code_decodeSeed_apply code hadm, if_pos rfl]
  exact Option.some_ne_none _

end Tile.Construction.Seed.CompilerC7

namespace Tile.Construction.Seed.CompilerC7
#check c7Anchor
#check seed_anchor_vacant
#check seed_anchorDecoded

#print axioms seed_anchor_cell
#print axioms seed_anchor_vacant
#print axioms seed_anchorDecoded
end Tile.Construction.Seed.CompilerC7
