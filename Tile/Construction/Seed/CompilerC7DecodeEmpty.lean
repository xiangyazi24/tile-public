/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Seed.CompilerC7
import Tile.Simulation.QuiescentSeedEntry

/-!
# An empty macroblock decodes to nothing, for the compiled program

`Simulation.macrostepOfQuiescentSeed` asks for `R.decode (fun _ => none) = none`.
For the compiled C7 program this is not an obligation on the construction: the
decoder is the paper's centre-anchored trace read, its first act is to look at
the block's centre cell, and an empty block has nothing there.

The chain is `ProgramData.representation_decode` to `decodeBlock`,
`Tile.Construction.Seed.CompilerC7.decodeBlock_eq` to `Tile.Construction.Seed.TraceDecoder.traceDecode`, and then the centre
reader, which is `readCell` at the centre followed by `ownerOfTile`.  On the
empty content `readCell` is `none`, so the bind is `none` and the whole read is
`none`.

This is the first field of the certificate discharged for the final tuple
rather than for a fixture.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.CompilerC7

open Tile.ATAM
open Tile.Geometry
open Tile.Simulation
open Tile.Construction.Encoding.GridLayout

variable (P : Tile.Construction.Platform.Spec) (code : CanonicalTargetCode 2)

/-- The centre reader sees nothing in an empty block. -/
@[simp] theorem centerOwner_empty :
    centerOwner P code (fun _ => none) = none := rfl

/-- **An empty macroblock decodes to nothing, for the compiled program.**  The
`decode_empty` field of the certificate, at the final tuple.

The centre reader is a `bind` on the block's centre cell, so on the empty
content the whole read reduces without any lemma about the construction. -/
theorem decode_empty :
    ((compile P code).representation P.index code
      (decoderValid P code)).decode (fun _ => none) = none := by
  rw [ProgramData.representation_decode, decodeBlock_eq P code]
  rfl

end Tile.Construction.Seed.CompilerC7

namespace Tile.Construction.Seed.CompilerC7
#check centerOwner_empty
#check decode_empty

#print axioms centerOwner_empty
#print axioms decode_empty
end Tile.Construction.Seed.CompilerC7
