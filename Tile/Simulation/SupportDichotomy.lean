/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.SafeSupport

/-!
# The provenance discipline is a dichotomy, not a trichotomy

`SeedSupportDiscipline` asks a chosen positive parent for a disjunction of three
provenances -- same macroblock, present in the seed, or a decoding macroblock on
the slice -- *and*, separately, for the third alternative outright whenever the
destination macroblock was empty.  Four things to supply, and the seed clause in
the middle has nothing to do with the construction's own growth.

Only two of them are ever needed.  If the chosen parent sits in the same
macroblock as the attachment, then that macroblock contains an occupied cell, so
it is not empty and the extra clause is vacuous
(`Blocks.blockIndex_ne_of_not_occupiedBlock`).  If the chosen parent's macroblock
decodes, the extra clause is the very same statement.  Either way the seed
alternative is never used.

So a construction owes the paper's own dichotomy and nothing more:

* growth **inside** a supertile is supported inside that supertile;
* growth that **starts** a supertile is supported by a neighbour the target
  already represents.

§4.2.5 (arXiv:1304.1679v2, printed pp. 31-34) is the first case -- one path,
one supertile -- and §4.2.2 (printed pp. 28-29) is the second: an output
superside adjacent to the superside being constructed.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation

open ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]

omit [DecidableEq TargetLabel] in
/-- **The seed provenance discipline from the two-case census.**

The hypothesis names, for each legal attachment, one positively contributing
occupied neighbour, and says which of the two cases it is: the neighbour is in
the same macroblock, or its macroblock decodes on the slice.  Nothing is asked
about the seed, and nothing is asked twice. -/
theorem seedSupportDiscipline_of_dichotomy
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {S : System simulatorDim SimulatorLabel}
    (census : ∀ before : S.State, S.Producible before →
      ∀ (p : Geometry.Position simulatorDim)
        (t : TileType simulatorDim (GluePort SimulatorLabel)),
        S.CanAttach before p t →
        ∃ (e : Geometry.Direction simulatorDim)
          (u : TileType simulatorDim (GluePort SimulatorLabel)),
          0 < contribution S.glue.interactionLaw before.1 p t e ∧
            before.1 (Geometry.Position.translate e.step p) = some u ∧
              (Blocks.blockIndex scale (Geometry.Position.translate e.step p)
                    = Blocks.blockIndex scale p ∨
                DecodedOnSlice R slice before.1
                  (Blocks.blockIndex scale
                    (Geometry.Position.translate e.step p)))) :
    SeedSupportDiscipline R slice S := by
  intro before hbefore p t hattach
  obtain ⟨e, u, hcontrib, hocc, hcase⟩ := census before hbefore p t hattach
  refine ⟨e, u, hcontrib, hocc, ?_, ?_⟩
  · rcases hcase with hsame | hdec
    · exact Or.inl hsame
    · exact Or.inr (Or.inr hdec)
  · intro hfresh
    rcases hcase with hsame | hdec
    · exact absurd hsame
        (Blocks.blockIndex_ne_of_not_occupiedBlock scale before.1 hfresh hocc)
    · exact hdec

end Simulation
end Tile
