/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Blocks.CodeOnlyDecoder
public import Tile.Simulation.ProgramData

@[expose] public section


/-!
# The code-only decoder as a macroblock representation

`CommitPattern.codeOnlyDecode` resolves a macroblock from its complete bit
word alone and is monotone (`codeOnlyDecode_mono`), so it is a valid
`Blocks.Representation`.  This file packages it and records the two facts
the simulation interfaces consume: the decoded tile is always one of the
pattern's targets (`codeOnlyRepresentation_rangeIn`), and a cell of the
represented configuration is exactly the target named by the complete code
word present in the corresponding macroblock
(`codeOnlyRepresentation_represented_eq_some_iff`).
-/

namespace Tile
namespace Blocks
namespace CommitPattern

variable {simulatorDim : ℕ} {scale : ℕ+} {SimulatorTile TargetTile : Type*}
  [DecidableEq SimulatorTile]

/-- The seal-free commit decoder as a valid macroblock representation. -/
def codeOnlyRepresentation
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile) (targetDim : ℕ) :
    Representation simulatorDim targetDim scale SimulatorTile TargetTile where
  decode := P.codeOnlyDecode
  valid := fun hsub hdecode => P.codeOnlyDecode_mono (fun _ _ h => hsub _ _ h) hdecode

@[simp]
theorem codeOnlyRepresentation_decode
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile) (targetDim : ℕ)
    (content : P.Content) :
    (P.codeOnlyRepresentation targetDim).decode content = P.codeOnlyDecode content := rfl

/-- A decoded tile is one of the pattern's targets. -/
theorem codeOnlyDecode_eq_some_iff
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {content : P.Content} {target : TargetTile} :
    P.codeOnlyDecode content = some target ↔
      ∃ id, P.CodePresent content id ∧ P.targetOf id = target := by
  rw [codeOnlyDecode, Option.map_eq_some_iff]
  constructor
  · rintro ⟨id, hid, rfl⟩
    exact ⟨id, P.codeOnlyId?_sound hid, rfl⟩
  · rintro ⟨id, hid, rfl⟩
    exact ⟨id, P.codeOnlyId?_complete hid, rfl⟩

/-- The code-only representation ranges in the pattern's target inventory. -/
theorem codeOnlyRepresentation_rangeIn [DecidableEq TargetTile]
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile) (targetDim : ℕ) :
    (P.codeOnlyRepresentation targetDim).RangeIn (Finset.univ.image P.targetOf) := by
  intro content target hdecode
  obtain ⟨id, -, rfl⟩ := (P.codeOnlyDecode_eq_some_iff).mp hdecode
  exact Finset.mem_image_of_mem _ (Finset.mem_univ id)

/-- A represented cell is exactly the target whose complete code word is
present in the corresponding macroblock. -/
theorem codeOnlyRepresentation_represented_eq_some_iff
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile) {targetDim : ℕ}
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) SimulatorTile)
    (q : Geometry.Position targetDim) {target : TargetTile} :
    (P.codeOnlyRepresentation targetDim).represented slice simulator q = some target ↔
      ∃ id, P.CodePresent (extract scale simulator (slice.embed q)) id ∧
        P.targetOf id = target := by
  rw [Representation.represented_apply, codeOnlyRepresentation_decode,
    codeOnlyDecode_eq_some_iff]

#print axioms codeOnlyRepresentation
#print axioms codeOnlyRepresentation_decode
#print axioms codeOnlyDecode_eq_some_iff
#print axioms codeOnlyRepresentation_rangeIn
#print axioms codeOnlyRepresentation_represented_eq_some_iff

end CommitPattern
end Blocks
end Tile
